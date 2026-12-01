/-
  MolecularSpacetime.lean
  =======================

  Lean 4 formalization (core library only, no Mathlib) accompanying the paper

      "Spacetime Molecules and the Superfluid Continuum:
       Gravitation and Observational Predictions"

  An independent formalization of the same statements, under the same theorem names, is
  in the Rocq file MolecularSpacetime.v.  The two files use different encodings.

  Requires Lean >= 4.22 (the `grind` tactic closes polynomial identities over Int).
  Build: `lean MolecularSpacetime.lean`, or `./verify.sh`, which also audits the axioms.

  Namespaces (paper labels in brackets):
    MolecularWDW        exact solution of the constraint with fermionic atoms
                        [prop:hardcore, thm:kernel, prop:zp, prop:condensate, prop:fieldeq,
                         thm:nogo, prop:scale]
    Spinor              [eq:etaeps, prop:null, prop:tetrad, prop:kramers]
    TintCurvature       curvature molecules, tint thresholds, patch count, Cauchy-Binet
    ConstraintStructure [prop:mirrorodd, prop:pairing, eq:reversal]
    CellComplex         boundary of a boundary [sec:bianchi]
    Linearized          closure fixes the connection; link action; TT curvature sectors
    GravityModels       quadratic invariants, positivity, f(R)
    FieldIdentities     cleared-denominator forms of the field-theory formulas
  Polynomial identities are proved over Int; an integer-coefficient identity that holds for
  all integer arguments is an identity of polynomials, hence holds in every commutative ring.
-/

namespace MolecularWDW

/-! ## 1. Configurations, vectors, finite sums -/

structure Config (K : Nat) where
  m : Fin K → Bool
  n : Fin K → Bool

abbrev Vec (K : Nat) := Config K → Int

def setb {K : Nat} (f : Fin K → Bool) (k : Fin K) (b : Bool) : Fin K → Bool :=
  fun j => if j = k then b else f j

@[simp] theorem setb_self {K : Nat} (f : Fin K → Bool) (k : Fin K) (b : Bool) :
    setb f k b k = b := by simp [setb]

theorem setb_ne {K : Nat} (f : Fin K → Bool) {k j : Fin K} (b : Bool) (h : j ≠ k) :
    setb f k b j = f j := by simp [setb, h]

@[simp] theorem setb_setb {K : Nat} (f : Fin K → Bool) (k : Fin K) (b b' : Bool) :
    setb (setb f k b) k b' = setb f k b' := by
  funext j; unfold setb; by_cases h : j = k <;> simp [h]

theorem setb_eq {K : Nat} (f : Fin K → Bool) (k : Fin K) (b : Bool) (h : f k = b) :
    setb f k b = f := by
  funext j; unfold setb
  by_cases hj : j = k
  · subst hj; simp [h]
  · simp [hj]

theorem setb_comm {K : Nat} (f : Fin K → Bool) {k l : Fin K} (b b' : Bool) (h : k ≠ l) :
    setb (setb f k b) l b' = setb (setb f l b') k b := by
  funext j; unfold setb
  by_cases hl : j = l <;> by_cases hk : j = k
  · exact absurd (hk.symm.trans hl) h
  · rw [if_pos hl, if_neg hk, if_pos hl]
  · rw [if_neg hl, if_pos hk, if_pos hk]
  · rw [if_neg hl, if_neg hk, if_neg hk, if_neg hl]

def ind (b : Bool) : Int := if b then 1 else 0
@[simp] theorem ind_true : ind true = 1 := rfl
@[simp] theorem ind_false : ind false = 0 := rfl

def sumFin : (K : Nat) → (Fin K → Int) → Int
  | 0, _ => 0
  | K + 1, f => sumFin K (fun i => f i.castSucc) + f (Fin.last K)

theorem sumFin_congr {K : Nat} {f g : Fin K → Int} (h : ∀ i, f i = g i) :
    sumFin K f = sumFin K g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_zero {K : Nat} (f : Fin K → Int) (h : ∀ i, f i = 0) :
    sumFin K f = 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => h _), h]
    rfl

theorem sumFin_mul_right {K : Nat} (f : Fin K → Int) (x : Int) :
    sumFin K (fun i => f i * x) = sumFin K f * x := by
  induction K with
  | zero => simp [sumFin]
  | succ K ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_neg {K : Nat} (f : Fin K → Int) :
    sumFin K (fun i => - f i) = - sumFin K f := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.neg_add]

theorem sumFin_two_mul {K : Nat} (f : Fin K → Int) :
    sumFin K (fun i => 2 * f i) = 2 * sumFin K f := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_point {K : Nat} (f g : Fin K → Int) (k : Fin K)
    (h : ∀ j, j ≠ k → f j = g j) : sumFin K f = sumFin K g + (f k - g k) := by
  induction K with
  | zero => exact k.elim0
  | succ K ih =>
    simp only [sumFin]
    by_cases hk : k.val < K
    · have e : (⟨k.val, hk⟩ : Fin K).castSucc = k := Fin.eq_of_val_eq rfl
      have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) ⟨k.val, hk⟩ (by
        intro j hj
        apply h
        intro hc
        apply hj
        apply Fin.eq_of_val_eq
        have := congrArg Fin.val hc
        simpa using this)
      have h2 : f (Fin.last K) = g (Fin.last K) := h _ (by
        intro hc; have := congrArg Fin.val hc; simp at this; omega)
      rw [h1, h2]; simp only [e]; omega
    · have e : k = Fin.last K := Fin.eq_of_val_eq (by have := k.isLt; simp; omega)
      subst e
      have h1 : sumFin K (fun i => f i.castSucc) = sumFin K (fun i => g i.castSucc) :=
        sumFin_congr (fun i => h _ (by
          intro hc; have := congrArg Fin.val hc; simp at this; omega))
      rw [h1]; omega

theorem Config.ext' {K : Nat} {a b : Config K} (hm : a.m = b.m) (hn : a.n = b.n) :
    a = b := by
  cases a; cases b; simp_all

/-! ## 2. Fermionic ladder operators (Jordan-Wigner signs) -/

variable {K : Nat}

def below (s : Config K) (k : Fin K) : Int :=
  sumFin K (fun j => if j.val < k.val then ind (s.m j) + ind (s.n j) else 0)

def sgn (x : Int) : Int := if x % 2 = 0 then 1 else -1

theorem sgn_sq (x : Int) : sgn x * sgn x = 1 := by
  unfold sgn; split <;> rfl

theorem sgn_add_one (x : Int) : sgn (x + 1) = - sgn x := by
  unfold sgn; split <;> split <;> omega

theorem sgn_sub_one (x : Int) : sgn (x - 1) = - sgn x := by
  have h := sgn_add_one (x - 1)
  rw [Int.sub_add_cancel] at h
  rw [h, Int.neg_neg]

theorem sgn_sub_two (x : Int) : sgn (x - 2) = sgn x := by
  have h1 := sgn_sub_one x
  have h2 := sgn_sub_one (x - 1)
  rw [show x - 1 - 1 = x - 2 by omega, h1, Int.neg_neg] at h2
  exact h2

theorem below_setm_ge (s : Config K) {l k : Fin K} (b : Bool) (h : ¬ l.val < k.val) :
    below ⟨setb s.m l b, s.n⟩ k = below s k := by
  unfold below; apply sumFin_congr; intro j
  by_cases hj : j.val < k.val
  · have : j ≠ l := by intro e; subst e; exact h hj
    simp [hj, setb_ne _ _ this]
  · simp [hj]

theorem below_setn_ge (s : Config K) {l k : Fin K} (b : Bool) (h : ¬ l.val < k.val) :
    below ⟨s.m, setb s.n l b⟩ k = below s k := by
  unfold below; apply sumFin_congr; intro j
  by_cases hj : j.val < k.val
  · have : j ≠ l := by intro e; subst e; exact h hj
    simp [hj, setb_ne _ _ this]
  · simp [hj]

theorem below_setm_lt (s : Config K) {l k : Fin K} (b : Bool) (h : l.val < k.val) :
    below ⟨setb s.m l b, s.n⟩ k = below s k + (ind b - ind (s.m l)) := by
  unfold below
  rw [sumFin_point _ (fun j => if j.val < k.val then ind (s.m j) + ind (s.n j) else 0) l]
  · simp [h]; omega
  · intro j hj; simp [setb_ne _ _ hj]

theorem below_setn_lt (s : Config K) {l k : Fin K} (b : Bool) (h : l.val < k.val) :
    below ⟨s.m, setb s.n l b⟩ k = below s k + (ind b - ind (s.n l)) := by
  unfold below
  rw [sumFin_point _ (fun j => if j.val < k.val then ind (s.m j) + ind (s.n j) else 0) l]
  · simp [h]; omega
  · intro j hj; simp [setb_ne _ _ hj]

def dsg (s : Config K) (k : Fin K) : Int := sgn (below s k + ind (s.m k))

def cdag (k : Fin K) (ψ : Vec K) : Vec K := fun s =>
  if s.m k then sgn (below s k) * ψ ⟨setb s.m k false, s.n⟩ else 0

def c (k : Fin K) (ψ : Vec K) : Vec K := fun s =>
  if s.m k then 0 else sgn (below s k) * ψ ⟨setb s.m k true, s.n⟩

def ddag (k : Fin K) (ψ : Vec K) : Vec K := fun s =>
  if s.n k then dsg s k * ψ ⟨s.m, setb s.n k false⟩ else 0

def d (k : Fin K) (ψ : Vec K) : Vec K := fun s =>
  if s.n k then 0 else dsg s k * ψ ⟨s.m, setb s.n k true⟩

theorem number_c (k : Fin K) (ψ : Vec K) (s : Config K) :
    cdag k (c k ψ) s = ind (s.m k) * ψ s := by
  unfold cdag c
  cases h : s.m k
  · simp
  · simp only [if_true, setb_self, Bool.false_eq_true, if_false, below_setm_ge s false (Nat.lt_irrefl _),
      setb_setb, setb_eq s.m k true h, ind_true, Int.one_mul]
    rw [← Int.mul_assoc, sgn_sq, Int.one_mul]

theorem number_d (k : Fin K) (ψ : Vec K) (s : Config K) :
    ddag k (d k ψ) s = ind (s.n k) * ψ s := by
  unfold ddag d dsg
  cases h : s.n k
  · simp
  · simp only [if_true, setb_self, Bool.false_eq_true, if_false, below_setn_ge s false (Nat.lt_irrefl _),
      setb_setb, setb_eq s.n k true h, ind_true, Int.one_mul]
    rw [← Int.mul_assoc, sgn_sq, Int.one_mul]

theorem anti_number_c (k : Fin K) (ψ : Vec K) (s : Config K) :
    c k (cdag k ψ) s = (1 - ind (s.m k)) * ψ s := by
  unfold cdag c
  cases h : s.m k
  · simp only [Bool.false_eq_true, if_false, setb_self, if_true, below_setm_ge s true (Nat.lt_irrefl _),
      setb_setb, setb_eq s.m k false h, ind_false, Int.sub_zero, Int.one_mul]
    rw [← Int.mul_assoc, sgn_sq, Int.one_mul]
  · simp

theorem anti_number_d (k : Fin K) (ψ : Vec K) (s : Config K) :
    d k (ddag k ψ) s = (1 - ind (s.n k)) * ψ s := by
  unfold ddag d dsg
  cases h : s.n k
  · simp only [Bool.false_eq_true, if_false, setb_self, if_true, below_setn_ge s true (Nat.lt_irrefl _),
      setb_setb, setb_eq s.n k false h, ind_false, Int.sub_zero, Int.one_mul]
    rw [← Int.mul_assoc, sgn_sq, Int.one_mul]
  · simp

theorem car_c (k : Fin K) (ψ : Vec K) (s : Config K) :
    c k (cdag k ψ) s + cdag k (c k ψ) s = ψ s := by
  rw [anti_number_c, number_c, Int.sub_mul, Int.one_mul]; omega

theorem car_d (k : Fin K) (ψ : Vec K) (s : Config K) :
    d k (ddag k ψ) s + ddag k (d k ψ) s = ψ s := by
  rw [anti_number_d, number_d, Int.sub_mul, Int.one_mul]; omega

theorem pauli_c (k : Fin K) (ψ : Vec K) : cdag k (cdag k ψ) = fun _ => 0 := by
  funext s; unfold cdag; cases s.m k <;> simp

theorem pauli_d (k : Fin K) (ψ : Vec K) : ddag k (ddag k ψ) = fun _ => 0 := by
  funext s; unfold ddag; cases s.n k <;> simp

theorem fin_lt_or_gt {k l : Fin K} (h : k ≠ l) : k.val < l.val ∨ l.val < k.val := by
  have : k.val ≠ l.val := fun e => h (Fin.eq_of_val_eq e)
  omega

theorem cdag_anticomm (k l : Fin K) (h : k ≠ l) (ψ : Vec K) (s : Config K) :
    cdag k (cdag l ψ) s = - cdag l (cdag k ψ) s := by
  unfold cdag
  have hlk : l ≠ k := fun e => h e.symm
  simp only [setb_ne _ _ hlk, setb_ne _ _ h]
  cases hk : s.m k <;> cases hl : s.m l <;> simp
  rw [setb_comm s.m false false h]
  rcases fin_lt_or_gt h with hlt | hgt
  · rw [below_setm_lt s false hlt, below_setm_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hlt)), hk]
    simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg, sgn_sub_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, Int.mul_comm (sgn (below s k))]
  · rw [below_setm_lt s false hgt, below_setm_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hgt)), hl]
    simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg, sgn_sub_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, Int.mul_comm (sgn (below s l))]

theorem c_cdag_anticomm (k l : Fin K) (h : k ≠ l) (ψ : Vec K) (s : Config K) :
    c k (cdag l ψ) s = - cdag l (c k ψ) s := by
  unfold cdag c
  have hlk : l ≠ k := fun e => h e.symm
  simp only [setb_ne _ _ hlk, setb_ne _ _ h]
  cases hk : s.m k <;> cases hl : s.m l <;> simp
  rw [setb_comm s.m true false h]
  rcases fin_lt_or_gt h with hlt | hgt
  · rw [below_setm_lt s true hlt, below_setm_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hlt)), hk]
    simp only [ind_false, ind_true, Int.sub_zero, sgn_add_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, Int.mul_comm (sgn (below s k))]
  · rw [below_setm_ge s true (Nat.not_lt.mpr (Nat.le_of_lt hgt)), below_setm_lt s false hgt, hl]
    simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg, sgn_sub_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, Int.mul_comm (sgn (below s l))]

theorem ddag_anticomm (k l : Fin K) (h : k ≠ l) (ψ : Vec K) (s : Config K) :
    ddag k (ddag l ψ) s = - ddag l (ddag k ψ) s := by
  unfold ddag dsg
  have hlk : l ≠ k := fun e => h e.symm
  simp only [setb_ne _ _ hlk, setb_ne _ _ h]
  cases hk : s.n k <;> cases hl : s.n l <;> simp
  rw [setb_comm s.n false false h]
  rcases fin_lt_or_gt h with hlt | hgt
  · rw [below_setn_lt s false hlt, below_setn_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hlt)), hk]
    simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg]
    rw [show below s l - 1 + ind (s.m l) = below s l + ind (s.m l) - 1 by omega, sgn_sub_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc,
      Int.mul_comm (sgn (below s k + ind (s.m k)))]
  · rw [below_setn_lt s false hgt, below_setn_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hgt)), hl]
    simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg]
    rw [show below s k - 1 + ind (s.m k) = below s k + ind (s.m k) - 1 by omega, sgn_sub_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc,
      Int.mul_comm (sgn (below s l + ind (s.m l)))]

theorem cdag_ddag_anticomm (k l : Fin K) (ψ : Vec K) (s : Config K) :
    cdag k (ddag l ψ) s = - ddag l (cdag k ψ) s := by
  unfold cdag ddag dsg
  dsimp only
  cases hk : s.m k <;> cases hl : s.n l <;> simp
  by_cases hkl : k = l
  · subst hkl
    rw [below_setm_ge s false (Nat.lt_irrefl _), below_setn_ge s false (Nat.lt_irrefl _), hk]
    simp only [setb_self, ind_false, ind_true, Int.add_zero, sgn_add_one, Int.neg_mul, Int.neg_neg]
  · have hlk : l ≠ k := fun e => hkl e.symm
    rw [setb_ne _ _ hlk]
    rcases fin_lt_or_gt hkl with hlt | hgt
    · rw [below_setm_lt s false hlt, below_setn_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hlt)), hk]
      simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg]
      rw [show below s l - 1 + ind (s.m l) = below s l + ind (s.m l) - 1 by omega, sgn_sub_one]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc,
        Int.mul_comm (sgn (below s k))]
    · rw [below_setm_ge s false (Nat.not_lt.mpr (Nat.le_of_lt hgt)), below_setn_lt s false hgt, hl]
      simp only [ind_false, ind_true, Int.zero_sub, ← Int.sub_eq_add_neg, sgn_sub_one]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc,
        Int.mul_comm (sgn (below s k))]

/-! ## 3. Molecules are bosons -/

def Xdag (k : Fin K) (ψ : Vec K) : Vec K := cdag k (ddag k ψ)

def X (k : Fin K) (ψ : Vec K) : Vec K := d k (c k ψ)

theorem Xdag_apply (k : Fin K) (ψ : Vec K) (s : Config K) :
    Xdag k ψ s = if s.m k then (if s.n k then ψ ⟨setb s.m k false, setb s.n k false⟩ else 0)
                 else 0 := by
  unfold Xdag cdag ddag dsg
  dsimp only
  cases hm : s.m k <;> cases hn : s.n k <;> simp
  rw [below_setm_ge s false (Nat.lt_irrefl _)]
  simp only [setb_self, ind_false, Int.add_zero, ← Int.mul_assoc, sgn_sq, Int.one_mul]

theorem X_apply (k : Fin K) (ψ : Vec K) (s : Config K) :
    X k ψ s = if s.m k then 0 else (if s.n k then 0 else ψ ⟨setb s.m k true, setb s.n k true⟩) := by
  unfold X c d dsg
  dsimp only
  cases hm : s.m k <;> cases hn : s.n k <;> simp [hm]
  rw [below_setn_ge s true (Nat.lt_irrefl _)]
  simp only [ind_false, Int.add_zero, ← Int.mul_assoc, sgn_sq, Int.one_mul]

theorem molecules_commute (k l : Fin K) (ψ : Vec K) :
    Xdag k (Xdag l ψ) = Xdag l (Xdag k ψ) := by
  funext s
  by_cases h : k = l
  · subst h; rfl
  · have hlk : l ≠ k := fun e => h e.symm
    simp only [Xdag_apply, setb_ne _ _ hlk, setb_ne _ _ h]
    cases s.m k <;> cases s.n k <;> cases s.m l <;> cases s.n l <;> simp
    rw [setb_comm s.m false false h, setb_comm s.n false false h]

theorem molecule_pauli (k : Fin K) (ψ : Vec K) : Xdag k (Xdag k ψ) = fun _ => 0 := by
  funext s; simp only [Xdag_apply, setb_self]
  cases s.m k <;> cases s.n k <;> simp

theorem molecule_hardcore (k : Fin K) (ψ : Vec K) (s : Config K) :
    X k (Xdag k ψ) s - Xdag k (X k ψ) s = (1 - ind (s.m k) - ind (s.n k)) * ψ s := by
  simp only [X_apply, Xdag_apply, setb_self, setb_setb]
  cases hm : s.m k <;> cases hn : s.n k <;> simp [setb_eq _ _ _ hm, setb_eq _ _ _ hn]

theorem molecule_cross (k l : Fin K) (h : k ≠ l) (ψ : Vec K) :
    X k (Xdag l ψ) = Xdag l (X k ψ) := by
  funext s
  have hlk : l ≠ k := fun e => h e.symm
  simp only [X_apply, Xdag_apply, setb_ne _ _ hlk, setb_ne _ _ h]
  cases s.m k <;> cases s.n k <;> cases s.m l <;> cases s.n l <;> simp
  rw [setb_comm s.m true false h, setb_comm s.n true false h]

theorem sgn_below_mol (s : Config K) {k l : Fin K} (hm : s.m k = true) (hn : s.n k = true) :
    sgn (below ⟨setb s.m k false, setb s.n k false⟩ l) = sgn (below s l) := by
  by_cases hkl : k.val < l.val
  · have e1 := below_setn_lt (⟨setb s.m k false, s.n⟩ : Config K) false hkl
    have e2 := below_setm_lt s false hkl
    simp only at e1
    rw [e1, e2, hm, hn]
    simp only [ind_false, ind_true]
    rw [show below s l + (0 - 1) + (0 - 1) = below s l - 2 by omega, sgn_sub_two]
  · have e1 := below_setn_ge (⟨setb s.m k false, s.n⟩ : Config K) false hkl
    have e2 := below_setm_ge s false hkl
    simp only at e1
    rw [e1, e2]

theorem molecule_atom_comm_c (k l : Fin K) (h : l ≠ k) (ψ : Vec K) :
    cdag l (Xdag k ψ) = Xdag k (cdag l ψ) := by
  funext s
  have hkl : k ≠ l := fun e => h e.symm
  simp only [Xdag_apply, cdag, setb_ne _ _ h, setb_ne _ _ hkl]
  cases hmk : s.m k <;> cases hnk : s.n k <;> cases hml : s.m l <;> simp
  rw [sgn_below_mol s hmk hnk, setb_comm s.m false false hkl]

theorem molecule_atom_comm_d (k l : Fin K) (h : l ≠ k) (ψ : Vec K) :
    ddag l (Xdag k ψ) = Xdag k (ddag l ψ) := by
  funext s
  have hkl : k ≠ l := fun e => h e.symm
  simp only [Xdag_apply, ddag, dsg, setb_ne _ _ h, setb_ne _ _ hkl]
  cases hmk : s.m k <;> cases hnk : s.n k <;> cases hnl : s.n l <;> simp
  have e := sgn_below_mol s (l := l) hmk hnk
  have e2 : sgn (below ⟨setb s.m k false, setb s.n k false⟩ l + ind (s.m l))
          = sgn (below s l + ind (s.m l)) := by
    unfold sgn at e ⊢
    split at e <;> split at e <;> split <;> split <;> omega
  rw [e2, setb_comm s.n false false hkl]

/-! ## 4. The Wheeler-DeWitt operator -/

def H (ε : Fin K → Int) (ψ : Vec K) : Vec K := fun s =>
  sumFin K (fun k => ε k * (cdag k (c k ψ) s - ddag k (d k ψ) s))

def energy (ε : Fin K → Int) (s : Config K) : Int :=
  sumFin K (fun k => ε k * (ind (s.m k) - ind (s.n k)))

theorem H_diag (ε : Fin K → Int) (ψ : Vec K) (s : Config K) :
    H ε ψ s = energy ε s * ψ s := by
  unfold H energy
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro k
  rw [number_c, number_d, ← Int.sub_mul, Int.mul_assoc]

def mirror (ψ : Vec K) : Vec K := fun s => ψ ⟨s.n, s.m⟩

theorem energy_mirror (ε : Fin K → Int) (s : Config K) :
    energy ε ⟨s.n, s.m⟩ = - energy ε s := by
  unfold energy
  rw [← sumFin_neg]
  apply sumFin_congr
  intro k
  simp only
  rw [← Int.mul_neg, Int.neg_sub]

theorem H_mirror (ε : Fin K → Int) (ψ : Vec K) (s : Config K) :
    H ε (mirror ψ) s = - (mirror (H ε ψ)) s := by
  rw [H_diag]
  unfold mirror
  rw [H_diag, energy_mirror, Int.neg_mul]
  simp

theorem energy_clear_both (ε : Fin K → Int) (s : Config K) (k : Fin K)
    (hm : s.m k = true) (hn : s.n k = true) :
    energy ε ⟨setb s.m k false, setb s.n k false⟩ = energy ε s := by
  unfold energy
  apply sumFin_congr
  intro j
  simp only
  by_cases hj : j = k
  · subst hj; simp [hm, hn]
  · simp [setb_ne _ _ hj]

theorem H_Xdag_comm (ε : Fin K → Int) (k : Fin K) (ψ : Vec K) :
    H ε (Xdag k ψ) = Xdag k (H ε ψ) := by
  funext s
  rw [H_diag, Xdag_apply, Xdag_apply]
  cases hm : s.m k <;> cases hn : s.n k <;> simp
  rw [H_diag, energy_clear_both ε s k hm hn]

/-! ## 5. Vacuum, molecular states, condensates -/

def zeroCfg (K : Nat) : Config K := ⟨fun _ => false, fun _ => false⟩

open Classical in
noncomputable def vac (K : Nat) : Vec K := fun s => if s = zeroCfg K then 1 else 0

theorem energy_zero (ε : Fin K → Int) : energy ε (zeroCfg K) = 0 := by
  unfold energy zeroCfg
  apply sumFin_zero
  intro k
  simp

theorem H_vac (ε : Fin K → Int) : H ε (vac K) = fun _ => 0 := by
  funext s
  rw [H_diag]
  unfold vac
  by_cases h : s = zeroCfg K
  · subst h; simp [energy_zero]
  · simp [h]

def molecules (ks : List (Fin K)) (ψ : Vec K) : Vec K :=
  ks.foldr (fun k φ => Xdag k φ) ψ

theorem Xdag_zero (k : Fin K) : Xdag k (fun _ => (0 : Int)) = fun _ => 0 := by
  funext s
  rw [Xdag_apply]
  split <;> (try split) <;> rfl

/-- MAIN THEOREM: every multi-molecule state solves the Wheeler-DeWitt equation. -/
theorem wdw_molecular_solution (ε : Fin K → Int) (ks : List (Fin K)) :
    H ε (molecules ks (vac K)) = fun _ => 0 := by
  induction ks with
  | nil => exact H_vac ε
  | cons k ks ih =>
    show H ε (Xdag k (molecules ks (vac K))) = _
    rw [H_Xdag_comm, ih, Xdag_zero]

def occ (ks : List (Fin K)) : Fin K → Bool :=
  ks.foldr (fun k f => setb f k true) (fun _ => false)

def fresh : List (Fin K) → Prop
  | [] => True
  | k :: ks => occ ks k = false ∧ fresh ks

theorem molecules_at_occ (ks : List (Fin K)) (hf : fresh ks) :
    molecules ks (vac K) ⟨occ ks, occ ks⟩ = 1 := by
  induction ks with
  | nil => simp [molecules, occ, vac, zeroCfg]
  | cons k ks ih =>
    show Xdag k (molecules ks (vac K)) ⟨setb (occ ks) k true, setb (occ ks) k true⟩ = 1
    rw [Xdag_apply]
    simp only [setb_self, if_true, setb_setb, setb_eq _ _ _ hf.1]
    exact ih hf.2

theorem molecules_support (ks : List (Fin K)) (s : Config K)
    (h : molecules ks (vac K) s ≠ 0) : s = ⟨occ ks, occ ks⟩ := by
  induction ks generalizing s with
  | nil =>
    simp only [molecules, List.foldr] at h
    unfold vac at h
    by_cases hs : s = zeroCfg K
    · subst hs; rfl
    · simp [hs] at h
  | cons k ks ih =>
    have h' : Xdag k (molecules ks (vac K)) s ≠ 0 := h
    rw [Xdag_apply] at h'
    cases hm : s.m k <;> cases hn : s.n k <;> simp [hm, hn] at h'
    have e := ih _ h'
    have em : setb s.m k false = occ ks := congrArg Config.m e
    have en : setb s.n k false = occ ks := congrArg Config.n e
    apply Config.ext'
    · show s.m = setb (occ ks) k true
      rw [← em, setb_setb, setb_eq _ _ _ hm]
    · show s.n = setb (occ ks) k true
      rw [← en, setb_setb, setb_eq _ _ _ hn]

theorem distinct_solutions (ks ks' : List (Fin K)) (h : occ ks ≠ occ ks') :
    molecules ks (vac K) ⟨occ ks', occ ks'⟩ = 0 := by
  apply Classical.byContradiction
  intro hne
  have e := molecules_support ks _ hne
  exact h (congrArg Config.m e).symm

theorem molecules_repeat (k : Fin K) (ks : List (Fin K)) (ψ : Vec K) :
    molecules (k :: k :: ks) ψ = fun _ => 0 := by
  show Xdag k (Xdag k (molecules ks ψ)) = _
  exact molecule_pauli k _

def bcs (u v : Fin K → Int) : List (Fin K) → Vec K → Vec K
  | [], ψ => ψ
  | k :: ks, ψ => fun s => u k * bcs u v ks ψ s + v k * Xdag k (bcs u v ks ψ) s

theorem bcs_solution (ε u v : Fin K → Int) (ks : List (Fin K)) :
    H ε (bcs u v ks (vac K)) = fun _ => 0 := by
  induction ks with
  | nil => exact H_vac ε
  | cons k ks ih =>
    funext s
    have h1 : ∀ t, energy ε t * bcs u v ks (vac K) t = 0 := by
      intro t; rw [← H_diag, ih]
    have h2 : ∀ t, energy ε t * Xdag k (bcs u v ks (vac K)) t = 0 := by
      intro t; rw [← H_diag, H_Xdag_comm, ih, Xdag_zero]
    rw [H_diag]
    show energy ε s * (u k * bcs u v ks (vac K) s + v k * Xdag k (bcs u v ks (vac K)) s) = 0
    rw [Int.mul_add, Int.mul_left_comm, h1, Int.mul_left_comm, h2]
    simp

theorem energy_pair (ε : Fin K → Int) (s : Config K) (k l : Fin K)
    (hm : s.m k = false) (hn : s.n l = false) :
    energy ε ⟨setb s.m k true, setb s.n l true⟩ = energy ε s + ε k - ε l := by
  have step1 : energy ε ⟨setb s.m k true, s.n⟩ = energy ε s + ε k := by
    unfold energy
    rw [sumFin_point _ (fun j => ε j * (ind (s.m j) - ind (s.n j))) k]
    · simp only [setb_self, hm, ind_true, ind_false]
      simp only [Int.mul_sub, Int.mul_one, Int.mul_zero]; omega
    · intro j hj; simp [setb_ne _ _ hj]
  have step2 : energy ε ⟨setb s.m k true, setb s.n l true⟩
             = energy ε ⟨setb s.m k true, s.n⟩ - ε l := by
    unfold energy
    rw [sumFin_point _ (fun j => ε j * (ind (setb s.m k true j) - ind (s.n j))) l]
    · simp only [setb_self, hn, ind_true, ind_false]
      simp only [Int.mul_sub, Int.mul_one, Int.mul_zero]; omega
    · intro j hj; simp [setb_ne _ _ hj]
  rw [step2, step1]

theorem pair_shift (ε : Fin K → Int) (k l : Fin K) (ψ : Vec K) (s : Config K) :
    H ε (d l (c k ψ)) s - d l (c k (H ε ψ)) s = (ε l - ε k) * d l (c k ψ) s := by
  rw [H_diag]
  unfold d c
  dsimp only
  cases hn : s.n l <;> cases hm : s.m k <;> simp
  rw [H_diag, energy_pair ε s k l hm hn]
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add]
  generalize energy ε s = E
  generalize dsg s l = A
  generalize sgn (below ⟨s.m, setb s.n l true⟩ k) = B
  generalize ψ ⟨setb s.m k true, setb s.n l true⟩ = P
  simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
  omega

/-! ## 6. Balanced form, zero-point energy, no-go, scale, sign argument -/

theorem balance_iff (Hop T V : Vec K → Vec K)
    (hsplit : ∀ ψ s, Hop ψ s = T ψ s + V ψ s) (Ψ : Vec K) :
    (∀ s, Hop Ψ s = 0) ↔ (∀ s, T Ψ s = - V Ψ s) := by
  constructor
  · intro h s; have := h s; rw [hsplit] at this; omega
  · intro h s; rw [hsplit, h s]; omega

def H_weyl2 (ε : Fin K → Int) (ψ : Vec K) : Vec K := fun s =>
  sumFin K (fun k => ε k * ((cdag k (c k ψ) s - c k (cdag k ψ) s)
                          - (ddag k (d k ψ) s - d k (ddag k ψ) s)))

theorem zero_point_cancellation (ε : Fin K → Int) (ψ : Vec K) (s : Config K) :
    H_weyl2 ε ψ s = 2 * H ε ψ s := by
  unfold H_weyl2 H
  rw [← sumFin_two_mul]
  apply sumFin_congr
  intro k
  rw [anti_number_c, anti_number_d, number_c, number_d]
  simp only [Int.sub_mul, Int.one_mul]
  have h1 : ind (s.m k) * ψ s - (ψ s - ind (s.m k) * ψ s)
            - (ind (s.n k) * ψ s - (ψ s - ind (s.n k) * ψ s))
          = 2 * (ind (s.m k) * ψ s - ind (s.n k) * ψ s) := by omega
  rw [h1, ← Int.mul_assoc, Int.mul_comm (ε k) 2, Int.mul_assoc]

theorem no_go (t v : Int) (ht : 0 ≤ t) (hv : 0 ≤ v) (hsum : t + v = 0) :
    t = 0 ∧ v = 0 := by
  omega

theorem kernel_scale (Hop : Vec K → Vec K) (lam : Int) (hl : lam ≠ 0) (Ψ : Vec K) :
    (∀ s, lam * Hop Ψ s = 0) ↔ (∀ s, Hop Ψ s = 0) := by
  constructor
  · intro h s
    rcases Int.mul_eq_zero.mp (h s) with h1 | h1
    · exact absurd h1 hl
    · exact h1
  · intro h s
    rw [h s, Int.mul_zero]

theorem stelle_channel_tachyon (c : Int) :
    ¬ (3 * (-c) + 4 * c > 0 ∧ 4 * c < 0) := by
  omega

/-- independence in the form the proof uses: no combination with coefficients in {-1, 0, 1}
    vanishes (satisfiable, see `sign_indep_witness`) -/
def sign_indep (ε : Fin K → Int) : Prop :=
  ∀ cf : Fin K → Int, (∀ k, -1 ≤ cf k ∧ cf k ≤ 1) →
    sumFin K (fun k => cf k * ε k) = 0 → ∀ k, cf k = 0

theorem kernel_molecular (ε : Fin K → Int) (s : Config K) (RI : sign_indep ε)
    (hE : energy ε s = 0) : ∀ k, s.m k = s.n k := by
  intro k
  have hb : ∀ j, -1 ≤ ind (s.m j) - ind (s.n j) ∧ ind (s.m j) - ind (s.n j) ≤ 1 := by
    intro j; cases s.m j <;> cases s.n j <;> simp [ind]
  have h := RI (fun j => ind (s.m j) - ind (s.n j)) hb (by
    rw [← hE]; unfold energy; apply sumFin_congr; intro j; exact Int.mul_comm _ _) k
  cases hm : s.m k <;> cases hn : s.n k <;> simp [hm, hn] at h ⊢

/-- the hypothesis is satisfiable: levels 1, 3, 9 -/
def eps139 : Fin 3 → Int := fun k => if k.val = 0 then 1 else if k.val = 1 then 3 else 9

theorem sign_indep_witness : sign_indep eps139 := by
  intro cf hb hs k
  have h0 := hb ⟨0, by decide⟩
  have h1 := hb ⟨1, by decide⟩
  have h2 := hb ⟨2, by decide⟩
  simp [sumFin, eps139] at hs
  match k with
  | ⟨0, _⟩ => omega
  | ⟨1, _⟩ => omega
  | ⟨2, _⟩ => omega

end MolecularWDW

/-! ## 9. Spinor kinematics; polynomial identities over Int -/
namespace Spinor
structure Cx where
  re : Int
  im : Int

@[simp] def cadd (a b : Cx) : Cx := ⟨a.re + b.re, a.im + b.im⟩
@[simp] def csub (a b : Cx) : Cx := ⟨a.re - b.re, a.im - b.im⟩
@[simp] def cneg (a : Cx) : Cx := ⟨-a.re, -a.im⟩
@[simp] def cmul (a b : Cx) : Cx := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
@[simp] def cconj (a : Cx) : Cx := ⟨a.re, -a.im⟩
@[simp] def creal (x : Int) : Cx := ⟨x, 0⟩

inductive I2 | i0 | i1
open I2

@[simp] def epsC : I2 → I2 → Cx
  | i0, i1 => ⟨1, 0⟩
  | i1, i0 => ⟨-1, 0⟩
  | _, _ => ⟨0, 0⟩

@[simp] def sum2 (f : I2 → Cx) : Cx := cadd (f i0) (f i1)

@[simp] def Xt (x0 x1 x2 x3 : Int) : I2 → I2 → Cx
  | i0, i0 => creal (x0 + x3)
  | i0, i1 => ⟨x1, -x2⟩
  | i1, i0 => ⟨x1, x2⟩
  | i1, i1 => creal (x0 - x3)

@[simp] def etaI (x0 x1 x2 x3 y0 y1 y2 y3 : Int) : Int := -(x0 * y0) + x1 * y1 + x2 * y2 + x3 * y3

theorem eta_from_pairing (x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    cneg (sum2 fun A => sum2 fun B => sum2 fun A' => sum2 fun B' =>
      cmul (cmul (epsC A B) (epsC A' B')) (cmul (Xt x0 x1 x2 x3 A A') (Xt y0 y1 y2 y3 B B')))
    = creal (etaI x0 x1 x2 x3 y0 y1 y2 y3 + etaI x0 x1 x2 x3 y0 y1 y2 y3) := by
  simp only [sum2, cadd, cneg, cmul, epsC, Xt, creal, etaI, Cx.mk.injEq]
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

@[simp] def omegaC (psi phi : I2 → Cx) : Cx :=
  sum2 fun A => sum2 fun B => cmul (epsC A B) (cmul (psi A) (phi B))

@[simp] def atom (o0 o1 io0 io1 : Cx) : I2 → I2 → Cx
  | i0, i0 => o0
  | i0, i1 => o1
  | i1, i0 => io0
  | i1, i1 => io1

set_option maxHeartbeats 4000000 in
theorem tetrad_metric_spinor (o0 o1 io0 io1 : Cx) (A A' B B' : I2) :
    cneg (sum2 fun al => sum2 fun be => sum2 fun ga => sum2 fun de =>
      cmul (cmul (epsC al be) (epsC ga de))
        (cmul (cmul (atom o0 o1 io0 io1 al A) (cconj (atom o0 o1 io0 io1 ga A')))
              (cmul (atom o0 o1 io0 io1 be B) (cconj (atom o0 o1 io0 io1 de B')))))
    = cneg (cmul (cmul (omegaC (atom o0 o1 io0 io1 i0) (atom o0 o1 io0 io1 i1))
                       (cconj (omegaC (atom o0 o1 io0 io1 i0) (atom o0 o1 io0 io1 i1))))
                 (cmul (epsC A B) (epsC A' B'))) := by
  obtain ⟨a, b⟩ := o0; obtain ⟨c, d⟩ := o1; obtain ⟨e, f⟩ := io0; obtain ⟨g, h⟩ := io1
  cases A <;> cases A' <;> cases B <;> cases B' <;>
  simp only [sum2, cadd, cneg, cmul, cconj, epsC, atom, omegaC, Cx.mk.injEq] <;>
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero,
    Int.sub_neg, Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

@[simp] def czero : Cx := ⟨0, 0⟩

theorem det_is_minus_eta (x0 x1 x2 x3 : Int) :
    csub (cmul (Xt x0 x1 x2 x3 i0 i0) (Xt x0 x1 x2 x3 i1 i1)) (cmul (Xt x0 x1 x2 x3 i0 i1) (Xt x0 x1 x2 x3 i1 i0))
    = creal (-(etaI x0 x1 x2 x3 x0 x1 x2 x3)) := by
  simp only [csub, cmul, Xt, creal, etaI, Cx.mk.injEq]
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

theorem single_molecule_null (xi0 xi1 : Cx) :
    csub (cmul (cmul xi0 (cconj xi0)) (cmul xi1 (cconj xi1)))
         (cmul (cmul xi0 (cconj xi1)) (cmul xi1 (cconj xi0))) = czero := by
  obtain ⟨a, b⟩ := xi0; obtain ⟨c, d⟩ := xi1
  simp only [csub, cmul, cconj, czero, Cx.mk.injEq]
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero, Int.sub_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

@[simp] def spin2 (p0 p1 : Cx) : I2 → Cx
  | i0 => p0
  | i1 => p1

theorem dyad_identity (p0 p1 q0 q1 : Cx) (A B : I2) :
    csub (cmul (spin2 p0 p1 A) (spin2 q0 q1 B)) (cmul (spin2 q0 q1 A) (spin2 p0 p1 B))
    = cmul (omegaC (spin2 p0 p1) (spin2 q0 q1)) (epsC A B) := by
  obtain ⟨a, b⟩ := p0; obtain ⟨c, d⟩ := p1; obtain ⟨e, f⟩ := q0; obtain ⟨g, h⟩ := q1
  cases A <;> cases B <;>
  simp only [csub, cmul, sum2, cadd, spin2, omegaC, epsC, Cx.mk.injEq] <;>
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero, Int.sub_neg,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

inductive I4 | e0 | e1 | e2 | e3
open I4
@[simp] def sigma : I4 → I2 → I2 → Cx
  | e0, i0, i0 => ⟨1, 0⟩ | e0, i1, i1 => ⟨1, 0⟩
  | e1, i0, i1 => ⟨1, 0⟩ | e1, i1, i0 => ⟨1, 0⟩
  | e2, i0, i1 => ⟨0, -1⟩ | e2, i1, i0 => ⟨0, 1⟩
  | e3, i0, i0 => ⟨1, 0⟩ | e3, i1, i1 => ⟨-1, 0⟩
  | _, _, _ => ⟨0, 0⟩

@[simp] def su2m (a b : Cx) : I2 → I2 → Cx
  | i0, i0 => a
  | i0, i1 => b
  | i1, i0 => ⟨-b.re, b.im⟩
  | i1, i1 => ⟨a.re, -a.im⟩

theorem su2_pseudoreal (a b : Cx) (A B : I2) :
    (sum2 fun C => sum2 fun D => cmul (cmul (sigma e2 A C) (cconj (su2m a b C D))) (sigma e2 D B)) = su2m a b A B := by
  obtain ⟨p, q⟩ := a; obtain ⟨r, s⟩ := b
  cases A <;> cases B <;>
  simp only [sum2, cadd, cmul, cconj, sigma, su2m, Cx.mk.injEq] <;>
  constructor <;>
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.neg_neg, Int.neg_zero, Int.sub_neg,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub] <;> omega
end Spinor

/-! ## 10. Tint and curvature molecules -/
namespace TintCurvature

/-- two atoms of one handedness: N(N+1)/2 spin-0 and N(N-1)/2 spin-1 (cleared by 2) -/
theorem two_atom_dims (n : Int) :
    n*(n+1) + 3*(n*(n-1)) = 2*n*(2*n-1) := by grind

/-- two molecules: sum of multiplicity x dimension over (j_L, j_R) equals C(2N,2)^2 -/
theorem two_molecule_dims (n : Int) :
    (n*(n+1))*(n*(n+1)) + 2*3*((n*(n+1))*(n*(n-1))) + 9*((n*(n-1))*(n*(n-1)))
      = (2*n*(2*n-1))*(2*n*(2*n-1)) := by grind

/-- four atoms of one handedness (dual Cauchy identity; cleared by 24) -/
theorem four_atom_dims (n : Int) :
    (2*n)*(2*n-1)*(2*n-2)*(2*n-3)
      = 5*(n*(n-1)*(n-2)*(n-3)) + 9*(n*(n+1)*(n-1)*(n-2)) + 2*(n*n*(n+1)*(n-1)) := by grind

/-- binomial coefficients by Pascal's rule -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show choose n 0 + choose n 1 = n + 1
    rw [choose_zero_right, ih]; omega

/-- [prop:weylmol] Lambda^4 C^N is empty below four tints ... -/
theorem weyl_needs_four_tints : ∀ N, N < 4 → choose N 4 = 0 := by decide
/-- ... a singlet at four tints ... -/
theorem weyl_singlet_at_four : choose 4 4 = 1 := by decide
/-- ... and a nontrivial multiplet above four tints. -/
theorem weyl_charged_above_four (m : Nat) : 5 ≤ choose (5 + m) 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : choose (5 + (m + 1)) 4 = choose (5 + m) 3 + choose (5 + m) 4 := by
      show choose ((5 + m) + 1) (3 + 1) = _
      rfl
    omega

theorem ricci_needs_two_tints : choose 1 2 = 0 ∧ choose 2 2 = 1 := by decide

theorem weyl_copies_at_four :
    choose 4 4 = 1 ∧ 4*4*(4*4-1)/12 = 20 ∧ 1*20 + 20*1 = 40 := by decide

theorem tint_dims_at_four :
    4*3/2 = 6 ∧ 4*5/2 = 10 ∧ 6*6 = 1+15+20 ∧ 10*10 = 1+15+84 ∧
    20*20 = 1+15+20+84+175+105 ∧ 5 + 3*15 + 1*20 = 70 ∧ choose 8 4 = 70 := by decide

theorem curvature_components : 4*4*(4*4-1)/12 = 20 ∧ 2*5 + 9 + 1 = 20 ∧ 4*(4+1)/2 = 10 := by decide

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + inversions xs
/-- the partner exchange is an odd permutation -/
theorem exchange_is_odd : inversions [0,3,2,1] = 3 ∧ inversions [0,3,2,1] % 2 = 1 := by decide

/-- [prop:patch] Young diagrams with at most two rows and at most N columns -/
def diagrams : Nat → Nat
  | 0 => 1
  | n + 1 => diagrams n + (n + 2)

theorem patch_count (N : Nat) : 2 * diagrams N = (N + 1) * (N + 2) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show 2 * (diagrams n + (n + 2)) = (n + 1 + 1) * (n + 1 + 2)
    have e1 : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 1 + 2) + (n + 1 + 2) :=
      Nat.succ_mul (n + 1) (n + 1 + 2)
    have e2 : (n + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + (n + 1) :=
      Nat.mul_succ (n + 1) (n + 2)
    omega

theorem choose_two (m : Nat) : 2 * choose (m + 1) 2 = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : choose (m + 1 + 1) 2 = choose (m + 1) 1 + choose (m + 1) 2 := rfl
    rw [h, choose_one]
    have e1 : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 1) + (m + 1) := Nat.succ_mul (m + 1) (m + 1)
    have e2 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
    omega

theorem patch_count_choose (N : Nat) : diagrams N = choose (N + 2) 2 := by
  have P := patch_count N
  have Q : 2 * choose (N + 2) 2 = (N + 2) * (N + 1) := choose_two (N + 1)
  have C : (N + 2) * (N + 1) = (N + 1) * (N + 2) := Nat.mul_comm _ _
  omega

/-- direct enumeration of pairs N >= l1 >= l2 >= 0 -/
def enum_diagrams (N : Nat) : Nat :=
  (List.range (N + 1)).foldr
    (fun a acc => acc + ((List.range (N + 1)).filter (fun b => decide (b ≤ a))).length) 0
theorem patch_enumeration : ∀ N, N < 9 → enum_diagrams N = diagrams N := by decide
theorem patch_fifteen : diagrams 4 = 15 := by decide

/-- [prop:zphys] sum_p C(g,p)^2 = C(2g,g) for g <= 6 -/
def sum_sq_choose (g : Nat) : Nat → Nat
  | 0 => choose g 0 * choose g 0
  | p + 1 => sum_sq_choose g p + choose g (p + 1) * choose g (p + 1)
theorem vandermonde_small : ∀ g, g < 7 → sum_sq_choose g g = choose (2 * g) g := by decide

/-- Cauchy-Binet normalization of the tint-invariant metric at four tints -/
theorem tint_metric_norm (ur0 ui0 vr0 vi0 ur1 ui1 vr1 vi1 ur2 ui2 vr2 vi2 ur3 ui3 vr3 vi3 : Int) :
  (ui0^2 + ui1^2 + ui2^2 + ui3^2 + ur0^2 + ur1^2 + ur2^2 + ur3^2)*(vi0^2 + vi1^2 + vi2^2 + vi3^2 + vr0^2 + vr1^2 + vr2^2 + vr3^2) - (ui0*vi0 + ui1*vi1 + ui2*vi2 + ui3*vi3 + ur0*vr0 + ur1*vr1 + ur2*vr2 + ur3*vr3)^2 - (ui0*vr0 + ui1*vr1 + ui2*vr2 + ui3*vr3 - ur0*vi0 - ur1*vi1 - ur2*vi2 - ur3*vi3)^2 = (-ui0*vi1 + ui1*vi0 + ur0*vr1 - ur1*vr0)^2 + (-ui0*vi2 + ui2*vi0 + ur0*vr2 - ur2*vr0)^2 + (-ui0*vi3 + ui3*vi0 + ur0*vr3 - ur3*vr0)^2 + (ui0*vr1 - ui1*vr0 + ur0*vi1 - ur1*vi0)^2 + (ui0*vr2 - ui2*vr0 + ur0*vi2 - ur2*vi0)^2 + (ui0*vr3 - ui3*vr0 + ur0*vi3 - ur3*vi0)^2 + (-ui1*vi2 + ui2*vi1 + ur1*vr2 - ur2*vr1)^2 + (-ui1*vi3 + ui3*vi1 + ur1*vr3 - ur3*vr1)^2 + (ui1*vr2 - ui2*vr1 + ur1*vi2 - ur2*vi1)^2 + (ui1*vr3 - ui3*vr1 + ur1*vi3 - ur3*vi1)^2 + (-ui2*vi3 + ui3*vi2 + ur2*vr3 - ur3*vr2)^2 + (ui2*vr3 - ui3*vr2 + ur2*vi3 - ur3*vi2)^2 := by grind

/-- anomaly bookkeeping -/
theorem tint_anomaly_counts :
    (1:Int) + 1 = 2 ∧ (1:Int) + (-1) = 0 ∧ 4*(1:Int) + 4*1 = 8 ∧ 4*(1:Int) + 4*(-1) = 0 := by decide

end TintCurvature

/-! ## 11. Structure of the constraint -/
namespace ConstraintStructure
open MolecularWDW

variable {K : Nat}

/-- H(cL, cR) = sum_k eps_k (cL m_k + cR n_k) in normal modes -/
def energy2 (cL cR : Int) (ε : Fin K → Int) (s : Config K) : Int :=
  sumFin K (fun k => ε k * (cL * ind (s.m k) + cR * ind (s.n k)))

theorem sumFin_nonneg {K : Nat} (f : Fin K → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin K f := by
  induction K with
  | zero => exact Int.le_refl 0
  | succ K ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last K)
    omega

theorem sumFin_nonneg_zero {K : Nat} (f : Fin K → Int) (h : ∀ i, 0 ≤ f i)
    (hs : sumFin K f = 0) : ∀ i, f i = 0 := by
  induction K with
  | zero => intro i; exact i.elim0
  | succ K ih =>
    intro i
    simp only [sumFin] at hs
    have h1 := sumFin_nonneg (fun j => f j.castSucc) (fun j => h _)
    have h2 := h (Fin.last K)
    have hl : f (Fin.last K) = 0 := by omega
    have hrest : sumFin K (fun j => f j.castSucc) = 0 := by omega
    by_cases hi : i.val < K
    · have e : (⟨i.val, hi⟩ : Fin K).castSucc = i := Fin.eq_of_val_eq rfl
      have h3 := ih (fun j => f j.castSucc) (fun j => h _) hrest ⟨i.val, hi⟩
      simp only [e] at h3
      exact h3
    · have e : i = Fin.last K := Fin.eq_of_val_eq (by have := i.isLt; simp; omega)
      rw [e]; exact hl

/-- [prop:mirrorodd](i) same-sign coefficients: only the empty configuration -/
theorem same_sign_trivial (cL cR : Int) (ε : Fin K → Int) (s : Config K)
    (hL : 0 < cL) (hR : 0 < cR) (hε : ∀ k, 0 < ε k) (hE : energy2 cL cR ε s = 0) :
    ∀ k, s.m k = false ∧ s.n k = false := by
  have nn : ∀ k, 0 ≤ ε k * (cL * ind (s.m k) + cR * ind (s.n k)) := by
    intro k
    apply Int.mul_nonneg (Int.le_of_lt (hε k))
    cases s.m k <;> cases s.n k <;> simp only [ind_true, ind_false] <;> omega
  intro k
  have hz := sumFin_nonneg_zero _ nn hE k
  have hk := hε k
  cases hm : s.m k <;> cases hn : s.n k <;> simp only [hm, hn, ind_true, ind_false] at hz
  · exact ⟨rfl, rfl⟩
  all_goals
    rcases Int.mul_eq_zero.mp hz with h | h <;> omega

/-- [prop:mirrorodd](ii) opposite signs, generic ratio -/
def joint_indep (cL cR : Int) (ε : Fin K → Int) : Prop :=
  ∀ f g : Fin K → Int, (∀ k, 0 ≤ f k ∧ f k ≤ 1 ∧ 0 ≤ g k ∧ g k ≤ 1) →
    sumFin K (fun k => f k * (cL * ε k) + g k * (cR * ε k)) = 0 → ∀ k, f k = 0 ∧ g k = 0

theorem generic_ratio_trivial (cL cR : Int) (ε : Fin K → Int) (s : Config K)
    (JI : joint_indep cL cR ε) (hE : energy2 cL cR ε s = 0) :
    ∀ k, s.m k = false ∧ s.n k = false := by
  intro k
  have e : sumFin K (fun j => ind (s.m j) * (cL * ε j) + ind (s.n j) * (cR * ε j))
      = energy2 cL cR ε s := by
    unfold energy2; apply sumFin_congr; intro j; grind
  have hb : ∀ j, 0 ≤ ind (s.m j) ∧ ind (s.m j) ≤ 1 ∧ 0 ≤ ind (s.n j) ∧ ind (s.n j) ≤ 1 := by
    intro j; cases s.m j <;> cases s.n j <;> simp [ind]
  have h := JI (fun j => ind (s.m j)) (fun j => ind (s.n j)) hb (e.trans hE) k
  cases hm : s.m k <;> cases hn : s.n k <;> simp [hm, hn, ind] at h ⊢

/-- the hypothesis is satisfiable: cL = 1, cR = -2, levels 1 and 5 -/
def eps15 : Fin 2 → Int := fun k => if k.val = 0 then 1 else 5

theorem joint_indep_witness : joint_indep 1 (-2) eps15 := by
  intro f g hb hs k
  have h0 := hb ⟨0, by decide⟩
  have h1 := hb ⟨1, by decide⟩
  simp [sumFin, eps15] at hs
  match k with
  | ⟨0, _⟩ => omega
  | ⟨1, _⟩ => omega

/-- [prop:mirrorodd](iii) cR = -cL gives (cL times) the mirror-odd constraint -/
theorem opposite_sign_is_H (cc : Int) (ε : Fin K → Int) (s : Config K) :
    energy2 cc (-cc) ε s = cc * energy ε s := by
  unfold energy2 energy
  rw [Int.mul_comm, ← sumFin_mul_right]
  apply sumFin_congr
  intro k
  grind

/-- [prop:pairing] U(1) charges of the elementary operators -/
inductive Op | adag | aop | bdag | bop
open Op
def q_tint : Op → Int | aop => 1 | adag => -1 | bop => -1 | bdag => 1
def q_mol : Op → Int | aop => 1 | adag => -1 | bop => 1 | bdag => -1
def charge (q : Op → Int) (l : List Op) : Int := l.foldr (fun o acc => q o + acc) 0

theorem tetrad_must_pair :
    charge q_tint [adag, aop] = 0 ∧ charge q_tint [bdag, bop] = 0 ∧
    charge q_tint [aop, bop] = 0 ∧ charge q_tint [bdag, adag] = 0 ∧
    charge q_tint [adag, bop] = -2 ∧ charge q_tint [bdag, aop] = 2 ∧
    charge q_mol [aop, bop] = 2 ∧ charge q_mol [adag, bop] = 0 := by decide

/-- [eq:reversal] edge reversal + equal condensates force kappa_b = -kappa_f -/
theorem orientation_from_reversal (kf kb alpha y : Int) (ha : alpha ≠ 0)
    (h1 : kf * alpha = y) (h2 : kb * alpha = -y) : kb = -kf := by
  have h : (kb + kf) * alpha = 0 := by rw [Int.add_mul]; omega
  rcases Int.mul_eq_zero.mp h with h3 | h3
  · omega
  · exact absurd h3 ha

end ConstraintStructure

/-! ## 12. Cell complex: the boundary of a boundary vanishes -/
namespace CellComplex

inductive Crd | z0 | z1 | fr
  deriving DecidableEq
open Crd

abbrev Cell := Crd × Crd × Crd

def isfree : Crd → Int | fr => 1 | _ => 0
def sgnZ (t : Int) : Int := if t % 2 = 0 then 1 else -1

def bnd : Cell → List (Int × Cell)
  | (a1, a2, a3) =>
    (match a1 with | fr => [(1, (z1, a2, a3)), (-1, (z0, a2, a3))] | _ => []) ++
    (match a2 with | fr => [(sgnZ (isfree a1), (a1, z1, a3)), (-(sgnZ (isfree a1)), (a1, z0, a3))] | _ => []) ++
    (match a3 with | fr => [(sgnZ (isfree a1 + isfree a2), (a1, a2, z1)),
                            (-(sgnZ (isfree a1 + isfree a2)), (a1, a2, z0))] | _ => [])

def bndChain (ch : List (Int × Cell)) : List (Int × Cell) :=
  ch.foldr (fun p acc => (bnd p.2).map (fun q => (p.1 * q.1, q.2)) ++ acc) []

def coeff (ch : List (Int × Cell)) (c : Cell) : Int :=
  ch.foldr (fun p acc => (if p.2 = c then p.1 else 0) + acc) 0

def crds : List Crd := [z0, z1, fr]
def allCells : List Cell :=
  crds.foldr (fun a acc => crds.foldr (fun b acc2 => crds.foldr (fun c acc3 => (a, b, c) :: acc3) acc2) acc) []

def dd_zero_ok : Bool :=
  allCells.all (fun c => allCells.all (fun e => coeff (bndChain (bnd c)) e == 0))

/-- d(d c) = 0 for all 27 cells of the cube -/
theorem boundary_of_boundary : dd_zero_ok = true := by decide

def theCube : Cell := (fr, fr, fr)
theorem cube_has_six_faces : (bnd theCube).length = 6 := by decide

def edges : List Cell := allCells.filter (fun c => isfree c.1 + isfree c.2.1 + isfree c.2.2 == 1)
theorem edges_shared_twice : edges.length = 12 ∧
    edges.all (fun e => ((bndChain (bnd theCube)).filter (fun p => p.2 == e)).length == 2
                         && coeff (bndChain (bnd theCube)) e == 0) = true := by decide

end CellComplex

/-! ## 13. Linearized geometry: closure, link action, TT curvature -/
namespace Linearized

def lc : Nat → Nat → Nat → Int
  | 0, 1, 2 => 1 | 1, 2, 0 => 1 | 2, 0, 1 => 1
  | 0, 2, 1 => -1 | 2, 1, 0 => -1 | 1, 0, 2 => -1
  | _, _, _ => 0

section Closure
variable (p pc A B : Int)

def ph : Nat → Int | 2 => p | _ => 0
def phc : Nat → Int | 2 => pc | _ => 0
def de : Nat → Nat → Int
  | 0, 0 => A | 1, 1 => -A | 0, 1 => B | 1, 0 => B | _, _ => 0
/-- closed form of the closure connection, times y -/
def Th (r mu : Nat) : Int := p * (lc r 2 0 * de A B 0 mu + lc r 2 1 * de A B 1 mu)
def Thc (r mu : Nat) : Int := pc * (lc r 2 0 * de A B 0 mu + lc r 2 1 * de A B 1 mu)
def closure (mu nu i : Nat) : Int :=
  ph p mu * de A B i nu - ph p nu * de A B i mu
  + (lc i 0 nu * Th p A B 0 mu + lc i 1 nu * Th p A B 1 mu + lc i 2 nu * Th p A B 2 mu)
  - (lc i 0 mu * Th p A B 0 nu + lc i 1 mu * Th p A B 1 nu + lc i 2 mu * Th p A B 2 nu)

/-- [prop:closure] the closed form solves the nine independent closure equations (mu < nu) -/
theorem closure_solved :
    closure p A B 0 1 0 = 0 ∧ closure p A B 0 1 1 = 0 ∧ closure p A B 0 1 2 = 0 ∧
    closure p A B 0 2 0 = 0 ∧ closure p A B 0 2 1 = 0 ∧ closure p A B 0 2 2 = 0 ∧
    closure p A B 1 2 0 = 0 ∧ closure p A B 1 2 1 = 0 ∧ closure p A B 1 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [closure, Th, de, ph, lc] <;> grind

def sum3 (f : Nat → Int) : Int := f 0 + f 1 + f 2
def kin : Int := sum3 (fun r => sum3 (fun mu => Th p A B r mu * Thc pc A B r mu))
def Fm (mu nu r : Nat) : Int := ph p mu * Th p A B r nu - ph p nu * Th p A B r mu
def Fmc (mu nu r : Nat) : Int := phc pc mu * Thc pc A B r nu - phc pc nu * Thc pc A B r mu
def mag : Int := sum3 (fun r => Fm p A B 0 1 r * Fmc pc A B 0 1 r + Fm p A B 0 2 r * Fmc pc A B 0 2 r
                               + Fm p A B 1 2 r * Fmc pc A B 1 2 r)
def de_norm : Int := sum3 (fun i => sum3 (fun mu => de A B i mu * de A B i mu))

/-- [prop:closure] kinetic link term d^2 |de|^2 (times y^2) -/
theorem link_action_kinetic : kin p pc A B = p * pc * de_norm A B := by
  simp only [kin, sum3, Th, Thc, de, de_norm, lc]; grind
/-- [prop:closure] magnetic link term d^4 |de|^2 (times y^2) -/
theorem link_action_magnetic : mag p pc A B = p * pc * (p * pc) * de_norm A B := by
  simp only [mag, Fm, Fmc, sum3, Th, Thc, ph, phc, de, de_norm, lc]; grind
end Closure

def Tm (t00 t01 t02 t10 t11 t12 t20 t21 t22 : Int) : Nat → Nat → Int
  | 0, 0 => t00 | 0, 1 => t01 | 0, 2 => t02 | 1, 0 => t10 | 1, 1 => t11 | 1, 2 => t12
  | 2, 0 => t20 | 2, 1 => t21 | _, _ => t22
def hom (T : Nat → Nat → Int) (mu nu i : Nat) : Int :=
  (lc i 0 nu * T 0 mu + lc i 1 nu * T 1 mu + lc i 2 nu * T 2 mu)
  - (lc i 0 mu * T 0 nu + lc i 1 mu * T 1 nu + lc i 2 mu * T 2 nu)

/-- closure fixes the connection uniquely -/
theorem closure_unique (t00 t01 t02 t10 t11 t12 t20 t21 t22 : Int)
    (h1 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 1 0 = 0)
    (h2 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 1 1 = 0)
    (h3 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 1 2 = 0)
    (h4 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 2 0 = 0)
    (h5 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 2 1 = 0)
    (h6 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 0 2 2 = 0)
    (h7 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 1 2 0 = 0)
    (h8 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 1 2 1 = 0)
    (h9 : hom (Tm t00 t01 t02 t10 t11 t12 t20 t21 t22) 1 2 2 = 0) :
    t00 = 0 ∧ t01 = 0 ∧ t02 = 0 ∧ t10 = 0 ∧ t11 = 0 ∧ t12 = 0 ∧ t20 = 0 ∧ t21 = 0 ∧ t22 = 0 := by
  simp only [hom, Tm, lc] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega

section TT
variable (q w : Int)
def kv : Nat → Int | 0 => -w | 3 => q | _ => 0
def etaN : Nat → Int | 0 => -1 | _ => 1
def cross : Nat → Nat → Int | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0
def plus : Nat → Nat → Int | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0
def Tc (e : Nat → Nat → Int) (m n r s : Nat) : Int :=
  kv q w n * kv q w r * e m s + kv q w m * kv q w s * e n r
  - kv q w m * kv q w r * e n s - kv q w n * kv q w s * e m r
def sum4 (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3
def sq (e : Nat → Nat → Int) (m n : Nat) : Int :=
  sum4 (fun r => sum4 (fun s => Tc q w e m n r s * Tc q w e m n r s * etaN m * etaN n * etaN r * etaN s))
def rot (e : Nat → Nat → Int) : Int :=
  sum4 (fun m => sum4 (fun n => if m ≠ 0 ∧ n ≠ 0 then sq q w e m n else 0))
def boost (e : Nat → Nat → Int) : Int :=
  sum4 (fun m => sum4 (fun n => if (m = 0 ∧ n ≠ 0) ∨ (m ≠ 0 ∧ n = 0) then sq q w e m n else 0))
def full (e : Nat → Nat → Int) : Int := sum4 (fun m => sum4 (fun n => sq q w e m n))

/-- [eq:sectors] (times 4) for the cross polarization -/
theorem tt_sectors_cross :
    rot q w cross = 4 * (2 * q^2 * (q^2 - w^2)) ∧ boost q w cross = 4 * (-2 * w^2 * (q^2 - w^2)) ∧
    full q w cross = 4 * (2 * (q^2 - w^2)^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rot, boost, full, sq, sum4, Tc, kv, etaN, cross] <;> grind
/-- [eq:sectors] (times 4) for the plus polarization -/
theorem tt_sectors_plus :
    rot q w plus = 4 * (2 * q^2 * (q^2 - w^2)) ∧ boost q w plus = 4 * (-2 * w^2 * (q^2 - w^2)) ∧
    full q w plus = 4 * (2 * (q^2 - w^2)^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rot, boost, full, sq, sum4, Tc, kv, etaN, plus] <;> grind
end TT

section Breathing
variable (p pc A : Int)

/-- transverse breathing perturbation for q along z: (xx, yy) = (A, A), helicity 0 -/
def deb : Nat → Nat → Int | 0, 0 => A | 1, 1 => A | _, _ => 0
def Thb (r mu : Nat) : Int := p * (lc r 2 0 * deb A 0 mu + lc r 2 1 * deb A 1 mu)
def Thbc (r mu : Nat) : Int := pc * (lc r 2 0 * deb A 0 mu + lc r 2 1 * deb A 1 mu)
def closure_b (mu nu i : Nat) : Int :=
  ph p mu * deb A i nu - ph p nu * deb A i mu
  + (lc i 0 nu * Thb p A 0 mu + lc i 1 nu * Thb p A 1 mu + lc i 2 nu * Thb p A 2 mu)
  - (lc i 0 mu * Thb p A 0 nu + lc i 1 mu * Thb p A 1 nu + lc i 2 mu * Thb p A 2 nu)
def kin_b : Int := sum3 (fun r => sum3 (fun mu => Thb p A r mu * Thbc pc A r mu))
def Fb (mu nu r : Nat) : Int := ph p mu * Thb p A r nu - ph p nu * Thb p A r mu
def Fbc (mu nu r : Nat) : Int := phc pc mu * Thbc pc A r nu - phc pc nu * Thbc pc A r mu
def mag_b : Int := sum3 (fun r => Fb p A 0 1 r * Fbc pc A 0 1 r + Fb p A 0 2 r * Fbc pc A 0 2 r
                                 + Fb p A 1 2 r * Fbc pc A 1 2 r)
def norm_b : Int := sum3 (fun i => sum3 (fun mu => deb A i mu * deb A i mu))

/-- [prop:linkspec] the closure connection solves closure for the breathing mode -/
theorem breathing_closure_solved :
    closure_b p A 0 1 0 = 0 ∧ closure_b p A 0 1 1 = 0 ∧ closure_b p A 0 1 2 = 0 ∧
    closure_b p A 0 2 0 = 0 ∧ closure_b p A 0 2 1 = 0 ∧ closure_b p A 0 2 2 = 0 ∧
    closure_b p A 1 2 0 = 0 ∧ closure_b p A 1 2 1 = 0 ∧ closure_b p A 1 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [closure_b, Thb, deb, ph, lc] <;> grind
/-- [prop:linkspec] its link action is d^2 (d^2 - omega^2) |de|^2 (times y^2) -/
theorem breathing_link_action :
    kin_b p pc A = p * pc * norm_b A ∧ mag_b p pc A = p * pc * (p * pc) * norm_b A := by
  constructor
  · simp only [kin_b, sum3, Thb, Thbc, deb, norm_b, lc]; grind
  · simp only [mag_b, Fb, Fbc, sum3, Thb, Thbc, ph, phc, deb, norm_b, lc]; grind
end Breathing

def cre (x y u v : Int) : Int := x * u - y * v
def cim (x y u v : Int) : Int := x * v + y * u
def n2 (x y : Int) : Int := x * x + y * y
def Fsq (a1 b1 c1 d1 a2 b2 c2 d2 : Int) : Int :=
  n2 (cre a1 b1 c2 d2 - cre a2 b2 c1 d1) (cim a1 b1 c2 d2 - cim a2 b2 c1 d1)

/-- [prop:linkspec] Lagrange identity for the lattice field strength of one spin component -/
theorem link_magnetic_lagrange (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    Fsq a1 b1 c1 d1 a2 b2 c2 d2 + Fsq a1 b1 c1 d1 a3 b3 c3 d3 + Fsq a2 b2 c2 d2 a3 b3 c3 d3
    = (n2 a1 b1 + n2 a2 b2 + n2 a3 b3) * (n2 c1 d1 + n2 c2 d2 + n2 c3 d3)
      - n2 (a1 * c1 + b1 * d1 + a2 * c2 + b2 * d2 + a3 * c3 + b3 * d3)
           (b1 * c1 - a1 * d1 + b2 * c2 - a2 * d2 + b3 * c3 - a3 * d3) := by
  simp only [Fsq, n2, cre, cim]; grind

end Linearized

/-! ## 14. Gravity models -/
namespace GravityModels

theorem quad_reduction (k0 k1 k2 R2 S2 C2 : Int) :
    12*(k0*R2 + k1*S2 + k2*C2)
      = (12*k0 + k1)*R2 + (6*k1 + 12*k2)*C2 - k1*(6*C2 - 12*S2 + R2) := by grind

theorem stelle_molecular (k0 k1 k2 a12 b : Int)
    (ha : a12 = 12*k0 - 3*k1 - 8*k2) (hb : b = k1 + 2*k2) :
    3*a12 + 12*b = 36*k0 + 3*k1 := by omega

theorem fR_from_positive_energies (k1 k2 : Int) (h1 : 0 ≤ k1) (h2 : 0 ≤ k2)
    (h : k1 + 2*k2 = 0) : k1 = 0 ∧ k2 = 0 := by omega

/-- [prop:positivity] -/
theorem positivity_forces_R2 (a b c d : Int)
    (h : ∀ r s w p : Int, 0 ≤ a*(r*r) + b*s + c*w + d*p) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ 0 ≤ a := by
  have h1 := h 0 1 0 0
  have h2 := h 0 (-1) 0 0
  have h3 := h 0 0 1 0
  have h4 := h 0 0 (-1) 0
  have h5 := h 0 0 0 1
  have h6 := h 0 0 0 (-1)
  have h7 := h 1 0 0 0
  simp at h1 h2 h3 h4 h5 h6 h7
  omega

theorem fR_dS_condition (R L β : Int) :
    (1 + 2*β*R)*R - 2*(R - 2*L + β*R*R) = 4*L - R := by grind
theorem scalaron_numerator (L β : Int) : (1 + 2*β*(4*L)) - (4*L)*(2*β) = 1 := by grind
theorem pure_R2_scale_free (R c : Int) : (2*c*R)*R - 2*(c*R*R) = 0 := by grind

theorem scalar_tensor_static_vacuum (R L β ξ P m2 : Int) (hm : m2 = -(ξ*R)) :
    ((1 + 2*β*R - ξ*P)*R - 2*(R - 2*L + β*R*R - ξ*R*P) + 2*m2*P = 0)
      ↔ R*(1 + ξ*P) = 4*L := by
  subst hm
  constructor
  · intro h; grind
  · intro h; grind

end GravityModels

/-! ## 15. Cleared-denominator forms of the field-theory formulas -/
namespace FieldIdentities

/-- [eq:scalaron] f' - Rbar f'' = alpha, so m_f^2 = alpha/(6 beta) -/
theorem scalaron_mass (α β R : Int) : (α + 2 * β * R) - R * (2 * β) = α := by grind
theorem scalaron_mass_FL (xi Phi2 β R : Int) :
    ((1 - xi * Phi2) + 2 * β * R) - R * (2 * β) = 1 - xi * Phi2 := by grind
/-- [prop:stelle] Ricci and Weyl bases agree -/
theorem stelle_masses (c bR aW : Int) (h1 : 3 * bR = c) (h2 : aW = 2 * c) :
    2 * (3 * (-c) + 4 * c) = 2 * c ∧ 6 * bR = 2 * c ∧ 4 * c = 2 * aW := by omega
theorem stelle_no_stable_c (c : Int) : ¬ (0 < 2 * c ∧ 0 < -(4 * c)) := by omega
theorem starobinsky_potential (M F R : Int) (hR : 3 * (M * M) * (F - 1) = R) :
    6 * (M * M) * (R * F) - (6 * (M * M) * R + R * R) = R * R := by
  have key : 6 * (M * M) * (R * F) - (6 * (M * M) * R + R * R) - R * R
           = R * (3 * (M * M) * (F - 1) - R) + R * (3 * (M * M) * (F - 1) - R) := by
    rw [show (6 : Int) = 3 + 3 from rfl]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    omega
  rw [hR, Int.sub_self, Int.mul_zero, Int.add_zero] at key; omega
theorem R2_coefficient (N M Mp p As : Int)
    (hAs : 24 * (p * p) * (Mp * Mp) * As = N * N * (M * M)) :
    Mp * Mp * (288 * (p * p) * As) = 12 * (M * M) * (N * N) := by
  have h12 : Mp * Mp * (288 * (p * p) * As) = 12 * (24 * (p * p) * (Mp * Mp) * As) := by
    rw [show (288 : Int) = 12 * 24 from rfl]; simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
  rw [h12, hAs]; simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
/-- [prop:closure] cleared: y^2 K = d^2 (d^2 - w^2) n, vanishing on the lattice light cone -/
theorem link_action_light_cone (d2 w2 n : Int) :
    d2 * d2 * n - w2 * d2 * n = d2 * (d2 - w2) * n ∧ (w2 = d2 → d2 * d2 * n - w2 * d2 * n = 0) := by
  constructor
  · grind
  · intro h; subst h; grind
/-- with an induced Einstein term the pole stays at w^2 = q^2 -/
theorem single_pole_with_einstein (q2 w2 M2 y2 : Int) (hy : 0 < y2) (hM : 0 ≤ M2) (hq : 0 ≤ q2)
    (h : (q2 - w2) * (M2 * y2 + q2) = 0) : w2 = q2 ∨ (q2 = 0 ∧ M2 = 0) := by
  rcases Int.mul_eq_zero.mp h with h1 | h1
  · left; omega
  · right
    have hMy : 0 ≤ M2 * y2 := Int.mul_nonneg hM (Int.le_of_lt hy)
    have hq0 : q2 = 0 := by omega
    have hMy0 : M2 * y2 = 0 := by omega
    rcases Int.mul_eq_zero.mp hMy0 with h2 | h2
    · exact ⟨hq0, h2⟩
    · omega

end FieldIdentities

/-! ## 16. Audit: no `sorry`; only Lean's standard axioms -/
#print axioms MolecularWDW.car_c
#print axioms MolecularWDW.car_d
#print axioms MolecularWDW.pauli_c
#print axioms MolecularWDW.cdag_anticomm
#print axioms MolecularWDW.c_cdag_anticomm
#print axioms MolecularWDW.ddag_anticomm
#print axioms MolecularWDW.cdag_ddag_anticomm
#print axioms MolecularWDW.molecules_commute
#print axioms MolecularWDW.molecule_pauli
#print axioms MolecularWDW.molecule_hardcore
#print axioms MolecularWDW.molecule_cross
#print axioms MolecularWDW.molecule_atom_comm_c
#print axioms MolecularWDW.molecule_atom_comm_d
#print axioms MolecularWDW.H_diag
#print axioms MolecularWDW.H_mirror
#print axioms MolecularWDW.H_Xdag_comm
#print axioms MolecularWDW.wdw_molecular_solution
#print axioms MolecularWDW.molecules_at_occ
#print axioms MolecularWDW.molecules_support
#print axioms MolecularWDW.distinct_solutions
#print axioms MolecularWDW.molecules_repeat
#print axioms MolecularWDW.bcs_solution
#print axioms MolecularWDW.pair_shift
#print axioms MolecularWDW.balance_iff
#print axioms MolecularWDW.zero_point_cancellation
#print axioms MolecularWDW.no_go
#print axioms MolecularWDW.kernel_scale
#print axioms MolecularWDW.stelle_channel_tachyon
#print axioms MolecularWDW.kernel_molecular
#print axioms MolecularWDW.sign_indep_witness
#print axioms Spinor.eta_from_pairing
#print axioms Spinor.det_is_minus_eta
#print axioms Spinor.single_molecule_null
#print axioms Spinor.dyad_identity
#print axioms Spinor.tetrad_metric_spinor
#print axioms Spinor.su2_pseudoreal
#print axioms TintCurvature.two_atom_dims
#print axioms TintCurvature.two_molecule_dims
#print axioms TintCurvature.four_atom_dims
#print axioms TintCurvature.weyl_needs_four_tints
#print axioms TintCurvature.weyl_singlet_at_four
#print axioms TintCurvature.weyl_charged_above_four
#print axioms TintCurvature.ricci_needs_two_tints
#print axioms TintCurvature.weyl_copies_at_four
#print axioms TintCurvature.tint_dims_at_four
#print axioms TintCurvature.curvature_components
#print axioms TintCurvature.exchange_is_odd
#print axioms TintCurvature.patch_count
#print axioms TintCurvature.patch_count_choose
#print axioms TintCurvature.patch_enumeration
#print axioms TintCurvature.patch_fifteen
#print axioms TintCurvature.vandermonde_small
#print axioms TintCurvature.tint_metric_norm
#print axioms TintCurvature.tint_anomaly_counts
#print axioms ConstraintStructure.same_sign_trivial
#print axioms ConstraintStructure.generic_ratio_trivial
#print axioms ConstraintStructure.joint_indep_witness
#print axioms ConstraintStructure.opposite_sign_is_H
#print axioms ConstraintStructure.tetrad_must_pair
#print axioms ConstraintStructure.orientation_from_reversal
#print axioms CellComplex.boundary_of_boundary
#print axioms CellComplex.cube_has_six_faces
#print axioms CellComplex.edges_shared_twice
#print axioms Linearized.closure_solved
#print axioms Linearized.link_action_kinetic
#print axioms Linearized.link_action_magnetic
#print axioms Linearized.closure_unique
#print axioms Linearized.tt_sectors_cross
#print axioms Linearized.tt_sectors_plus
#print axioms Linearized.breathing_closure_solved
#print axioms Linearized.breathing_link_action
#print axioms Linearized.link_magnetic_lagrange
#print axioms GravityModels.quad_reduction
#print axioms GravityModels.stelle_molecular
#print axioms GravityModels.fR_from_positive_energies
#print axioms GravityModels.positivity_forces_R2
#print axioms GravityModels.fR_dS_condition
#print axioms GravityModels.scalaron_numerator
#print axioms GravityModels.pure_R2_scale_free
#print axioms GravityModels.scalar_tensor_static_vacuum
#print axioms FieldIdentities.scalaron_mass
#print axioms FieldIdentities.scalaron_mass_FL
#print axioms FieldIdentities.stelle_masses
#print axioms FieldIdentities.stelle_no_stable_c
#print axioms FieldIdentities.starobinsky_potential
#print axioms FieldIdentities.R2_coefficient
#print axioms FieldIdentities.link_action_light_cone
#print axioms FieldIdentities.single_pole_with_einstein
