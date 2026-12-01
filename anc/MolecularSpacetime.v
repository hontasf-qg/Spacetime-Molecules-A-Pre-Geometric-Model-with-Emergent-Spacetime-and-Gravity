(* ===========================================================================
   MolecularSpacetime.v
   Rocq (Coq >= 8.18) formalization accompanying the paper

     "Spacetime Molecules and the Superfluid Continuum:
      Gravitation and Observational Predictions"

   Written separately from the companion Lean 4 file MolecularSpacetime.lean, with a
   different encoding (occupations are lists of booleans; Jordan-Wigner signs from prefix
   counts; spinor identities over an arbitrary commutative ring).  Only the informal
   statements and the theorem names are shared.

   CONTENTS (paper labels in brackets)
   Part A  FockSpace: exact solution of the constraint with fermionic atoms
           [prop:hardcore, thm:kernel, prop:zp, prop:condensate, prop:fieldeq, thm:nogo,
            prop:scale]
   Part B  SpinorIdentities: [eq:etaeps], [prop:null], [prop:tetrad], [prop:kramers]
   Part E  TintCurvature: Fermi-statistics counting for curvature molecules and tint
           [prop:weylmol, prop:patch, prop:zphys, prop:tintmetric]
   Part F  ConstraintStructure: [prop:mirrorodd], [prop:pairing], [eq:reversal]
   Part G  CellComplex: boundary of a boundary [sec:bianchi]
   Part H  Linearized: closure fixes the connection; link action of TT waves;
           rotation and boost sectors of Riemann^2 [prop:closure, eq:sectors]
   Part I  GravityModels: quadratic invariants, Stelle masses, positivity, f(R)
           [prop:stelle, prop:positivity, eq:scalaron]
   Part J  FieldIdentities over the reals
   Final section: Print Assumptions for every main theorem.

   Build:  coqc MolecularSpacetime.v      (tested with Coq 8.18.0, standard library only)
   =========================================================================== *)

From Coq Require Import ZArith Lia List Arith Bool Ring Field.
From Coq Require Import Reals Lra.
Import ListNotations.

(* ===================================================================== *)
(** * Part A. Exact solution of the constraint                           *)
(* ===================================================================== *)

Module FockSpace.
Open Scope nat_scope.

(** Occupation lists of booleans (fermions: each mode is empty or singly occupied). *)
Fixpoint upd (l : list bool) (k : nat) (b : bool) : list bool :=
  match l, k with
  | [], _ => []
  | x :: t, O => b :: t
  | x :: t, S k' => x :: upd t k' b
  end.

Definition get (l : list bool) (k : nat) : bool := nth k l false.
Definition b2n (b : bool) : nat := if b then 1 else 0.
Fixpoint cnt (l : list bool) : nat :=
  match l with [] => 0 | x :: t => b2n x + cnt t end.

Lemma length_upd : forall l k b, length (upd l k b) = length l.
Proof. induction l as [|x t IH]; intros [|k] b; simpl; auto. Qed.

Lemma get_upd_same : forall l k b, k < length l -> get (upd l k b) k = b.
Proof.
  unfold get; induction l as [|x t IH]; intros k b H; simpl in *; [lia|].
  destruct k as [|k]; simpl; [reflexivity|]. apply IH; lia.
Qed.

Lemma get_upd_other : forall l k j b, j <> k -> get (upd l k b) j = get l j.
Proof.
  unfold get; induction l as [|x t IH]; intros k j b H; simpl; [reflexivity|].
  destruct k as [|k], j as [|j]; simpl; try reflexivity; try lia.
  apply IH; lia.
Qed.

Lemma get_true_lt : forall l k, get l k = true -> k < length l.
Proof.
  unfold get; induction l as [|x t IH]; intros k H; simpl in *.
  - destruct k; discriminate.
  - destruct k as [|k]; [lia|]. apply IH in H. lia.
Qed.

Lemma upd_upd : forall l k b b', upd (upd l k b) k b' = upd l k b'.
Proof. induction l as [|x t IH]; intros [|k] b b'; simpl; try rewrite IH; reflexivity. Qed.

Lemma upd_get : forall l k, upd l k (get l k) = l.
Proof. unfold get; induction l as [|x t IH]; intros [|k]; simpl; try rewrite IH; reflexivity. Qed.

Lemma upd_eq : forall l k b, get l k = b -> upd l k b = l.
Proof. intros l k b <-. apply upd_get. Qed.

Lemma upd_comm : forall l k j b b', k <> j -> upd (upd l k b) j b' = upd (upd l j b') k b.
Proof.
  induction l as [|x t IH]; intros k j b b' H; simpl; [reflexivity|].
  destruct k as [|k], j as [|j]; simpl; try reflexivity; try lia.
  rewrite IH by lia. reflexivity.
Qed.

Lemma firstn_upd : forall l k j b, firstn k (upd l j b) = upd (firstn k l) j b.
Proof.
  induction l as [|x t IH]; intros k j b.
  - destruct k; simpl; reflexivity.
  - destruct k as [|k]; simpl; [reflexivity|].
    destruct j as [|j]; simpl; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma upd_oob : forall l j b, length l <= j -> upd l j b = l.
Proof.
  induction l as [|x t IH]; intros j b H; simpl in *; [reflexivity|].
  destruct j as [|j]; [lia|]. rewrite IH by lia. reflexivity.
Qed.

Lemma cnt_upd : forall l j b, j < length l -> cnt (upd l j b) + b2n (get l j) = cnt l + b2n b.
Proof.
  unfold get; induction l as [|x t IH]; intros j b H; simpl in *; [lia|].
  destruct j as [|j]; simpl.
  - lia.
  - specialize (IH j b ltac:(lia)). lia.
Qed.

Lemma get_firstn : forall l k j, j < k -> get (firstn k l) j = get l j.
Proof.
  unfold get; induction l as [|x t IH]; intros k j H.
  - destruct k, j; reflexivity.
  - destruct k as [|k]; [lia|]. destruct j as [|j]; simpl; [reflexivity|]. apply IH; lia.
Qed.

Lemma cnt_firstn_upd_ge : forall l k j b, k <= j -> cnt (firstn k (upd l j b)) = cnt (firstn k l).
Proof.
  intros l k j b H. rewrite firstn_upd, upd_oob; [reflexivity|]. rewrite firstn_length. lia.
Qed.

Lemma cnt_firstn_upd_lt : forall l k j b, j < k -> j < length l ->
  cnt (firstn k (upd l j b)) + b2n (get l j) = cnt (firstn k l) + b2n b.
Proof.
  intros l k j b Hjk Hj. rewrite firstn_upd. rewrite <- (get_firstn l k j Hjk).
  apply cnt_upd. rewrite firstn_length. lia.
Qed.

Lemma get_repeat_false : forall K k, get (repeat false K) k = false.
Proof. unfold get; induction K as [|K IH]; intros [|k]; simpl; auto. Qed.

Close Scope nat_scope.
Open Scope Z_scope.

Definition Config : Type := (list bool * list bool)%type.
Definition Vec : Type := Config -> Z.
Definition b2z (b : bool) : Z := if b then 1 else 0.

(** Basis ordering: modes in increasing order, within mode k first c_k^dag then d_k^dag
    (mode-interleaved Jordan-Wigner).  [below s k] counts the atoms in modes below k. *)
Definition below (s : Config) (k : nat) : nat :=
  (cnt (firstn k (fst s)) + cnt (firstn k (snd s)))%nat.

Definition sgn (x : nat) : Z := if Nat.even x then 1 else -1.

Lemma sgn_S : forall x, sgn (S x) = - sgn x.
Proof. intros x. unfold sgn. rewrite Nat.even_succ, <- Nat.negb_even. destruct (Nat.even x); reflexivity. Qed.

Lemma sgn_sq : forall x, sgn x * sgn x = 1.
Proof. intros x. unfold sgn. destruct (Nat.even x); reflexivity. Qed.

Lemma sgn_SS : forall x, sgn (S (S x)) = sgn x.
Proof. intros x. rewrite !sgn_S. ring. Qed.

Lemma below_m_ge : forall m n k j b, (k <= j)%nat -> below (upd m j b, n) k = below (m, n) k.
Proof. intros. unfold below; cbn [fst snd]. rewrite cnt_firstn_upd_ge by assumption. reflexivity. Qed.

Lemma below_n_ge : forall m n k j b, (k <= j)%nat -> below (m, upd n j b) k = below (m, n) k.
Proof. intros. unfold below; cbn [fst snd]. rewrite cnt_firstn_upd_ge by assumption. reflexivity. Qed.

Lemma below_m_lt : forall m n k j b, (j < k)%nat -> (j < length m)%nat ->
  (below (upd m j b, n) k + b2n (get m j) = below (m, n) k + b2n b)%nat.
Proof. intros m n k j b H1 H2. unfold below; cbn [fst snd]. pose proof (cnt_firstn_upd_lt m k j b H1 H2). lia. Qed.

Lemma below_n_lt : forall m n k j b, (j < k)%nat -> (j < length n)%nat ->
  (below (m, upd n j b) k + b2n (get n j) = below (m, n) k + b2n b)%nat.
Proof. intros m n k j b H1 H2. unfold below; cbn [fst snd]. pose proof (cnt_firstn_upd_lt n k j b H1 H2). lia. Qed.

Definition cdag (k : nat) (psi : Vec) : Vec := fun s =>
  if get (fst s) k then sgn (below s k) * psi (upd (fst s) k false, snd s) else 0.
Definition c (k : nat) (psi : Vec) : Vec := fun s =>
  if get (fst s) k then 0 else sgn (below s k) * psi (upd (fst s) k true, snd s).
Definition dsg (s : Config) (k : nat) : Z := sgn (below s k + b2n (get (fst s) k)).
Definition ddag (k : nat) (psi : Vec) : Vec := fun s =>
  if get (snd s) k then dsg s k * psi (fst s, upd (snd s) k false) else 0.
Definition d (k : nat) (psi : Vec) : Vec := fun s =>
  if get (snd s) k then 0 else dsg s k * psi (fst s, upd (snd s) k true).

(** A1: canonical anticommutation relations and the Pauli principle *)
Lemma number_c : forall k psi s, cdag k (c k psi) s = b2z (get (fst s) k) * psi s.
Proof.
  intros k psi [m n]; unfold cdag, c; cbn [fst snd].
  destruct (get m k) eqn:E; [|unfold b2z; ring].
  pose proof (get_true_lt m k E) as Hk.
  rewrite get_upd_same by exact Hk. rewrite below_m_ge by lia.
  rewrite upd_upd, upd_eq by exact E.
  unfold b2z. rewrite Z.mul_assoc, sgn_sq. ring.
Qed.

Lemma number_d : forall k psi s, ddag k (d k psi) s = b2z (get (snd s) k) * psi s.
Proof.
  intros k psi [m n]; unfold ddag, d, dsg; cbn [fst snd].
  destruct (get n k) eqn:E; [|unfold b2z; ring].
  pose proof (get_true_lt n k E) as Hk.
  rewrite get_upd_same by exact Hk. rewrite below_n_ge by lia.
  rewrite upd_upd, upd_eq by exact E.
  unfold b2z. rewrite Z.mul_assoc, sgn_sq. ring.
Qed.

Lemma anti_number_c : forall k psi s, (k < length (fst s))%nat ->
  c k (cdag k psi) s = (1 - b2z (get (fst s) k)) * psi s.
Proof.
  intros k psi [m n] H; simpl in H; unfold cdag, c; cbn [fst snd].
  destruct (get m k) eqn:E; [unfold b2z; ring|].
  rewrite get_upd_same by exact H. rewrite below_m_ge by lia.
  rewrite upd_upd, upd_eq by exact E.
  unfold b2z. rewrite Z.mul_assoc, sgn_sq. ring.
Qed.

Lemma anti_number_d : forall k psi s, (k < length (snd s))%nat ->
  d k (ddag k psi) s = (1 - b2z (get (snd s) k)) * psi s.
Proof.
  intros k psi [m n] H; simpl in H; unfold ddag, d, dsg; cbn [fst snd].
  destruct (get n k) eqn:E; [unfold b2z; ring|].
  rewrite get_upd_same by exact H. rewrite below_n_ge by lia.
  rewrite upd_upd, upd_eq by exact E.
  unfold b2z. rewrite Z.mul_assoc, sgn_sq. ring.
Qed.

Theorem car_c : forall k psi s, (k < length (fst s))%nat ->
  c k (cdag k psi) s + cdag k (c k psi) s = psi s.
Proof. intros. rewrite anti_number_c, number_c by assumption. ring. Qed.

Theorem car_d : forall k psi s, (k < length (snd s))%nat ->
  d k (ddag k psi) s + ddag k (d k psi) s = psi s.
Proof. intros. rewrite anti_number_d, number_d by assumption. ring. Qed.

Theorem pauli_c : forall k psi s, cdag k (cdag k psi) s = 0.
Proof.
  intros k psi [m n]; unfold cdag; cbn [fst snd].
  destruct (get m k) eqn:E; [|reflexivity].
  rewrite get_upd_same by (apply get_true_lt; exact E). ring.
Qed.

Theorem pauli_d : forall k psi s, ddag k (ddag k psi) s = 0.
Proof.
  intros k psi [m n]; unfold ddag; cbn [fst snd].
  destruct (get n k) eqn:E; [|reflexivity].
  rewrite get_upd_same by (apply get_true_lt; exact E). ring.
Qed.

Theorem cdag_anticomm : forall k j psi s, k <> j ->
  cdag k (cdag j psi) s = - cdag j (cdag k psi) s.
Proof.
  intros k j psi [m n] Hkj; unfold cdag; cbn [fst snd].
  rewrite (get_upd_other m k j false) by lia. rewrite (get_upd_other m j k false) by lia.
  destruct (get m k) eqn:Ek, (get m j) eqn:Ej; try ring.
  pose proof (get_true_lt m k Ek) as Hk. pose proof (get_true_lt m j Ej) as Hj.
  rewrite (upd_comm m k j false false) by lia.
  destruct (Nat.lt_ge_cases k j) as [Hlt|Hge].
  - pose proof (below_m_lt m n j k false Hlt Hk) as B. rewrite Ek in B. simpl b2n in B.
    rewrite (below_m_ge m n k j false) by lia.
    replace (below (m, n) j) with (S (below (upd m k false, n) j)) by lia.
    rewrite sgn_S. ring.
  - assert (Hlt : (j < k)%nat) by lia.
    pose proof (below_m_lt m n k j false Hlt Hj) as B. rewrite Ej in B. simpl b2n in B.
    rewrite (below_m_ge m n j k false) by lia.
    replace (below (m, n) k) with (S (below (upd m j false, n) k)) by lia.
    rewrite sgn_S. ring.
Qed.

Theorem c_cdag_anticomm : forall k j psi s, k <> j ->
  c k (cdag j psi) s = - cdag j (c k psi) s.
Proof.
  intros k j psi [m n] Hkj; unfold cdag, c; cbn [fst snd].
  rewrite (get_upd_other m k j true) by lia. rewrite (get_upd_other m j k false) by lia.
  destruct (get m k) eqn:Ek, (get m j) eqn:Ej; try ring.
  pose proof (get_true_lt m j Ej) as Hj.
  rewrite (upd_comm m k j true false) by lia.
  destruct (Nat.lt_ge_cases k j) as [Hlt|Hge].
  - pose proof (below_m_lt m n j k true Hlt ltac:(lia)) as B. rewrite Ek in B. simpl b2n in B.
    rewrite (below_m_ge m n k j false) by lia.
    replace (below (upd m k true, n) j) with (S (below (m, n) j)) by lia.
    rewrite sgn_S. ring.
  - assert (Hlt : (j < k)%nat) by lia.
    pose proof (below_m_lt m n k j false Hlt Hj) as B. rewrite Ej in B. simpl b2n in B.
    rewrite (below_m_ge m n j k true) by lia.
    replace (below (m, n) k) with (S (below (upd m j false, n) k)) by lia.
    rewrite sgn_S. ring.
Qed.

Theorem ddag_anticomm : forall k j psi s, k <> j ->
  ddag k (ddag j psi) s = - ddag j (ddag k psi) s.
Proof.
  intros k j psi [m n] Hkj; unfold ddag, dsg; cbn [fst snd].
  rewrite (get_upd_other n k j false) by lia. rewrite (get_upd_other n j k false) by lia.
  destruct (get n k) eqn:Ek, (get n j) eqn:Ej; try ring.
  pose proof (get_true_lt n k Ek) as Hk. pose proof (get_true_lt n j Ej) as Hj.
  rewrite (upd_comm n k j false false) by lia.
  destruct (Nat.lt_ge_cases k j) as [Hlt|Hge].
  - pose proof (below_n_lt m n j k false Hlt Hk) as B. rewrite Ek in B. simpl b2n in B.
    rewrite (below_n_ge m n k j false) by lia.
    replace (below (m, n) j) with (S (below (m, upd n k false) j)) by lia.
    rewrite Nat.add_succ_l, sgn_S. ring.
  - assert (Hlt : (j < k)%nat) by lia.
    pose proof (below_n_lt m n k j false Hlt Hj) as B. rewrite Ej in B. simpl b2n in B.
    rewrite (below_n_ge m n j k false) by lia.
    replace (below (m, n) k) with (S (below (m, upd n j false) k)) by lia.
    rewrite Nat.add_succ_l, sgn_S. ring.
Qed.

Theorem cdag_ddag_anticomm : forall k j psi s,
  cdag k (ddag j psi) s = - ddag j (cdag k psi) s.
Proof.
  intros k j psi [m n]; unfold cdag, ddag, dsg; cbn [fst snd].
  destruct (get m k) eqn:Ek, (get n j) eqn:Ej; try ring.
  pose proof (get_true_lt m k Ek) as Hk. pose proof (get_true_lt n j Ej) as Hj.
  destruct (Nat.lt_total k j) as [Hlt|[Heq|Hgt]].
  - pose proof (below_m_lt m n j k false Hlt Hk) as B. rewrite Ek in B. simpl b2n in B.
    rewrite (get_upd_other m k j false) by lia.
    rewrite (below_n_ge m n k j false) by lia.
    replace (below (m, n) j) with (S (below (upd m k false, n) j)) by lia.
    rewrite Nat.add_succ_l, sgn_S. ring.
  - subst j. rewrite get_upd_same by exact Hk. rewrite Ek.
    rewrite (below_m_ge m n k k false), (below_n_ge m n k k false) by lia.
    simpl b2n. rewrite Nat.add_0_r, Nat.add_1_r, sgn_S. ring.
  - pose proof (below_n_lt m n k j false Hgt Hj) as B. rewrite Ej in B. simpl b2n in B.
    rewrite (get_upd_other m k j false) by lia.
    rewrite (below_m_ge m n j k false) by lia.
    replace (below (m, n) k) with (S (below (m, upd n j false) k)) by lia.
    rewrite sgn_S. ring.
Qed.

(** A2: molecules are bosons *)
Definition Xdag (k : nat) (psi : Vec) : Vec := cdag k (ddag k psi).
Definition X (k : nat) (psi : Vec) : Vec := d k (c k psi).

Lemma Xdag_apply : forall k psi s, Xdag k psi s =
  if get (fst s) k then (if get (snd s) k then psi (upd (fst s) k false, upd (snd s) k false) else 0)
  else 0.
Proof.
  intros k psi [m n]. unfold Xdag, cdag, ddag, dsg; cbn [fst snd].
  destruct (get m k) eqn:Em; [|reflexivity].
  destruct (get n k) eqn:En; [|ring].
  rewrite get_upd_same by (apply get_true_lt; exact Em).
  rewrite below_m_ge by lia. simpl b2n. rewrite Nat.add_0_r, Z.mul_assoc, sgn_sq. ring.
Qed.

Lemma X_apply : forall k psi s, X k psi s =
  if get (snd s) k then 0
  else (if get (fst s) k then 0 else psi (upd (fst s) k true, upd (snd s) k true)).
Proof.
  intros k psi [m n]. unfold X, c, d, dsg; cbn [fst snd].
  destruct (get n k) eqn:En; [reflexivity|].
  destruct (get m k) eqn:Em; [ring|].
  rewrite below_n_ge by lia. simpl b2n. rewrite Nat.add_0_r, Z.mul_assoc, sgn_sq. ring.
Qed.

(** MOLECULES ARE BOSONS: molecule creation operators commute. *)
Theorem molecules_commute : forall k j psi s, Xdag k (Xdag j psi) s = Xdag j (Xdag k psi) s.
Proof.
  intros k j psi [m n].
  destruct (Nat.eq_dec k j) as [->|Hkj]; [reflexivity|].
  rewrite !Xdag_apply; cbn [fst snd].
  rewrite (get_upd_other m k j), (get_upd_other n k j), (get_upd_other m j k), (get_upd_other n j k) by lia.
  destruct (get m k), (get n k), (get m j), (get n j); try reflexivity.
  rewrite (upd_comm m k j), (upd_comm n k j) by lia. reflexivity.
Qed.

Theorem molecule_pauli : forall k psi s, Xdag k (Xdag k psi) s = 0.
Proof.
  intros k psi [m n]. rewrite !Xdag_apply; cbn [fst snd].
  destruct (get m k) eqn:Em; [|reflexivity]. destruct (get n k); [|reflexivity].
  rewrite get_upd_same by (apply get_true_lt; exact Em). reflexivity.
Qed.

Theorem molecule_hardcore : forall k psi s,
  (k < length (fst s))%nat -> (k < length (snd s))%nat ->
  X k (Xdag k psi) s - Xdag k (X k psi) s = (1 - b2z (get (fst s) k) - b2z (get (snd s) k)) * psi s.
Proof.
  intros k psi [m n] Hm Hn; simpl in Hm, Hn.
  rewrite (X_apply k (Xdag k psi)), (Xdag_apply k (X k psi)); cbn [fst snd].
  destruct (get m k) eqn:Em, (get n k) eqn:En; unfold b2z.
  - rewrite X_apply; cbn [fst snd]. rewrite !get_upd_same by assumption.
    rewrite !upd_upd, !upd_eq by assumption. ring.
  - ring.
  - ring.
  - rewrite Xdag_apply; cbn [fst snd]. rewrite !get_upd_same by assumption.
    rewrite !upd_upd, !upd_eq by assumption. ring.
Qed.

Theorem molecule_cross : forall k j psi s, k <> j -> X k (Xdag j psi) s = Xdag j (X k psi) s.
Proof.
  intros k j psi [m n] Hkj. rewrite (X_apply k (Xdag j psi)), (Xdag_apply j (X k psi)); cbn [fst snd].
  destruct (get n k) eqn:Enk, (get m k) eqn:Emk, (get m j) eqn:Emj, (get n j) eqn:Enj;
    rewrite ?Xdag_apply, ?X_apply; cbn [fst snd];
    rewrite ?(get_upd_other m k j), ?(get_upd_other n k j), ?(get_upd_other m j k), ?(get_upd_other n j k) by lia;
    rewrite ?Enk, ?Emk, ?Emj, ?Enj; try reflexivity.
  rewrite (upd_comm m k j), (upd_comm n k j) by lia. reflexivity.
Qed.

Lemma below_mol : forall m n k j, get m k = true -> get n k = true ->
  sgn (below (upd m k false, upd n k false) j) = sgn (below (m, n) j).
Proof.
  intros m n k j Em En.
  pose proof (get_true_lt m k Em) as Hm. pose proof (get_true_lt n k En) as Hn.
  destruct (Nat.lt_ge_cases k j) as [Hlt|Hge].
  - pose proof (below_n_lt (upd m k false) n j k false Hlt Hn) as B1.
    pose proof (below_m_lt m n j k false Hlt Hm) as B2.
    rewrite En in B1. rewrite Em in B2. simpl b2n in B1, B2.
    replace (below (m, n) j) with (S (S (below (upd m k false, upd n k false) j))) by lia.
    apply eq_sym, sgn_SS.
  - rewrite (below_n_ge (upd m k false) n j k false Hge), (below_m_ge m n j k false Hge). reflexivity.
Qed.

Theorem molecule_atom_comm_c : forall k j psi s, j <> k ->
  cdag j (Xdag k psi) s = Xdag k (cdag j psi) s.
Proof.
  intros k j psi [m n] Hjk. unfold cdag at 1; rewrite Xdag_apply; cbn [fst snd].
  destruct (get m j) eqn:Emj, (get m k) eqn:Emk, (get n k) eqn:Enk;
    rewrite ?Xdag_apply; unfold cdag; cbn [fst snd];
    rewrite ?(get_upd_other m j k), ?(get_upd_other m k j), ?(get_upd_other n k j) by lia;
    rewrite ?Emj, ?Emk, ?Enk; try ring.
  rewrite below_mol by assumption. rewrite (upd_comm m j k) by lia. reflexivity.
Qed.

Theorem molecule_atom_comm_d : forall k j psi s, j <> k ->
  ddag j (Xdag k psi) s = Xdag k (ddag j psi) s.
Proof.
  intros k j psi [m n] Hjk. unfold ddag at 1; rewrite Xdag_apply; unfold dsg; cbn [fst snd].
  destruct (get n j) eqn:Enj, (get m k) eqn:Emk, (get n k) eqn:Enk;
    rewrite ?Xdag_apply; unfold ddag, dsg; cbn [fst snd];
    rewrite ?(get_upd_other n j k), ?(get_upd_other m k j), ?(get_upd_other n k j) by lia;
    rewrite ?Enj, ?Emk, ?Enk; try ring.
  assert (E : sgn (below (upd m k false, upd n k false) j + b2n (get m j))
            = sgn (below (m, n) j + b2n (get m j))).
  { pose proof (below_mol m n k j Emk Enk) as B. unfold sgn in *.
    rewrite !Nat.even_add. destruct (Nat.even (below (upd m k false, upd n k false) j)),
      (Nat.even (below (m, n) j)); try discriminate; reflexivity. }
  rewrite E, (upd_comm n j k) by lia. reflexivity.
Qed.

(** Finite sums over the mode list [seq 0 K]. *)
Definition sumZ (f : nat -> Z) (l : list nat) : Z := fold_right (fun k acc => f k + acc) 0 l.
Lemma sumZ_cons : forall f a l, sumZ f (a :: l) = f a + sumZ f l.
Proof. reflexivity. Qed.

Lemma sumZ_ext : forall f g l, (forall k, In k l -> f k = g k) -> sumZ f l = sumZ g l.
Proof.
  intros f g l; induction l as [|a l IH]; intros H; [reflexivity|].
  rewrite !sumZ_cons, H by (left; reflexivity).
  rewrite IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Lemma sumZ_mul_r : forall f x l, sumZ (fun k => f k * x) l = sumZ f l * x.
Proof. intros f x l; induction l as [|a l IH]; [reflexivity|]. rewrite !sumZ_cons, IH. ring. Qed.

Lemma sumZ_opp : forall f l, sumZ (fun k => - f k) l = - sumZ f l.
Proof. intros f l; induction l as [|a l IH]; [reflexivity|]. rewrite !sumZ_cons, IH. ring. Qed.

Lemma sumZ_zero : forall f l, (forall k, In k l -> f k = 0) -> sumZ f l = 0.
Proof.
  intros f l; induction l as [|a l IH]; intros H; [reflexivity|].
  rewrite sumZ_cons, H by (left; reflexivity).
  rewrite IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Lemma sumZ_scale_2 : forall f l, sumZ (fun k => 2 * f k) l = 2 * sumZ f l.
Proof. intros f l; induction l as [|a l IH]; [reflexivity|]. rewrite !sumZ_cons, IH. ring. Qed.

Lemma sumZ_point : forall f g l k, NoDup l -> In k l -> (forall j, j <> k -> f j = g j) ->
  sumZ f l = sumZ g l + (f k - g k).
Proof.
  intros f g l k ND; induction ND as [|a l Ha ND IH]; intros Hin Hfg; [destruct Hin|].
  rewrite !sumZ_cons. destruct (Nat.eq_dec a k) as [->|Hak].
  - rewrite (sumZ_ext f g l) by (intros j Hj; apply Hfg; intros ->; contradiction). ring.
  - destruct Hin as [->|Hin]; [contradiction|].
    rewrite (Hfg a Hak), IH by assumption. ring.
Qed.

(** A3: the Wheeler-DeWitt operator *)
Definition H (eps : nat -> Z) (K : nat) (psi : Vec) : Vec := fun s =>
  sumZ (fun k => eps k * (cdag k (c k psi) s - ddag k (d k psi) s)) (seq 0 K).

Definition energy (eps : nat -> Z) (K : nat) (s : Config) : Z :=
  sumZ (fun k => eps k * (b2z (get (fst s) k) - b2z (get (snd s) k))) (seq 0 K).

Theorem H_diag : forall eps K psi s, H eps K psi s = energy eps K s * psi s.
Proof.
  intros. unfold H, energy. rewrite <- sumZ_mul_r. apply sumZ_ext; intros k _.
  rewrite number_c, number_d. ring.
Qed.

Definition mirror (psi : Vec) : Vec := fun s => psi (snd s, fst s).

Lemma energy_mirror : forall eps K s, energy eps K (snd s, fst s) = - energy eps K s.
Proof.
  intros. unfold energy. rewrite <- sumZ_opp. apply sumZ_ext; intros k _. cbn [fst snd]. ring.
Qed.

Theorem H_mirror : forall eps K psi s, H eps K (mirror psi) s = - mirror (H eps K psi) s.
Proof.
  intros eps K psi [m n]. rewrite H_diag. unfold mirror; cbn [fst snd].
  rewrite H_diag. pose proof (energy_mirror eps K (m, n)) as E; simpl in E. rewrite E. ring.
Qed.

Lemma energy_clear_both : forall eps K m n k, get m k = true -> get n k = true ->
  energy eps K (upd m k false, upd n k false) = energy eps K (m, n).
Proof.
  intros eps K m n k Hm Hn. unfold energy. apply sumZ_ext; intros j _. cbn [fst snd]. f_equal.
  destruct (Nat.eq_dec j k) as [->|Hjk].
  - rewrite !get_upd_same by (apply get_true_lt; assumption). rewrite Hm, Hn. reflexivity.
  - rewrite !get_upd_other by exact Hjk. reflexivity.
Qed.

Theorem H_Xdag_comm : forall eps K k psi s, H eps K (Xdag k psi) s = Xdag k (H eps K psi) s.
Proof.
  intros eps K k psi [m n]. rewrite H_diag, !Xdag_apply; cbn [fst snd].
  destruct (get m k) eqn:E1; [|ring].
  destruct (get n k) eqn:E2; [|ring].
  rewrite H_diag, energy_clear_both by assumption. reflexivity.
Qed.

(** A4: vacuum, molecular states, condensates *)
Definition vac (K : nat) : Vec := fun s =>
  if list_eq_dec bool_dec (fst s) (repeat false K) then
    if list_eq_dec bool_dec (snd s) (repeat false K) then 1 else 0
  else 0.

Theorem H_vac : forall eps K s, H eps K (vac K) s = 0.
Proof.
  intros eps K [m n]. rewrite H_diag. unfold vac; cbn [fst snd].
  destruct (list_eq_dec bool_dec m (repeat false K)) as [Em|]; [|ring].
  destruct (list_eq_dec bool_dec n (repeat false K)) as [En|]; [|ring].
  subst. replace (energy eps K (repeat false K, repeat false K)) with 0; [ring|].
  symmetry. unfold energy. apply sumZ_zero; intros k _. cbn [fst snd]. rewrite get_repeat_false. ring.
Qed.

Definition molecules (ks : list nat) (psi : Vec) : Vec := fold_right Xdag psi ks.

(** MAIN THEOREM: every multi-molecule state solves the Wheeler-DeWitt equation. *)
Theorem wdw_molecular_solution : forall eps K ks s, H eps K (molecules ks (vac K)) s = 0.
Proof.
  intros eps K ks; induction ks as [|k ks IH]; intros s; simpl.
  - apply H_vac.
  - rewrite H_Xdag_comm, Xdag_apply.
    destruct (get (fst s) k); [|reflexivity].
    destruct (get (snd s) k); [|reflexivity]. apply IH.
Qed.

Definition occ (K : nat) (ks : list nat) : list bool :=
  fold_right (fun k l => upd l k true) (repeat false K) ks.

Lemma length_occ : forall K ks, length (occ K ks) = K.
Proof.
  intros K ks; induction ks as [|k ks IH]; simpl.
  - apply repeat_length.
  - rewrite length_upd. exact IH.
Qed.

Fixpoint fresh (K : nat) (ks : list nat) : Prop :=
  match ks with
  | [] => True
  | k :: t => (k < K)%nat /\ get (occ K t) k = false /\ fresh K t
  end.

Theorem molecules_at_occ : forall K ks, fresh K ks ->
  molecules ks (vac K) (occ K ks, occ K ks) = 1.
Proof.
  intros K ks; induction ks as [|k ks IH]; intros Hf; simpl.
  - unfold vac; cbn [fst snd].
    destruct (list_eq_dec bool_dec (repeat false K) (repeat false K)); [|congruence]. reflexivity.
  - destruct Hf as [Hk [Hocc Hf]].
    assert (Hk' : (k < length (occ K ks))%nat) by (rewrite length_occ; exact Hk).
    rewrite Xdag_apply; cbn [fst snd]. rewrite get_upd_same by exact Hk'.
    rewrite upd_upd, upd_eq by exact Hocc. apply IH, Hf.
Qed.

Theorem molecules_support : forall K ks s, molecules ks (vac K) s <> 0 -> s = (occ K ks, occ K ks).
Proof.
  intros K ks; induction ks as [|k ks IH]; intros [m n] Hs; cbn [molecules fold_right occ] in *.
  - unfold vac in Hs; cbn [fst snd] in Hs.
    destruct (list_eq_dec bool_dec m (repeat false K)) as [->|]; [|congruence].
    destruct (list_eq_dec bool_dec n (repeat false K)) as [->|]; [|congruence]. reflexivity.
  - rewrite Xdag_apply in Hs; cbn [fst snd] in Hs.
    destruct (get m k) eqn:E1; [|congruence].
    destruct (get n k) eqn:E2; [|congruence].
    apply IH in Hs. injection Hs as Hm Hn.
    rewrite <- (upd_eq m k true E1), <- (upd_eq n k true E2).
    rewrite <- (upd_upd m k false true), <- (upd_upd n k false true), Hm, Hn. reflexivity.
Qed.

Theorem distinct_solutions : forall K ks ks', occ K ks <> occ K ks' ->
  molecules ks (vac K) (occ K ks', occ K ks') = 0.
Proof.
  intros K ks ks' Hne.
  destruct (Z.eq_dec (molecules ks (vac K) (occ K ks', occ K ks')) 0) as [E|E]; [exact E|].
  exfalso. apply molecules_support in E. injection E as E1 _. congruence.
Qed.

Theorem molecules_repeat : forall k ks psi s, molecules (k :: k :: ks) psi s = 0.
Proof. intros. apply molecule_pauli. Qed.

Fixpoint bcs (u v : nat -> Z) (ks : list nat) (psi : Vec) : Vec :=
  match ks with
  | [] => psi
  | k :: t => fun s => u k * bcs u v t psi s + v k * Xdag k (bcs u v t psi) s
  end.

(** MOLECULAR CONDENSATES SOLVE THE CONSTRAINT. *)
Theorem bcs_solution : forall eps K u v ks s, H eps K (bcs u v ks (vac K)) s = 0.
Proof.
  intros eps K u v ks; induction ks as [|k ks IH]; intros s; simpl.
  - apply H_vac.
  - rewrite H_diag.
    assert (h1 : energy eps K s * bcs u v ks (vac K) s = 0) by (rewrite <- H_diag; apply IH).
    assert (h2 : energy eps K s * Xdag k (bcs u v ks (vac K)) s = 0).
    { rewrite <- H_diag, H_Xdag_comm, Xdag_apply.
      destruct (get (fst s) k); [|reflexivity]. destruct (get (snd s) k); [|reflexivity]. apply IH. }
    transitivity (u k * (energy eps K s * bcs u v ks (vac K) s)
                  + v k * (energy eps K s * Xdag k (bcs u v ks (vac K)) s)); [ring|].
    rewrite h1, h2. ring.
Qed.

Lemma energy_pair : forall eps K m n k j, length m = K -> length n = K -> (k < K)%nat -> (j < K)%nat ->
  get m k = false -> get n j = false ->
  energy eps K (upd m k true, upd n j true) = energy eps K (m, n) + eps k - eps j.
Proof.
  intros eps K m n k j Lm Ln Hk Hj Em En.
  assert (S1 : energy eps K (upd m k true, n) = energy eps K (m, n) + eps k).
  { unfold energy; cbn [fst snd].
    rewrite (sumZ_point _ (fun i => eps i * (b2z (get m i) - b2z (get n i))) (seq 0 K) k).
    - rewrite get_upd_same by lia. rewrite Em. unfold b2z. ring.
    - apply seq_NoDup.
    - apply in_seq; lia.
    - intros i Hi. rewrite get_upd_other by exact Hi. reflexivity. }
  assert (S2 : energy eps K (upd m k true, upd n j true) = energy eps K (upd m k true, n) - eps j).
  { unfold energy; cbn [fst snd].
    rewrite (sumZ_point _ (fun i => eps i * (b2z (get (upd m k true) i) - b2z (get n i))) (seq 0 K) j).
    - rewrite (get_upd_same n j) by lia. rewrite En. unfold b2z. ring.
    - apply seq_NoDup.
    - apply in_seq; lia.
    - intros i Hi. rewrite (get_upd_other n j i) by exact Hi. reflexivity. }
  rewrite S2, S1. ring.
Qed.

(** PAIR (MOLECULAR-FIELD) SHIFT: [H, d_j c_k] = (eps_j - eps_k) d_j c_k. *)
Theorem pair_shift : forall eps K k j psi s,
  length (fst s) = K -> length (snd s) = K -> (k < K)%nat -> (j < K)%nat ->
  H eps K (d j (c k psi)) s - d j (c k (H eps K psi)) s = (eps j - eps k) * d j (c k psi) s.
Proof.
  intros eps K k j psi [m n] Lm Ln Hk Hj; cbn [fst snd] in Lm, Ln.
  rewrite H_diag. unfold d, c; cbn [fst snd].
  destruct (get n j) eqn:En; [ring|].
  destruct (get m k) eqn:Em; [ring|].
  rewrite H_diag, energy_pair by assumption. ring.
Qed.

(** A5: balanced form, zero point, no-go, scale, Stelle sign, rational independence *)
Theorem balance_iff : forall (Hop T V : Vec -> Vec) psi,
  (forall phi s, Hop phi s = T phi s + V phi s) ->
  ((forall s, Hop psi s = 0) <-> (forall s, T psi s = - V psi s)).
Proof. intros Hop T V psi Hs; split; intros Hz s; specialize (Hz s); rewrite Hs in *; lia. Qed.

Definition H_weyl2 (eps : nat -> Z) (K : nat) (psi : Vec) : Vec := fun s =>
  sumZ (fun k => eps k * ((cdag k (c k psi) s - c k (cdag k psi) s)
                        - (ddag k (d k psi) s - d k (ddag k psi) s))) (seq 0 K).

Theorem zero_point_cancellation : forall eps K psi s,
  length (fst s) = K -> length (snd s) = K -> H_weyl2 eps K psi s = 2 * H eps K psi s.
Proof.
  intros eps K psi s L1 L2. unfold H_weyl2, H. rewrite <- sumZ_scale_2. apply sumZ_ext; intros k Hk.
  apply in_seq in Hk.
  rewrite anti_number_c, anti_number_d, number_c, number_d by lia. ring.
Qed.

Theorem no_go : forall t v : Z, 0 <= t -> 0 <= v -> t + v = 0 -> t = 0 /\ v = 0.
Proof. lia. Qed.

Theorem kernel_scale : forall (Hop : Vec -> Vec) (lam : Z) psi, lam <> 0 ->
  ((forall s, lam * Hop psi s = 0) <-> (forall s, Hop psi s = 0)).
Proof.
  intros Hop lam psi Hl; split; intros Hz s; specialize (Hz s).
  - apply Z.mul_eq_0 in Hz. destruct Hz; [contradiction|assumption].
  - rewrite Hz. ring.
Qed.

Theorem stelle_channel_tachyon : forall cS : Z, ~ (3 * (- cS) + 4 * cS > 0 /\ 4 * cS < 0).
Proof. lia. Qed.

(** Independence of the levels in the form the proof uses: no combination with coefficients
    in {-1, 0, 1} (differences of fermionic occupations) vanishes.  Rational independence
    implies it; unlike integer linear independence of two or more integers, it is satisfiable
    (see sign_indep_witness). *)
Definition sign_indep (eps : nat -> Z) (K : nat) : Prop :=
  forall cf : nat -> Z, (forall k, (k < K)%nat -> -1 <= cf k <= 1) ->
    sumZ (fun k => cf k * eps k) (seq 0 K) = 0 -> forall k, (k < K)%nat -> cf k = 0.

Theorem kernel_molecular : forall eps K s, sign_indep eps K -> energy eps K s = 0 ->
  forall k, (k < K)%nat -> get (fst s) k = get (snd s) k.
Proof.
  intros eps K s RI E k Hk.
  pose proof (RI (fun j => b2z (get (fst s) j) - b2z (get (snd s) j))) as R.
  assert (Hb : forall j, (j < K)%nat -> -1 <= b2z (get (fst s) j) - b2z (get (snd s) j) <= 1).
  { intros j _. unfold b2z. destruct (get (fst s) j), (get (snd s) j); lia. }
  assert (Hsum : sumZ (fun j => (b2z (get (fst s) j) - b2z (get (snd s) j)) * eps j) (seq 0 K) = 0).
  { rewrite <- E. unfold energy. apply sumZ_ext; intros; ring. }
  specialize (R Hb Hsum k Hk). cbn beta in R. unfold b2z in R.
  destruct (get (fst s) k), (get (snd s) k); try reflexivity; lia.
Qed.

(** The hypothesis is satisfiable: levels 1, 3, 9 (balanced ternary). *)
Theorem sign_indep_witness : sign_indep (fun k => match k with O => 1 | S O => 3 | _ => 9 end) 3.
Proof.
  intros cf Hb Hs k Hk.
  pose proof (Hb 0%nat ltac:(lia)); pose proof (Hb 1%nat ltac:(lia)); pose proof (Hb 2%nat ltac:(lia)).
  cbn in Hs. destruct k as [|[|[|k]]]; lia.
Qed.

End FockSpace.

(* ===================================================================== *)
(** * Part B. Spinor kinematics over an arbitrary commutative ring        *)
(* ===================================================================== *)

Module SpinorIdentities.
Section Generic.
Variable R : Type.
Variables (rO rI : R) (radd rmul rsub : R -> R -> R) (ropp : R -> R).
Hypothesis Rth : ring_theory rO rI radd rmul rsub ropp (@eq R).
Add Ring GenericRing : Rth.

Declare Scope cr_scope.
Delimit Scope cr_scope with cr.
Local Infix "+" := radd : cr_scope.
Local Infix "*" := rmul : cr_scope.
Local Infix "-" := rsub : cr_scope.
Local Notation "- x" := (ropp x) : cr_scope.
Local Notation "0" := rO : cr_scope.
Local Notation "1" := rI : cr_scope.
Local Open Scope cr_scope.

Record cx := mkC { re : R; im : R }.
Definition cadd (a b : cx) := mkC (re a + re b) (im a + im b).
Definition csub (a b : cx) := mkC (re a - re b) (im a - im b).
Definition cneg (a : cx) := mkC (- re a) (- im a).
Definition cmul (a b : cx) := mkC (re a * re b - im a * im b) (re a * im b + im a * re b).
Definition cconj (a : cx) := mkC (re a) (- im a).
Definition c0 := mkC 0 0.
Definition c1 := mkC 1 0.
Definition ci := mkC 0 1.
Definition creal (x : R) := mkC x 0.

Lemma cx_eq : forall a b, re a = re b -> im a = im b -> a = b.
Proof. intros [a1 a2] [b1 b2]; simpl; intros -> ->; reflexivity. Qed.

Inductive I2 := i0 | i1.
Definition epsC (A B : I2) : cx :=
  match A, B with i0, i1 => c1 | i1, i0 => cneg c1 | _, _ => c0 end.
Definition sum2 (f : I2 -> cx) : cx := cadd (f i0) (f i1).

(** [eq:etaeps], with the unnormalized soldering X~^{AA'} = X^0 1 + X^i sigma_i. *)
Definition Xt (x0 x1 x2 x3 : R) (A A' : I2) : cx :=
  match A, A' with
  | i0, i0 => creal (x0 + x3) | i0, i1 => mkC x1 (- x2)
  | i1, i0 => mkC x1 x2       | i1, i1 => creal (x0 - x3)
  end.
Definition etaR (x0 x1 x2 x3 y0 y1 y2 y3 : R) : R := - (x0 * y0) + x1 * y1 + x2 * y2 + x3 * y3.

Theorem eta_from_pairing : forall x0 x1 x2 x3 y0 y1 y2 y3,
  cneg (sum2 (fun A => sum2 (fun B => sum2 (fun A' => sum2 (fun B' =>
     cmul (cmul (epsC A B) (epsC A' B')) (cmul (Xt x0 x1 x2 x3 A A') (Xt y0 y1 y2 y3 B B')))))))
  = creal ((1 + 1) * etaR x0 x1 x2 x3 y0 y1 y2 y3).
Proof. intros; apply cx_eq; cbv; ring. Qed.

Theorem det_is_minus_eta : forall x0 x1 x2 x3,
  csub (cmul (Xt x0 x1 x2 x3 i0 i0) (Xt x0 x1 x2 x3 i1 i1)) (cmul (Xt x0 x1 x2 x3 i0 i1) (Xt x0 x1 x2 x3 i1 i0))
  = creal (- etaR x0 x1 x2 x3 x0 x1 x2 x3).
Proof. intros; apply cx_eq; cbv; ring. Qed.

(** [prop:null] a single molecule xi xi^dagger has zero determinant (it is null). *)
Theorem single_molecule_null : forall xi : I2 -> cx,
  csub (cmul (cmul (xi i0) (cconj (xi i0))) (cmul (xi i1) (cconj (xi i1))))
       (cmul (cmul (xi i0) (cconj (xi i1))) (cmul (xi i1) (cconj (xi i0)))) = c0.
Proof. intros; apply cx_eq; cbv; ring. Qed.

Definition omega (psi phi : I2 -> cx) : cx :=
  sum2 (fun A => sum2 (fun B => cmul (epsC A B) (cmul (psi A) (phi B)))).

(** App. A, dyad identity: psi^A phi^B - phi^A psi^B = omega(psi,phi) eps^{AB}. *)
Theorem dyad_identity : forall (psi phi : I2 -> cx) (A B : I2),
  csub (cmul (psi A) (phi B)) (cmul (phi A) (psi B)) = cmul (omega psi phi) (epsC A B).
Proof. intros psi phi A B; destruct A, B; apply cx_eq; cbv; ring. Qed.

(** [prop:tetrad] in spinor form, two tints (o, iota):
    - eps^{al be} eps^{ga de} X_{al ga} X_{be de} = - |omega_12|^2 eps^{AB} eps^{A'B'}. *)
Definition atom (o io : I2 -> cx) (alpha : I2) : I2 -> cx := match alpha with i0 => o | i1 => io end.

Theorem tetrad_metric_spinor : forall (o io : I2 -> cx) (A A' B B' : I2),
  cneg (sum2 (fun al => sum2 (fun be => sum2 (fun ga => sum2 (fun de =>
     cmul (cmul (epsC al be) (epsC ga de))
          (cmul (cmul (atom o io al A) (cconj (atom o io ga A')))
                (cmul (atom o io be B) (cconj (atom o io de B')))))))))
  = cneg (cmul (cmul (omega o io) (cconj (omega o io))) (cmul (epsC A B) (epsC A' B'))).
Proof. intros o io A A' B B'; destruct A, A', B, B'; apply cx_eq; cbv; ring. Qed.

Inductive I4 := e0 | e1 | e2 | e3.
Definition sigma (k : I4) (A B : I2) : cx :=
  match k, A, B with
  | e1, i0, i1 => c1 | e1, i1, i0 => c1
  | e2, i0, i1 => cneg ci | e2, i1, i0 => ci
  | e3, i0, i0 => c1 | e3, i1, i1 => cneg c1
  | e0, i0, i0 => c1 | e0, i1, i1 => c1
  | _, _, _ => c0
  end.

(** [prop:kramers]: for U = [[a, b], [-conj b, conj a]] (SU(2) form), sigma_y conj(U) sigma_y = U. *)
Definition su2m (a b : cx) (A B : I2) : cx :=
  match A, B with i0, i0 => a | i0, i1 => b | i1, i0 => cneg (cconj b) | i1, i1 => cconj a end.

Theorem su2_pseudoreal : forall (a b : cx) (A B : I2),
  sum2 (fun C => sum2 (fun D => cmul (cmul (sigma e2 A C) (cconj (su2m a b C D))) (sigma e2 D B))) = su2m a b A B.
Proof. intros a b A B; destruct A, B; apply cx_eq; cbv; ring. Qed.

End Generic.
End SpinorIdentities.

(* ===================================================================== *)
(** * Part E. Tint and curvature molecules (representation counting)      *)
(* ===================================================================== *)

Module TintCurvature.
Open Scope Z_scope.

(** Two atoms of one handedness, N tints: spin-0 multiplicity N(N+1)/2 and spin-1
    multiplicity N(N-1)/2 (Fermi statistics); dimensions cleared by 2. *)
Theorem two_atom_dims : forall n : Z, n*(n+1) + 3*(n*(n-1)) = 2*n*(2*n-1).
Proof. intros; ring. Qed.

(** Two molecules (two left and two right atoms): sum over (j_L, j_R) of
    multiplicity times dimension equals C(2N,2)^2 (cleared by 4). *)
Theorem two_molecule_dims : forall n : Z,
  (n*(n+1))*(n*(n+1)) + 2*3*((n*(n+1))*(n*(n-1))) + 9*((n*(n-1))*(n*(n-1)))
  = (2*n*(2*n-1))*(2*n*(2*n-1)).
Proof. intros; ring. Qed.

(** Four atoms of one handedness: spin partitions [4],[3,1],[2,2] (dims 5,3,1) pair with
    tint partitions [1111],[211],[22] (dual Cauchy identity); cleared by 24. *)
Theorem four_atom_dims : forall n : Z,
  (2*n)*(2*n-1)*(2*n-2)*(2*n-3)
  = 5*(n*(n-1)*(n-2)*(n-3)) + 9*(n*(n+1)*(n-1)*(n-2)) + 2*(n*n*(n+1)*(n-1)).
Proof. intros; ring. Qed.

(** Binomial coefficients (Pascal recursion) *)
Fixpoint choose (n k : nat) : nat :=
  match n, k with
  | _, O => 1%nat
  | O, S _ => 0%nat
  | S n', S k' => (choose n' k' + choose n' k)%nat
  end.

Lemma choose_lt : forall n k, (n < k)%nat -> choose n k = 0%nat.
Proof.
  induction n as [|n IH]; intros [|k] H; simpl; try lia; try reflexivity.
  rewrite !IH by lia. reflexivity.
Qed.

Lemma choose_mono : forall n k, (choose n k <= choose (S n) k)%nat.
Proof. intros [|n] [|k]; simpl; lia. Qed.

(** [prop:weylmol] Weyl molecule: the helicity-carrying half (four left atoms, totally
    symmetric in spin) has tint content Lambda^4 C^N, of dimension C(N,4):
    empty below four tints, a singlet at four tints, a nontrivial multiplet above. *)
Theorem weyl_needs_four_tints : forall N, (N < 4)%nat -> choose N 4 = 0%nat.
Proof. intros; apply choose_lt; assumption. Qed.

Theorem weyl_singlet_at_four : choose 4 4 = 1%nat.
Proof. reflexivity. Qed.

Theorem weyl_charged_above_four : forall m, (5 <= choose (5 + m) 4)%nat.
Proof.
  induction m as [|m IH]; [vm_compute; lia|].
  replace (5 + S m)%nat with (S (5 + m)) by lia.
  pose proof (choose_mono (5 + m) 4). lia.
Qed.

(** Ricci molecule: a spin-1 pair of same-handed atoms needs two tints. *)
Theorem ricci_needs_two_tints : choose 1 2 = 0%nat /\ choose 2 2 = 1%nat.
Proof. split; reflexivity. Qed.

(** At four tints: dim Lambda^4 = 1 and the spin-0 four-atom tint content S_(2,2) is the 20';
    left-helicity Weyl (1 x 20') plus its mirror (20' x 1) gives 40 copies. Also the SU(4)
    dimension bookkeeping used in the text. *)
Theorem weyl_copies_at_four :
  choose 4 4 = 1%nat /\ (4*4*(4*4-1)/12 = 20)%nat /\ (1*20 + 20*1 = 40)%nat.
Proof. repeat split; reflexivity. Qed.

Theorem tint_dims_at_four :
  (4*3/2 = 6 /\ 4*5/2 = 10 /\ 6*6 = 1+15+20 /\ 10*10 = 1+15+84 /\
   20*20 = 1+15+20+84+175+105 /\ 5 + 3*15 + 1*20 = 70 /\ choose 8 4 = 70)%nat.
Proof. repeat split; reflexivity. Qed.

(** Riemann has 20 components in four dimensions = 2 x 5 (Weyl) + 9 (traceless Ricci) + 1. *)
Theorem curvature_components : (4*4*(4*4-1)/12 = 20 /\ 2*5 + 9 + 1 = 20 /\ 4*(4+1)/2 = 10)%nat.
Proof. repeat split; reflexivity. Qed.

(** The partner exchange X_ab X_cd -> X_ad X_cb permutes the atom slots by [0;3;2;1],
    an odd permutation: for fermionic atoms the exchanged pairing carries a minus sign. *)
Fixpoint inversions (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | x :: xs => (length (filter (fun y => Nat.ltb y x) xs) + inversions xs)%nat
  end.
Theorem exchange_is_odd : inversions [0;3;2;1]%nat = 3%nat /\ Nat.odd (inversions [0;3;2;1]%nat) = true.
Proof. split; reflexivity. Qed.

(** [prop:patch] Physical states of an isolated patch are labeled by Young diagrams with at
    most two rows (spin) and at most N columns (tint).  Their number is C(N+2,2). *)
Fixpoint diagrams (N : nat) : nat :=
  match N with O => 1%nat | S n => (diagrams n + S (S n))%nat end.

Theorem patch_count : forall N, (2 * diagrams N = (N + 1) * (N + 2))%nat.
Proof. induction N as [|N IH]; simpl diagrams; [reflexivity|]. nia. Qed.

Lemma choose_0 : forall m, choose m 0 = 1%nat.
Proof. destruct m; reflexivity. Qed.
Lemma choose_1 : forall m, choose m 1 = m.
Proof. induction m as [|m IH]; [reflexivity|]. simpl. rewrite choose_0, IH. lia. Qed.
Lemma choose_2 : forall m, (2 * choose (S m) 2 = (S m) * m)%nat.
Proof.
  induction m as [|m IH]; [reflexivity|].
  change (choose (S (S m)) 2) with (choose (S m) 1 + choose (S m) 2)%nat.
  rewrite choose_1. nia.
Qed.
Theorem patch_count_choose : forall N, diagrams N = choose (N + 2) 2.
Proof.
  intros N. pose proof (patch_count N) as P. pose proof (choose_2 (S N)) as Q.
  replace (N + 2)%nat with (S (S N)) by lia. nia.
Qed.

(** Direct enumeration: pairs (l1, l2) with N >= l1 >= l2 >= 0, for N up to 8. *)
Definition enum_diagrams (N : nat) : nat :=
  length (filter (fun p => Nat.leb (snd p) (fst p))
    (list_prod (seq 0 (S N)) (seq 0 (S N)))).
Theorem patch_enumeration : forall N, (N <= 8)%nat -> enum_diagrams N = diagrams N.
Proof.
  intros N H. do 9 (destruct N as [|N]; [vm_compute; reflexivity|]). lia.
Qed.
Theorem patch_fifteen : diagrams 4 = 15%nat.
Proof. reflexivity. Qed.

(** [prop:zphys] The time average of a level of degeneracy g gives sum_p C(g,p)^2 = C(2g,g)
    (checked for g <= 6). *)
Fixpoint sum_sq_choose (g p : nat) : nat :=
  match p with O => (choose g 0 * choose g 0)%nat
  | S p' => (sum_sq_choose g p' + choose g p * choose g p)%nat end.
Theorem vandermonde_small : forall g, (g <= 6)%nat -> sum_sq_choose g g = choose (2 * g) g.
Proof.
  intros g H. do 7 (destruct g as [|g]; [vm_compute; reflexivity|]). lia.
Qed.

(** Cauchy-Binet normalization of the tint-invariant metric at four tints:
    det(sum_alpha lambda_alpha lambda_alpha^dagger) = sum_{alpha<beta} |omega_alpha beta|^2,
    in real and imaginary parts (u = lambda^0, v = lambda^1). *)
Theorem tint_metric_norm : forall ur0 ui0 vr0 vi0 ur1 ui1 vr1 vi1 ur2 ui2 vr2 vi2 ur3 ui3 vr3 vi3 : Z,
  (ui0^2 + ui1^2 + ui2^2 + ui3^2 + ur0^2 + ur1^2 + ur2^2 + ur3^2)*(vi0^2 + vi1^2 + vi2^2 + vi3^2 + vr0^2 + vr1^2 + vr2^2 + vr3^2)
  - (ui0*vi0 + ui1*vi1 + ui2*vi2 + ui3*vi3 + ur0*vr0 + ur1*vr1 + ur2*vr2 + ur3*vr3)^2
  - (ui0*vr0 + ui1*vr1 + ui2*vr2 + ui3*vr3 - ur0*vi0 - ur1*vi1 - ur2*vi2 - ur3*vi3)^2
  = (-ui0*vi1 + ui1*vi0 + ur0*vr1 - ur1*vr0)^2 + (-ui0*vi2 + ui2*vi0 + ur0*vr2 - ur2*vr0)^2
  + (-ui0*vi3 + ui3*vi0 + ur0*vr3 - ur3*vr0)^2 + (ui0*vr1 - ui1*vr0 + ur0*vi1 - ur1*vi0)^2
  + (ui0*vr2 - ui2*vr0 + ur0*vi2 - ur2*vi0)^2 + (ui0*vr3 - ui3*vr0 + ur0*vi3 - ur3*vi0)^2
  + (-ui1*vi2 + ui2*vi1 + ur1*vr2 - ur2*vr1)^2 + (-ui1*vi3 + ui3*vi1 + ur1*vr3 - ur3*vr1)^2
  + (ui1*vr2 - ui2*vr1 + ur1*vi2 - ur2*vi1)^2 + (ui1*vr3 - ui3*vr1 + ur1*vi3 - ur3*vi1)^2
  + (-ui2*vi3 + ui3*vi2 + ur2*vr3 - ur3*vr2)^2 + (ui2*vr3 - ui3*vr2 + ur2*vi3 - ur3*vi2)^2.
Proof. intros; ring. Qed.

(** Anomaly bookkeeping (A(4) = 1, A(4bar) = -1; U(1)_tint charges in left-handed form):
    right atoms in 4bar give SU(4)^3 anomaly 2 and U(1) charge sum 8; in 4 both vanish. *)
Theorem tint_anomaly_counts : 1 + 1 = 2 /\ 1 + (-1) = 0 /\ 4*1 + 4*1 = 8 /\ 4*1 + 4*(-1) = 0.
Proof. repeat split; reflexivity. Qed.

End TintCurvature.

(* ===================================================================== *)
(** * Part F. Structure of the constraint (Postulates 1 and 2)            *)
(* ===================================================================== *)

Module ConstraintStructure.
Import FockSpace.
Open Scope Z_scope.

(** H(cL, cR) = sum_k eps_k (cL m_k + cR n_k) in normal modes. *)
Definition energy2 (cL cR : Z) (eps : nat -> Z) (K : nat) (s : Config) : Z :=
  sumZ (fun k => eps k * (cL * b2z (get (fst s) k) + cR * b2z (get (snd s) k))) (seq 0 K).

Lemma sumZ_nonneg_zero : forall f l, (forall k, In k l -> 0 <= f k) -> sumZ f l = 0 ->
  forall k, In k l -> f k = 0.
Proof.
  intros f l; induction l as [|a l IH]; intros Hnn Hs k Hk; [destruct Hk|].
  rewrite sumZ_cons in Hs.
  assert (Ha : 0 <= f a) by (apply Hnn; left; reflexivity).
  assert (Hr : 0 <= sumZ f l).
  { clear IH Hs Hk. induction l as [|b l IH2]; [simpl; lia|].
    rewrite sumZ_cons. assert (0 <= f b) by (apply Hnn; right; left; reflexivity).
    assert (0 <= sumZ f l) by (apply IH2; intros j Hj; apply Hnn; destruct Hj as [<-|Hj];
      [left; reflexivity|right; right; exact Hj]). lia. }
  destruct Hk as [<-|Hk]; [lia|].
  apply IH; [intros j Hj; apply Hnn; right; exact Hj|lia|exact Hk].
Qed.

(** [prop:mirrorodd](i): if both mirror sectors enter with the same sign, the constraint is
    definite and its only zero-energy configuration is the empty one. *)
Theorem same_sign_trivial : forall cL cR eps K s,
  0 < cL -> 0 < cR -> (forall k, (k < K)%nat -> 0 < eps k) -> energy2 cL cR eps K s = 0 ->
  forall k, (k < K)%nat -> get (fst s) k = false /\ get (snd s) k = false.
Proof.
  intros cL cR eps K s HL HR He E k Hk.
  assert (Hin : In k (seq 0 K)) by (apply in_seq; lia).
  assert (Hnn : forall j, In j (seq 0 K) ->
    0 <= eps j * (cL * b2z (get (fst s) j) + cR * b2z (get (snd s) j))).
  { intros j Hj. apply in_seq in Hj. assert (Ej : 0 < eps j) by (apply He; lia).
    unfold b2z. destruct (get (fst s) j), (get (snd s) j); nia. }
  pose proof (sumZ_nonneg_zero _ _ Hnn E k Hin) as Z0.
  cbn beta in Z0. pose proof (He k Hk) as Ek. unfold b2z in Z0.
  destruct (get (fst s) k), (get (snd s) k); split; try reflexivity; nia.
Qed.

(** [prop:mirrorodd](ii): with opposite signs and |cR| <> |cL|, for spectra in which the
    rescaled levels {cL eps_k} and {cR eps_k} are jointly independent over the integers,
    only the empty configuration survives. *)
Definition joint_indep (cL cR : Z) (eps : nat -> Z) (K : nat) : Prop :=
  forall f g : nat -> Z, (forall k, (k < K)%nat -> 0 <= f k <= 1 /\ 0 <= g k <= 1) ->
    sumZ (fun k => f k * (cL * eps k) + g k * (cR * eps k)) (seq 0 K) = 0 ->
    forall k, (k < K)%nat -> f k = 0 /\ g k = 0.

Theorem generic_ratio_trivial : forall cL cR eps K s, joint_indep cL cR eps K ->
  energy2 cL cR eps K s = 0 ->
  forall k, (k < K)%nat -> get (fst s) k = false /\ get (snd s) k = false.
Proof.
  intros cL cR eps K s JI E k Hk.
  destruct (JI (fun j => b2z (get (fst s) j)) (fun j => b2z (get (snd s) j))) with (k := k)
    as [H1 H2]; [|  |exact Hk|].
  - intros j _. unfold b2z. destruct (get (fst s) j), (get (snd s) j); lia.
  - rewrite <- E. unfold energy2. apply sumZ_ext; intros; ring.
  - unfold b2z in H1, H2. destruct (get (fst s) k), (get (snd s) k); split; try reflexivity; lia.
Qed.

(** [prop:mirrorodd](iii): with cR = -cL the constraint is (cL times) the mirror-odd H,
    whose zero-energy configurations include every molecular one. *)
(** The hypothesis is satisfiable: cL = 1, cR = -2, levels 1 and 5. *)
Theorem joint_indep_witness : joint_indep 1 (-2) (fun k => match k with O => 1 | _ => 5 end) 2.
Proof.
  intros f g Hb Hs k Hk.
  destruct (Hb 0%nat ltac:(lia)) as [? ?]; destruct (Hb 1%nat ltac:(lia)) as [? ?].
  cbn in Hs. destruct k as [|[|k]]; lia.
Qed.

Theorem opposite_sign_is_H : forall cc eps K s,
  energy2 cc (-cc) eps K s = cc * energy eps K s.
Proof.
  intros cc eps K s. unfold energy2, energy. rewrite Z.mul_comm, <- sumZ_mul_r.
  apply sumZ_ext; intros; ring.
Qed.

(** [prop:pairing] U(1) charges of the elementary operators.  The U(1) factor of the tint
    group multiplies a by e^{i phi} and b by e^{-i phi}; the molecule number U(1)_M multiplies
    both by the same phase.  A bilinear is invariant iff its total charge vanishes. *)
Inductive op := adag | aop | bdag | bop.
Definition q_tint (o : op) : Z := match o with aop => 1 | adag => -1 | bop => -1 | bdag => 1 end.
Definition q_mol (o : op) : Z := match o with aop => 1 | adag => -1 | bop => 1 | bdag => -1 end.
Definition charge (q : op -> Z) (l : list op) : Z := fold_right (fun o acc => q o + acc) 0 l.

Theorem tetrad_must_pair :
  (* number operators and hopping in each sector are neutral *)
  charge q_tint [adag; aop] = 0 /\ charge q_tint [bdag; bop] = 0 /\
  (* the pairing a b (and its adjoint) is tint-neutral ... *)
  charge q_tint [aop; bop] = 0 /\ charge q_tint [bdag; adag] = 0 /\
  (* ... while chirality-mixing hopping a^dag b changes the tint charge by two units *)
  charge q_tint [adag; bop] = -2 /\ charge q_tint [bdag; aop] = 2 /\
  (* pairing carries molecule number 2 (broken only by the condensate); hopping a^dag b does not *)
  charge q_mol [aop; bop] = 2 /\ charge q_mol [adag; bop] = 0.
Proof. repeat split; reflexivity. Qed.

(** [eq:reversal] Edge reversal Y_b = -Y_f together with equal forward and backward condensates
    in the gap equations Y = kappa alpha forces kappa_b = -kappa_f: the orientation demanded by
    mirror parity and by the geometry of edges is the same orientation. *)
Theorem orientation_from_reversal : forall (kf kb alpha y : Z),
  alpha <> 0 -> kf * alpha = y -> kb * alpha = - y -> kb = - kf.
Proof. intros kf kb alpha y Ha H1 H2. apply (Z.mul_cancel_r _ _ alpha Ha). nia. Qed.

End ConstraintStructure.

(* ===================================================================== *)
(** * Part G. Cell complex: the boundary of a boundary vanishes           *)
(* ===================================================================== *)

Module CellComplex.
Open Scope Z_scope.

(** Elementary cells of the unit cube [0,1]^3: each coordinate is fixed at 0, fixed at 1,
    or free.  A k-cell has k free coordinates.  The cubical boundary is
    d c = sum_j (-1)^{t_j} (c[x_j := 1] - c[x_j := 0]), t_j = number of free coordinates
    before x_j. *)
Inductive crd := Z0 | Z1 | Fr.
Definition cell := (crd * crd * crd)%type.
Definition chain := list (Z * cell).

Definition crd_eqb (a b : crd) : bool :=
  match a, b with Z0, Z0 | Z1, Z1 | Fr, Fr => true | _, _ => false end.
Definition cell_eqb (c d : cell) : bool :=
  match c, d with ((a1, a2), a3), ((b1, b2), b3) => crd_eqb a1 b1 && crd_eqb a2 b2 && crd_eqb a3 b3 end.
Definition isfree (a : crd) : Z := match a with Fr => 1 | _ => 0 end.
Definition sgnZ (t : Z) : Z := if Z.even t then 1 else -1.

Definition bnd (c : cell) : chain :=
  match c with ((a1, a2), a3) =>
    (match a1 with Fr => [(1, ((Z1, a2), a3)); (-1, ((Z0, a2), a3))] | _ => [] end) ++
    (match a2 with Fr => [(sgnZ (isfree a1), ((a1, Z1), a3)); (- sgnZ (isfree a1), ((a1, Z0), a3))] | _ => [] end) ++
    (match a3 with Fr => [(sgnZ (isfree a1 + isfree a2), ((a1, a2), Z1));
                          (- sgnZ (isfree a1 + isfree a2), ((a1, a2), Z0))] | _ => [] end)
  end.

Definition bnd_chain (ch : chain) : chain :=
  flat_map (fun p => map (fun q => (fst p * fst q, snd q)) (bnd (snd p))) ch.

Definition coeff (ch : chain) (c : cell) : Z :=
  fold_right (fun p acc => (if cell_eqb (snd p) c then fst p else 0) + acc) 0 ch.

Definition crds := [Z0; Z1; Fr].
Definition all_cells : list cell :=
  flat_map (fun a => flat_map (fun b => map (fun c => ((a, b), c)) crds) crds) crds.

(** d(d c) = 0 for every one of the 27 cells of the cube (the 3-cell, its 6 faces, 12 edges,
    8 vertices): every coefficient of d(d c) on every cell vanishes. *)
Definition dd_zero_ok : bool :=
  forallb (fun c => forallb (fun e => Z.eqb (coeff (bnd_chain (bnd c)) e) 0) all_cells) all_cells.
Theorem boundary_of_boundary : dd_zero_ok = true.
Proof. vm_compute. reflexivity. Qed.

(** The six faces of the 3-cell, and every edge of the cube appears in exactly two of them
    with opposite signs (so the face holonomies close: second Bianchi identity). *)
Definition the_cube : cell := ((Fr, Fr), Fr).
Theorem cube_has_six_faces : length (bnd the_cube) = 6%nat.
Proof. reflexivity. Qed.
Definition edges := filter (fun c => match c with ((a, b), d) =>
  Z.eqb (isfree a + isfree b + isfree d) 1 end) all_cells.
Theorem edges_shared_twice : length edges = 12%nat /\
  forallb (fun e => Nat.eqb (length (filter (fun p => cell_eqb (snd p) e) (bnd_chain (bnd the_cube)))) 2
                    && Z.eqb (coeff (bnd_chain (bnd the_cube)) e) 0) edges = true.
Proof. split; vm_compute; reflexivity. Qed.

End CellComplex.

(* ===================================================================== *)
(** * Part H. Linearized geometry: closure, link action, TT curvature      *)
(* ===================================================================== *)

Module Linearized.
(* Indices are natural numbers (nat_scope); all values are integers (annotated %Z). *)
Local Open Scope nat_scope.

(** Totally antisymmetric symbol on {0,1,2} = {x,y,z} *)
Definition lc (i j k : nat) : Z :=
  match i, j, k with
  | 0,1,2 | 1,2,0 | 2,0,1 => 1%Z
  | 0,2,1 | 2,1,0 | 1,0,2 => (-1)%Z
  | _,_,_ => 0%Z end.

Section Closure.
Variables (p pc A B : Z).
(** Wave vector along z: ph_mu = e^{i q_mu} - 1 is (0, 0, p); pc is its complex conjugate
    and p * pc = d^2 = (2 sin(q/2))^2.  TT tetrad perturbation (real amplitudes A, B):
    delta e^i_mu with (xx, yy) = (A, -A) and (xy, yx) = (B, B). *)
Definition ph (mu : nat) : Z := match mu with 2 => p | _ => 0%Z end.
Definition phc (mu : nat) : Z := match mu with 2 => pc | _ => 0%Z end.
Definition de (i mu : nat) : Z :=
  match i, mu with 0,0 => A | 1,1 => (-A)%Z | 0,1 => B | 1,0 => B | _,_ => 0%Z end.
(** Closed form of the connection fixed by closure, times y: Theta^r_mu = p eps_{r z i} de^i_mu *)
Definition Th (r mu : nat) : Z := (p * (lc r 2 0 * de 0 mu + lc r 2 1 * de 1 mu))%Z.
Definition Thc (r mu : nat) : Z := (pc * (lc r 2 0 * de 0 mu + lc r 2 1 * de 1 mu))%Z.
(** linearized closure in the (mu,nu) plane, component i, multiplied by y *)
Definition closure (mu nu i : nat) : Z :=
  (ph mu * de i nu - ph nu * de i mu
   + (lc i 0 nu * Th 0 mu + lc i 1 nu * Th 1 mu + lc i 2 nu * Th 2 mu)
   - (lc i 0 mu * Th 0 nu + lc i 1 mu * Th 1 nu + lc i 2 mu * Th 2 nu))%Z.

(** [prop:closure] The closed form solves all nine closure equations. *)
Theorem closure_solved : forall mu nu i, In mu [0;1;2] -> In nu [0;1;2] -> In i [0;1;2] ->
  closure mu nu i = 0%Z.
Proof.
  intros mu nu i Hm Hn Hi.
  destruct Hm as [<-|[<-|[<-|[]]]]; destruct Hn as [<-|[<-|[<-|[]]]];
  destruct Hi as [<-|[<-|[<-|[]]]]; cbv beta iota zeta delta [closure Th de ph lc]; ring.
Qed.

Definition sum3 (f : nat -> Z) : Z := (f O + f (S O) + f (S (S O)))%Z.
(** y^2 sum |theta|^2 and y^2 sum |F|^2, with F_{mu nu} = ph_mu th_nu - ph_nu th_mu *)
Definition kin : Z := sum3 (fun r => sum3 (fun mu => (Th r mu * Thc r mu)%Z)).
Definition Fm (mu nu r : nat) : Z := (ph mu * Th r nu - ph nu * Th r mu)%Z.
Definition Fmc (mu nu r : nat) : Z := (phc mu * Thc r nu - phc nu * Thc r mu)%Z.
Definition mag : Z := sum3 (fun r => (Fm 0 1 r * Fmc 0 1 r + Fm 0 2 r * Fmc 0 2 r + Fm 1 2 r * Fmc 1 2 r)%Z).
Definition de_norm : Z := sum3 (fun i => sum3 (fun mu => (de i mu * de i mu)%Z)).

(** [prop:closure] On the closure surface the link action of a TT wave is
    y^2 K = d^2 (d^2 - omega^2) |de|^2: kinetic part d^2 |de|^2, magnetic part d^4 |de|^2. *)
Theorem link_action_kinetic : kin = (p * pc * de_norm)%Z.
Proof. cbv beta iota zeta delta [kin sum3 Th Thc de de_norm lc]; ring. Qed.
Theorem link_action_magnetic : mag = (p * pc * (p * pc) * de_norm)%Z.
Proof. cbv beta iota zeta delta [mag Fm Fmc sum3 Th Thc ph phc de de_norm lc]; ring. Qed.
End Closure.

(** The homogeneous closure system has only the trivial solution: closure fixes the
    connection uniquely from the tetrad (lattice Levi-Civita condition). *)
Definition Tm (t00 t01 t02 t10 t11 t12 t20 t21 t22 : Z) (r mu : nat) : Z :=
  match r, mu with
  | 0,0 => t00 | 0,1 => t01 | 0,2 => t02 | 1,0 => t10 | 1,1 => t11 | 1,2 => t12
  | 2,0 => t20 | 2,1 => t21 | _,_ => t22 end.
Definition hom (T : nat -> nat -> Z) (mu nu i : nat) : Z :=
  ((lc i 0 nu * T O mu + lc i 1 nu * T (S O) mu + lc i 2 nu * T (S (S O)) mu)
   - (lc i 0 mu * T O nu + lc i 1 mu * T (S O) nu + lc i 2 mu * T (S (S O)) nu))%Z.
Theorem closure_unique : forall t00 t01 t02 t10 t11 t12 t20 t21 t22 : Z,
  let T := Tm t00 t01 t02 t10 t11 t12 t20 t21 t22 in
  hom T 0 1 0 = 0%Z -> hom T 0 1 1 = 0%Z -> hom T 0 1 2 = 0%Z ->
  hom T 0 2 0 = 0%Z -> hom T 0 2 1 = 0%Z -> hom T 0 2 2 = 0%Z ->
  hom T 1 2 0 = 0%Z -> hom T 1 2 1 = 0%Z -> hom T 1 2 2 = 0%Z ->
  (t00 = 0 /\ t01 = 0 /\ t02 = 0 /\ t10 = 0 /\ t11 = 0 /\ t12 = 0 /\ t20 = 0 /\ t21 = 0 /\ t22 = 0)%Z.
Proof. intros t00 t01 t02 t10 t11 t12 t20 t21 t22 T; cbv [T hom Tm lc]; intros; lia. Qed.

Section TTcurvature.
Variables (q w : Z).
(** Plane TT wave exp(i(qz - wt)), k_mu = (-w, 0, 0, q); linearized Riemann tensor
    R_{mu nu rho sigma} = -(1/2) T_{mu nu rho sigma} with T below; eta = diag(-1,1,1,1). *)
Definition kv (m : nat) : Z := match m with 0 => (- w)%Z | 3 => q | _ => 0%Z end.
Definition etaN (m : nat) : Z := match m with 0 => (-1)%Z | _ => 1%Z end.
Definition cross (m n : nat) : Z := match m, n with 1,2 | 2,1 => 1%Z | _,_ => 0%Z end.
Definition plus (m n : nat) : Z := match m, n with 1,1 => 1%Z | 2,2 => (-1)%Z | _,_ => 0%Z end.
Definition Tc (e : nat -> nat -> Z) (m n r s : nat) : Z :=
  (kv n * kv r * e m s + kv m * kv s * e n r - kv m * kv r * e n s - kv n * kv s * e m r)%Z.
Definition sum4 (f : nat -> Z) : Z := (f O + f (S O) + f (S (S O)) + f (S (S (S O))))%Z.
Definition sq (e : nat -> nat -> Z) (m n : nat) : Z :=
  sum4 (fun r => sum4 (fun s => (Tc e m n r s * Tc e m n r s * etaN m * etaN n * etaN r * etaN s)%Z)).
Definition rot (e : nat -> nat -> Z) : Z :=
  sum4 (fun m => sum4 (fun n => if andb (negb (Nat.eqb m 0)) (negb (Nat.eqb n 0)) then sq e m n else 0%Z)).
Definition boost (e : nat -> nat -> Z) : Z :=
  sum4 (fun m => sum4 (fun n => if xorb (Nat.eqb m 0) (Nat.eqb n 0) then sq e m n else 0%Z)).
Definition full (e : nat -> nat -> Z) : Z := sum4 (fun m => sum4 (fun n => sq e m n)).

(** [eq:sectors] times 4 (R = -T/2): rotation sector 2 q^2 (q^2 - w^2), boost sector
    -2 w^2 (q^2 - w^2), total Riemann^2 = 2 (q^2 - w^2)^2, for both polarizations. *)
Theorem tt_sectors_cross :
  (rot cross = 4 * (2 * q^2 * (q^2 - w^2)) /\ boost cross = 4 * (- 2 * w^2 * (q^2 - w^2)) /\
   full cross = 4 * (2 * (q^2 - w^2)^2))%Z.
Proof. cbv beta iota zeta delta [rot boost full sq sum4 Tc kv etaN cross andb negb xorb Nat.eqb]; repeat split; ring. Qed.
Theorem tt_sectors_plus :
  (rot plus = 4 * (2 * q^2 * (q^2 - w^2)) /\ boost plus = 4 * (- 2 * w^2 * (q^2 - w^2)) /\
   full plus = 4 * (2 * (q^2 - w^2)^2))%Z.
Proof. cbv beta iota zeta delta [rot boost full sq sum4 Tc kv etaN plus andb negb xorb Nat.eqb]; repeat split; ring. Qed.
End TTcurvature.

Section Breathing.
Variables (p pc A : Z).
(** Transverse breathing perturbation for q along z: (xx, yy) = (A, A), helicity 0. *)
Definition deb (i mu : nat) : Z := match i, mu with 0,0 => A | 1,1 => A | _,_ => 0%Z end.
Definition Thb (r mu : nat) : Z := (p * (lc r 2 0 * deb 0 mu + lc r 2 1 * deb 1 mu))%Z.
Definition Thbc (r mu : nat) : Z := (pc * (lc r 2 0 * deb 0 mu + lc r 2 1 * deb 1 mu))%Z.
Definition closure_b (mu nu i : nat) : Z :=
  (ph p mu * deb i nu - ph p nu * deb i mu
   + (lc i 0 nu * Thb 0 mu + lc i 1 nu * Thb 1 mu + lc i 2 nu * Thb 2 mu)
   - (lc i 0 mu * Thb 0 nu + lc i 1 mu * Thb 1 nu + lc i 2 mu * Thb 2 nu))%Z.
Definition kin_b : Z := sum3 (fun r => sum3 (fun mu => (Thb r mu * Thbc r mu)%Z)).
Definition Fb (mu nu r : nat) : Z := (ph p mu * Thb r nu - ph p nu * Thb r mu)%Z.
Definition Fbc (mu nu r : nat) : Z := (phc pc mu * Thbc r nu - phc pc nu * Thbc r mu)%Z.
Definition mag_b : Z := sum3 (fun r => (Fb 0 1 r * Fbc 0 1 r + Fb 0 2 r * Fbc 0 2 r + Fb 1 2 r * Fbc 1 2 r)%Z).
Definition norm_b : Z := sum3 (fun i => sum3 (fun mu => (deb i mu * deb i mu)%Z)).

(** [prop:linkspec] The same closed-form connection solves closure for the breathing mode,
    and its link action is again d^2 (d^2 - omega^2) |de|^2: it travels on the link light cone. *)
Theorem breathing_closure_solved : forall mu nu i, In mu [0;1;2] -> In nu [0;1;2] -> In i [0;1;2] ->
  closure_b mu nu i = 0%Z.
Proof.
  intros mu nu i Hm Hn Hi.
  destruct Hm as [<-|[<-|[<-|[]]]]; destruct Hn as [<-|[<-|[<-|[]]]];
  destruct Hi as [<-|[<-|[<-|[]]]]; cbv beta iota zeta delta [closure_b Thb deb ph lc]; ring.
Qed.
Theorem breathing_link_action : kin_b = (p * pc * norm_b)%Z /\ mag_b = (p * pc * (p * pc) * norm_b)%Z.
Proof.
  split.
  - cbv beta iota zeta delta [kin_b sum3 Thb Thbc deb norm_b lc]; ring.
  - cbv beta iota zeta delta [mag_b Fb Fbc sum3 Thb Thbc ph phc deb norm_b lc]; ring.
Qed.
End Breathing.

(** [prop:linkspec] Lagrange identity for the lattice field strength of one spin component:
    sum_{mu<nu} |p_mu th_nu - p_nu th_mu|^2 = |p|^2 |th|^2 - |sum_mu p_mu conj(th_mu)|^2,
    with p_mu = a_mu + i b_mu and th_mu = c_mu + i d_mu.  On the complement of the gauge
    directions th = p lambda the last term vanishes, so the magnetic form is |d|^2 |th|^2. *)
Definition cre (x y u v : Z) : Z := (x * u - y * v)%Z.
Definition cim (x y u v : Z) : Z := (x * v + y * u)%Z.
Definition n2 (x y : Z) : Z := (x * x + y * y)%Z.
Definition Fsq (a1 b1 c1 d1 a2 b2 c2 d2 : Z) : Z :=
  n2 (cre a1 b1 c2 d2 - cre a2 b2 c1 d1)%Z (cim a1 b1 c2 d2 - cim a2 b2 c1 d1)%Z.
Theorem link_magnetic_lagrange : forall a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Z,
  (Fsq a1 b1 c1 d1 a2 b2 c2 d2 + Fsq a1 b1 c1 d1 a3 b3 c3 d3 + Fsq a2 b2 c2 d2 a3 b3 c3 d3
   = (n2 a1 b1 + n2 a2 b2 + n2 a3 b3) * (n2 c1 d1 + n2 c2 d2 + n2 c3 d3)
     - n2 (a1 * c1 + b1 * d1 + a2 * c2 + b2 * d2 + a3 * c3 + b3 * d3)
          (b1 * c1 - a1 * d1 + b2 * c2 - a2 * d2 + b3 * c3 - a3 * d3))%Z.
Proof. intros; cbv beta iota zeta delta [Fsq n2 cre cim]; ring. Qed.

End Linearized.

(* ===================================================================== *)
(** * Part I. Gravity models: quadratic actions, positivity, f(R)          *)
(* ===================================================================== *)

Module GravityModels.
Open Scope Z_scope.

(** With 6E = 6C^2 - 12S^2 + R^2 (Euler density; S^2 traceless Ricci squared):
    k0 R^2 + k1 S^2 + k2 C^2 = (k0 + k1/12) R^2 + (k2 + k1/2) C^2 - (k1/2) E (times 12). *)
Theorem quad_reduction : forall k0 k1 k2 R2 S2 C2 : Z,
  12*(k0*R2 + k1*S2 + k2*C2) = (12*k0 + k1)*R2 + (6*k1 + 12*k2)*C2 - k1*(6*C2 - 12*S2 + R2).
Proof. intros; ring. Qed.

(** Map to R + a R^2 + b Ric^2 (12a = 12k0 - 3k1 - 8k2, b = k1 + 2k2): 12(3a + b) = 36k0 + 3k1. *)
Theorem stelle_molecular : forall k0 k1 k2 a12 b : Z,
  a12 = 12*k0 - 3*k1 - 8*k2 -> b = k1 + 2*k2 -> 3*a12 + 12*b = 36*k0 + 3*k1.
Proof. intros; subst; ring. Qed.

(** No massive spin-2 (k1 + 2k2 = 0) with non-negative oscillator coefficients forces k1 = k2 = 0. *)
Theorem fR_from_positive_energies : forall k1 k2 : Z, 0 <= k1 -> 0 <= k2 -> k1 + 2*k2 = 0 -> k1 = 0 /\ k2 = 0.
Proof. lia. Qed.

(** [prop:positivity] A quadratic form a R^2 + b S^2 + c C^2 + d (C*C) that is non-negative for all
    curvature data, whose S^2, C^2, C*C take every value independently at R = 0 (they are
    indefinite in Lorentzian signature), is a non-negative multiple of R^2 alone. *)
Theorem positivity_forces_R2 : forall a b c d : Z,
  (forall r s w p : Z, 0 <= a*(r*r) + b*s + c*w + d*p) -> b = 0 /\ c = 0 /\ d = 0 /\ 0 <= a.
Proof.
  intros a b c d H.
  pose proof (H 0 1 0 0); pose proof (H 0 (-1) 0 0); pose proof (H 0 0 1 0);
  pose proof (H 0 0 (-1) 0); pose proof (H 0 0 0 1); pose proof (H 0 0 0 (-1)); pose proof (H 1 0 0 0).
  lia.
Qed.

(** f(R) = R - 2 Lambda + beta R^2: trace equation f'R - 2f = 4 Lambda - R, so Rbar = 4 Lambda;
    scalaron numerator f' - R f'' at Rbar = 1; pure R^2 has de Sitter vacua of every radius. *)
Theorem fR_dS_condition : forall R L beta : Z,
  (1 + 2*beta*R)*R - 2*(R - 2*L + beta*R*R) = 4*L - R.
Proof. intros; ring. Qed.
Theorem scalaron_numerator : forall L beta : Z, (1 + 2*beta*(4*L)) - (4*L)*(2*beta) = 1.
Proof. intros; ring. Qed.
Theorem pure_R2_scale_free : forall R c : Z, (2*c*R)*R - 2*(c*R*R) = 0.
Proof. intros; ring. Qed.

(** Starobinsky-plus-scalar model f = R - 2 Lambda + beta R^2 - xi R Phi^2, V = m^2 Phi^2/2:
    constant vacuum: trace f'R - 2f + 2 m^2 Phi^2 = 0 with m^2 = -xi R  <->  R (1 + xi Phi^2) = 4 Lambda. *)
Theorem scalar_tensor_static_vacuum : forall R L beta xi P m2 : Z, m2 = -(xi*R) ->
  ((1 + 2*beta*R - xi*P)*R - 2*(R - 2*L + beta*R*R - xi*R*P) + 2*m2*P = 0 <-> R*(1 + xi*P) = 4*L).
Proof. intros R L beta xi P m2 ->. split; intros H; nia. Qed.

End GravityModels.

(* ===================================================================== *)
(** * Part J. Field identities over the real numbers                       *)
(* ===================================================================== *)

Module FieldIdentities.
Open Scope R_scope.

(** [eq:scalaron]: for f = alpha R + beta R^2, m_f^2 = (f'/f'' - Rbar)/3 = alpha/(6 beta). *)
Theorem scalaron_mass : forall alpha beta Rb : R, beta <> 0 ->
  ((alpha + 2 * beta * Rb) / (2 * beta) - Rb) / 3 = alpha / (6 * beta).
Proof. intros; field; auto. Qed.

(** Starobinsky-plus-scalar form f = R (1 - xi Phi^2) + beta R^2. *)
Theorem scalaron_mass_FL : forall xi Phi beta Rb : R, beta <> 0 ->
  (((1 - xi * Phi ^ 2) + 2 * beta * Rb) / (2 * beta) - Rb) / 3 = (1 - xi * Phi ^ 2) / (6 * beta).
Proof. intros; field; auto. Qed.

(** [prop:stelle]: Ricci basis (a = -c, b = 4c) and Weyl basis (beta_R = c/3, alpha_W = 2c) agree. *)
Theorem stelle_masses : forall c : R, c <> 0 ->
  let a := - c in let b := 4 * c in let betaR := c / 3 in let alphaW := 2 * c in
  1 / (2 * (3 * a + b)) = 1 / (2 * c) /\ 1 / (6 * betaR) = 1 / (2 * c) /\
  - 1 / b = - 1 / (4 * c) /\ - 1 / (2 * alphaW) = - 1 / (4 * c).
Proof.
  intros c Hc a b betaR alphaW; subst a b betaR alphaW.
  repeat split; field; repeat split; auto; lra.
Qed.

Theorem stelle_no_stable_c : forall c : R, ~ (0 < 1 / (2 * c) /\ 0 < - 1 / (4 * c)).
Proof.
  intros c [H1 H2]. destruct (Rlt_or_le 0 c) as [Hc|Hc].
  - assert (0 < 1 / (4 * c)) by (apply Rdiv_lt_0_compat; lra).
    assert (- 1 / (4 * c) = - (1 / (4 * c))) by (field; lra). lra.
  - destruct (Req_dec c 0) as [->|Hc0].
    + replace (2 * 0) with 0 in H1 by ring. unfold Rdiv in H1. rewrite Rinv_0, Rmult_0_r in H1. lra.
    + assert (0 < 1 / (- (2 * c))) by (apply Rdiv_lt_0_compat; lra).
      assert (1 / (2 * c) = - (1 / (- (2 * c)))) by (field; lra). lra.
Qed.

(** Einstein-frame potential of f = R + R^2/(6 M^2): with F = f'(R),
    V = (Mp^2/2)(R F - f)/F^2 = (3/4) M^2 Mp^2 (1 - 1/F)^2. *)
Theorem starobinsky_potential : forall M Mp F : R, M <> 0 -> F <> 0 ->
  let Rc := 3 * M ^ 2 * (F - 1) in let f := Rc + Rc ^ 2 / (6 * M ^ 2) in
  F = 1 + Rc / (3 * M ^ 2) /\ Mp ^ 2 / 2 * (Rc * F - f) / F ^ 2 = 3 / 4 * M ^ 2 * Mp ^ 2 * (1 - 1 / F) ^ 2.
Proof. intros M Mp F HM HF Rc f; subst Rc f. split; field; auto. Qed.

(** The R^2 coefficient M_P^2/(12 M^2) equals N^2/(288 pi^2 A_s) when A_s = N^2 M^2/(24 pi^2 M_P^2). *)
Theorem R2_coefficient : forall N M Mp : R, N <> 0 -> M <> 0 -> Mp <> 0 ->
  let As := N ^ 2 * M ^ 2 / (24 * PI ^ 2 * Mp ^ 2) in Mp ^ 2 / (12 * M ^ 2) = N ^ 2 / (288 * PI ^ 2 * As).
Proof. intros N M Mp HN HM HP As; subst As. pose proof PI_RGT_0. field; repeat split; auto; lra. Qed.

(** [prop:closure], real form: for y <> 0 the kinetic and magnetic link terms of a TT wave on the
    closure surface are (d^2/y^2)|de|^2 and (d^4/y^2)|de|^2, so K = (d^2/y^2)(d^2 - w^2)|de|^2
    vanishes exactly on the lattice light cone w^2 = d^2 and has no term (d^2 - w^2) with a
    d-independent coefficient (no Einstein term). *)
Theorem link_action_light_cone : forall d2 w2 y n : R, y <> 0 ->
  let K := (d2 * d2 / (y * y)) * n - w2 * (d2 / (y * y)) * n in
  K = (d2 / (y * y)) * (d2 - w2) * n /\ (w2 = d2 -> K = 0).
Proof. intros d2 w2 y n Hy K; subst K. split; [field; auto|intros ->; field; auto]. Qed.

(** Induced Einstein term: K = (q^2 - w^2)(M^2 + q^2/y^2) keeps a single pole at w^2 = q^2 for every
    M^2 >= 0 (the rotation-sector term does not shift the light cone). *)
Theorem single_pole_with_einstein : forall q2 w2 M2 y : R, y <> 0 -> 0 <= M2 -> 0 <= q2 ->
  (q2 - w2) * (M2 + q2 / (y * y)) = 0 -> (M2 + q2 / (y*y) = 0 /\ q2 = 0 /\ M2 = 0) \/ w2 = q2.
Proof.
  intros q2 w2 M2 y Hy HM Hq H.
  assert (Hyy : 0 < y * y) by (apply Rsqr_pos_lt; exact Hy).
  assert (Hd : 0 <= q2 / (y * y)) by (apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
  apply Rmult_integral in H. destruct H as [H|H]; [right; lra|left].
  assert (q2 / (y*y) = 0) by lra.
  assert (q2 = 0).
  { unfold Rdiv in H0. apply Rmult_integral in H0. destruct H0; [lra|].
    exfalso. apply (Rinv_neq_0_compat (y*y)); [lra|assumption]. }
  repeat split; lra.
Qed.

End FieldIdentities.

(* ===================================================================== *)
(** * Audit                                                                *)
(* ===================================================================== *)
Print Assumptions FockSpace.car_c.
Print Assumptions FockSpace.car_d.
Print Assumptions FockSpace.pauli_c.
Print Assumptions FockSpace.cdag_anticomm.
Print Assumptions FockSpace.c_cdag_anticomm.
Print Assumptions FockSpace.ddag_anticomm.
Print Assumptions FockSpace.cdag_ddag_anticomm.
Print Assumptions FockSpace.molecules_commute.
Print Assumptions FockSpace.molecule_pauli.
Print Assumptions FockSpace.molecule_hardcore.
Print Assumptions FockSpace.molecule_cross.
Print Assumptions FockSpace.molecule_atom_comm_c.
Print Assumptions FockSpace.molecule_atom_comm_d.
Print Assumptions FockSpace.H_diag.
Print Assumptions FockSpace.H_mirror.
Print Assumptions FockSpace.H_Xdag_comm.
Print Assumptions FockSpace.wdw_molecular_solution.
Print Assumptions FockSpace.molecules_at_occ.
Print Assumptions FockSpace.molecules_support.
Print Assumptions FockSpace.distinct_solutions.
Print Assumptions FockSpace.molecules_repeat.
Print Assumptions FockSpace.bcs_solution.
Print Assumptions FockSpace.pair_shift.
Print Assumptions FockSpace.balance_iff.
Print Assumptions FockSpace.zero_point_cancellation.
Print Assumptions FockSpace.no_go.
Print Assumptions FockSpace.kernel_scale.
Print Assumptions FockSpace.stelle_channel_tachyon.
Print Assumptions FockSpace.kernel_molecular.
Print Assumptions FockSpace.sign_indep_witness.
Print Assumptions SpinorIdentities.eta_from_pairing.
Print Assumptions SpinorIdentities.det_is_minus_eta.
Print Assumptions SpinorIdentities.single_molecule_null.
Print Assumptions SpinorIdentities.dyad_identity.
Print Assumptions SpinorIdentities.tetrad_metric_spinor.
Print Assumptions SpinorIdentities.su2_pseudoreal.
Print Assumptions TintCurvature.two_atom_dims.
Print Assumptions TintCurvature.two_molecule_dims.
Print Assumptions TintCurvature.four_atom_dims.
Print Assumptions TintCurvature.weyl_needs_four_tints.
Print Assumptions TintCurvature.weyl_singlet_at_four.
Print Assumptions TintCurvature.weyl_charged_above_four.
Print Assumptions TintCurvature.ricci_needs_two_tints.
Print Assumptions TintCurvature.weyl_copies_at_four.
Print Assumptions TintCurvature.tint_dims_at_four.
Print Assumptions TintCurvature.curvature_components.
Print Assumptions TintCurvature.exchange_is_odd.
Print Assumptions TintCurvature.patch_count.
Print Assumptions TintCurvature.patch_count_choose.
Print Assumptions TintCurvature.patch_enumeration.
Print Assumptions TintCurvature.patch_fifteen.
Print Assumptions TintCurvature.vandermonde_small.
Print Assumptions TintCurvature.tint_metric_norm.
Print Assumptions TintCurvature.tint_anomaly_counts.
Print Assumptions ConstraintStructure.same_sign_trivial.
Print Assumptions ConstraintStructure.generic_ratio_trivial.
Print Assumptions ConstraintStructure.joint_indep_witness.
Print Assumptions ConstraintStructure.opposite_sign_is_H.
Print Assumptions ConstraintStructure.tetrad_must_pair.
Print Assumptions ConstraintStructure.orientation_from_reversal.
Print Assumptions CellComplex.boundary_of_boundary.
Print Assumptions CellComplex.cube_has_six_faces.
Print Assumptions CellComplex.edges_shared_twice.
Print Assumptions Linearized.closure_solved.
Print Assumptions Linearized.link_action_kinetic.
Print Assumptions Linearized.link_action_magnetic.
Print Assumptions Linearized.closure_unique.
Print Assumptions Linearized.tt_sectors_cross.
Print Assumptions Linearized.tt_sectors_plus.
Print Assumptions Linearized.breathing_closure_solved.
Print Assumptions Linearized.breathing_link_action.
Print Assumptions Linearized.link_magnetic_lagrange.
Print Assumptions GravityModels.quad_reduction.
Print Assumptions GravityModels.stelle_molecular.
Print Assumptions GravityModels.fR_from_positive_energies.
Print Assumptions GravityModels.positivity_forces_R2.
Print Assumptions GravityModels.fR_dS_condition.
Print Assumptions GravityModels.scalaron_numerator.
Print Assumptions GravityModels.pure_R2_scale_free.
Print Assumptions GravityModels.scalar_tensor_static_vacuum.
Print Assumptions FieldIdentities.scalaron_mass.
Print Assumptions FieldIdentities.scalaron_mass_FL.
Print Assumptions FieldIdentities.stelle_masses.
Print Assumptions FieldIdentities.stelle_no_stable_c.
Print Assumptions FieldIdentities.starobinsky_potential.
Print Assumptions FieldIdentities.R2_coefficient.
Print Assumptions FieldIdentities.link_action_light_cone.
Print Assumptions FieldIdentities.single_pole_with_einstein.
