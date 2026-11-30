# Combined paper (Nov 30, 2026): papers I and II merged, postulates first

**Title:** Spacetime Molecules: Lorentzian Geometry and Massless Spin-2 Waves from Two Postulates on Fermionic Spinor Atoms
**Length:** 15 pages, REVTeX reprint layout. Budget was about 24 pages (average PRD article plus 10).
**Abstract:** 1870 of 1920 arXiv characters.

## Structure
I Intro (main results, relation to earlier work, what is not claimed) · II Postulates P1 (atoms), P2 (U(4) tint), A1-A4 ·
III Kinematics (null molecules, tint-invariant metric M - TT = Omega^2 eta, curvature molecules / four tints) ·
IV Constraint (no-go, mirror-odd forced, exact solution, hard-core bosons, condensates, site-local corollary) ·
V Geometry (Cartan, spectral, Bianchi = dd=0, scale freedom, Stelle tachyon, positivity -> +beta R^2) ·
VI Dynamics (tetrad must pair, Lagrangian, mirror-parity table, Z_phys, patch count, null condition) ·
VII Spin 2 (saddle, torsion waves, curvature propagation = Bianchi, closure -> massless tensor modes, sectors, physical picture) ·
VIII Low energies (closure conjecture, models table, observational conditions) · IX Formal verification · X Discussion.

## New in this version
- **Proposition 14 (analytic):** linearized closure gives the connection in closed form,
  theta_mu = (e^{iq}-1)/y z x delta e_mu. On that connection the link action of every TT wave is
  K = (d^2/y^2)(d^2 - omega^2)|delta e|^2. The massless pole on the link light cone is now proved
  (Rocq/Lean/SymPy) instead of only found in the RPA. The link action is the same for B1 and B2, so the
  2-7% B1 shift comes from the atoms.
- Consistency of positivity (Lorentz-invariant regime) with the rotation-sector action: the rotation
  sector factorizes as (d^2 - omega^2) and does not shift the pole. With an induced Einstein term the
  pole stays single at omega = q (proved).
- Curvature-ladder table; overview figure; de Sitter-connection remark (the tetrad block enters as pairing,
  which resolves the caveat left open in paper I).
- Corollary 2 (four tints) is now conditional. New consistency item (7): curvature has two representations
  (link holonomy vs atomic quantum numbers), and their relation is open.
- dS/CFT material (de Sitter postulate, shadow dictionary, SM table, conformal algebra) **dropped** to keep
  the paper focused; it can return in a follow-up.
- Bibliography: 90 cited references, including new engagement with spin networks (Penrose 1971), causal
  sets, CDT, emergent-graviton lattice models (Gu-Wen 2012, Xu 2006), and Obukhov-Hehl on Diakonov.

## Verification
- Rocq (Coq 8.18.0): 83 audited theorems compile; 75 axiom-free; 8 real-number identities use only the
  real-library axioms.
- Lean: the same 83 names. New theorems are **uncompiled** (the Lean download hosts were blocked in this
  session). Run verify.sh.
- Notebook: 76/76 checks pass (Lean build reported as SKIP), about 5 min with the full 2^16 count.
- The RPA numbers (Results 1-3, Table IV) come from the paper II dynamics notebook
  (spacetime_molecules_II_companion.ipynb), which must be added to anc/.

## Left for the author
- Confirm the research-methods paragraph.
- FarmerLarson2026 title (EMRI manuscript) and status.
- Add the dynamics notebook to anc/; compile the Lean file.
- Corollary 2 / item (7): decide whether the four-tint argument stays a headline.
