# Changes in v7.1 (Nov 29, 2026)

Layout and submission fixes only; no numbered result, equation, or proposition changed.

- **Tables VII and VIII (formal results and claim status) split into two parts.** In v7.0 both tables were taller than
  the page and ran off the bottom: Table VIII lost its last six rows (shadow dictionary, Standard-Model coupling,
  R^2 inflaton, predictions P6-P8, positivity, model compatibility), and the end of Table VII's last row (part of the
  GravityModels theorem list) was cut. Each now continues on a second page
  under the same number, marked "(Continued.)", so table numbering is unchanged. The paper is now 37 pages.
- **array package loaded at its 2016 version** (`\usepackage{array}[=2016-10-06]`, placed before dcolumn).
  arXiv advises this for REVTeX under TeX Live 2025. Under TeX Live 2023 the output is pixel-identical.
- **Empty acknowledgments section and the two author-note comments removed**, so no blank ACKNOWLEDGMENTS heading
  appears. The research-methods paragraph is unchanged; the author should confirm it describes how the work was done.
- **References.** DOI added for SPHEREx (ApJ 999, 139; 10.3847/1538-4357/ae2be2) and volume 112 for Bianchi and
  Gamonal (PRD). The notebook's reference list was updated to match.
- **Cleaner build log (v7.1.1).** `\texorpdfstring` in the title and four section headings removes the nine hyperref
  "Token not allowed in a PDF string" warnings; PDF title and author metadata set; `\qquad` → `\quad` in Eqs. (28) and
  (29) removes the two 1-pt overfull boxes. The only remaining LaTeX warning is REVTeX's standard nameref note.
- **arXiv package.** `molecular_spacetime_arxiv_v7.1.1.tar.gz` holds the source with comments stripped, the .bbl, five
  figures, and `anc/` (notebook, Lean and Rocq files, verify.sh, Dockerfile, verify.yml, README, requirements).

# Changes in v7.0 (Nov 29, 2026)

Numbers refer to v7.0. Because new propositions, equations, tables, and references are inserted from Sec. II G on,
numbers after Proposition 4, Eq. (10), and Table I of v6.3 shift (for example, the Kramers proposition was 6 and is
now 11; Corollary *site-local* was 2 and is now 4; the Stelle proposition was 19 and is now 24; the old Table I is now
Table II; the Conclusions are now Sec. XI). The notebook was regenerated with the new numbering throughout.

## New material

- **Sec. I C, Gravitons and the Weinberg–Witten theorem.** Why the theorem does not exclude the construction (no
  background or microscopic stress tensor; the graviton is a fluctuation *of* the geometry; Lorentz invariance is
  emergent), and the remaining obligation: emergent diffeomorphism invariance.
- **Sec. II G, Tint.** Definition 1 (tint; right atoms carry the conjugate representation, fixed by the mirror map);
  Eq. (11), the tint-neutral molecule; Proposition 5, the tint-invariant metric
  M^ab − T^a T^b = Ω² η^ab with Ω² = det H = Σ|ω_αβ|², which contains Proposition 3 (N_t = 2) and Corollary 1;
  Corollary 2, the tint-neutral molecule is the time leg, and SU(2) tint rotates the spatial legs (N_t = 2).
- **Sec. II H, Curvature molecules.** Eq. (14), the spinor curvature dictionary; Eq. (15), Schur–Weyl content;
  Proposition 6 (Ricci molecule: four atoms, N_t ≥ 2; Weyl molecule: eight atoms, N_t ≥ 4; 40 Weyl copies at N_t = 4);
  Corollary 3 and Table I, the curvature ladder (observed gravitational waves imply N_t ≥ 4); Proposition 7, tint
  content at N_t = 4 (single-patch Weyl states are the tinted 20′).
- **Sec. III F, Tint transporters and gauged tint.** Eq. (22); Proposition 9 (gauge covariance, mirror antisymmetry,
  which results survive, Kramers caveat); Proposition 10, the Weyl string (two eight-atom patches joined by 20′ flux);
  requirements (confinement or a gap, ΔN_eff ≈ 0.8 otherwise; the chiral SU(4)³ anomaly as a constraint on the
  low-energy spectrum; U(1)_tint kept as the balance constraint).
- **Sec. X, Gravity models in molecular spacetime and their observational tests.** Table X (criteria C1–C6);
  Proposition 26, positivity selects +βR²; superfluid kinematics; GR, f(R), scalar–tensor, Starobinsky, and
  Starobinsky-plus-scalar gravity, each with a verdict and "if we live in a molecular-superfluid universe" predictions
  for LIGO/Virgo/KAGRA, ET/CE, LISA, BBO/DECIGO, CMB, PTAs, and torsion balances; Tables XI–XII; Fig. 5.

## Changes to existing text

- *flavor* → *tint* and N_f → N_t throughout.
- Abstract, Summary of results, physical-picture paragraphs, Conclusions, falsifiability list (one new item: an r
  below 3(n_s − 1)² would indicate a Weyl² term and exclude the positivity rule).
- Sec. III B: tint is a spectator for tint-flat links, suppressed until Sec. III F.
- Sec. IV: Kramers multiplets stated for tint-flat links; the relative phase N_/ − N_\ identified with the U(1) of the
  tint group; a remark after Corollary 4 (generic tint holonomies force the site-local order parameter to be the
  tint-neutral molecule).
- Sec. V H: pointer to the positivity rule. Sec. VII: pointer to Sec. X.
- Sec. VIII: Lean ≥ 4.22 (the `grind` tactic; tested with 4.33.0); trusted base updated (under Lean 4.33 the
  conformal-algebra theorems depend on `propext`); Table VII has three new rows; the "Not formalized" list has one
  new item.
- Sec. IX: Table VIII has ten new rows, Table IX seven; the statistics paragraph notes that the tint thresholds are a
  consequence of Fermi statistics; the related-programs paragraph compares tint with color and with the Ashtekar–
  Barbero SU(2).
- Appendix B: Lean version; `verify.sh`, `Dockerfile`, and `.github/workflows/verify.yml` are now part of the
  repository.
- Research methods: the tint property and the four- and eight-atom configurations are listed as the author's.
- 18 references added (Weinberg–Witten, Maldacena, Elitzur, Nielsen–Ninomiya, 't Hooft, Slansky, Fulton–Harris,
  Bianchi–Gamonal, GWTC-3 TGR, Xie et al., Silva et al., Maselli et al. ×2, Perkins et al., LHAASO, Efstathiou–
  Chongchitnan, Sotiriou–Zhou, Will).

## Formal verification

`MolecularWDW.lean` and `MolecularWDW.v` have two new sections with the same theorem names in both files:
`TintCurvature` (16 theorems: Schur–Weyl dimension identities, tint thresholds, 40 Weyl copies, component count, odd
partner exchange, SU(4) dimension bookkeeping, ε–δ identity, Cauchy–Binet normalization at N_t = 4, anomaly counts) and
`GravityModels` (8 theorems: quadratic reduction, Stelle masses in the molecular basis and the Proposition 24 case,
positivity, f(R) vacuum and scalaron, pure-R² scale freedom, static vacuum of the Starobinsky-plus-scalar model).
`verify.sh` passes: 69 Lean theorems with standard axioms only; 61 Rocq theorems closed under the global context, and
the 6 real-number theorems use only the two axioms of Rocq's real-number library.

## Notebook

Regenerated from the LaTeX source, with every hard-coded number in the existing verification cells remapped through
the old and new `.aux` label tables. Twelve new verification groups. All 304 checks pass (42 symbolic, 122
numerical, 71 Lean, 69 Rocq), run time about 2.5 minutes with both proof assistants installed.

## Internal-consistency findings

1. **Kramers degeneracy needs tint-flat links.** The antiunitary of Proposition 11 maps U⊗V to U⊗V̄. With generic
   tint holonomies every degeneracy is lifted (checked for N_t = 2, 3, 4); Theorem 2(c) still applies with g_λ = 1.
   Table II and the Kramers multiplets refer to tint-flat links. Stated in Proposition 9(d).
2. **One object, three roles.** The timelike normal of Corollary 4(c), the uniform condensate of Proposition 17, and the
   time leg T of Proposition 5 are the same thing: the tint-neutral molecule. With generic tint holonomies the
   site-local order parameter is 1₂⊗1_{N_t} (checked).
3. **The two U(1)s.** The relative phase that Sec. IV D absorbs into the links is the U(1) of the tint group, and the
   balance N_/ = N_\ is neutrality under it; the global, spontaneously broken U(1) of the superfluid is the
   complementary molecule number. This is why one is gauge-like and the other is not.
4. **Corollary 1 simplified.** The pairwise sum becomes a single tint-invariant identity, Eq. (13).
5. **Proposition 4(b)** is the N_t = 2 case of the Ricci molecule, Proposition 6(a).
6. **Correction to an earlier conversational claim.** With right atoms in the fundamental, an SU(4)-invariant metric of
   ε type does exist at N_t = 4 (not invariant under the U(1) of U(4)). The conjugate convention is fixed by the mirror
   map and by the existence of a tint-neutral molecule; the text says exactly this.
7. **Proposition 19 with tint.** Eq. (42) generalizes with W_c = U_c⊗V_c to 2g(−J)^g Σ_c (Re tr W_c − 2N_t) (checked).
8. **Two independent arguments against channel (a) alone** now agree: Proposition 24 (tachyon) and Proposition 26
   (positivity).
9. **Precision of new statements.** The GW dispersion bound is quoted as 3 × 10⁻⁶⁵ at 1 kHz and below 10⁻⁶² up to
   10 kHz; the Starobinsky r range in Sec. X is the 0.003–0.005 of P6.
10. **Ancillary files.** Appendix B referred to `verify.sh`, a `Dockerfile`, and `verify.yml`, which were not in the
    repository; they are now included. `verify.sh` was run; the Dockerfile and workflow were not (no Docker here).

## Left for the author

- `references.bib`: the title of FarmerLarson2026 ("Coffee-Mug Solutions …") differs from the title of the EMRI
  manuscript ("Probing Modified f(R) Gravity with a Low-Mass Scalar Field …"); update if the paper was renamed.
- Sec. X notes that on the static branch Λ_eff = Λ/(1 + ξφ̄²), whereas the EMRI manuscript quotes Λ(1 + 2ξΦ₀²); the
  difference is O(10⁻⁴) and does not affect its predictions, but the expression should be re-derived there.
- PPN preferred-frame bounds are cited (Will 2014) without numbers, which could not be re-verified here.
- The research-methods and acknowledgments TODOs in the LaTeX are unchanged. (v7.1: the TODO comments and the empty
  acknowledgments section were removed; the research-methods paragraph still needs the author's confirmation.)
