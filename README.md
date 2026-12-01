# Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions

**Hontas F. Farmer** · Chicago State University · [hfarmer@csu.edu](mailto:hfarmer@csu.edu) · ORCID [0000-0003-1510-7786](https://orcid.org/0000-0003-1510-7786)

There is no ambient space. Spacetime is built from fermionic spinor atoms of two kinds: left-handed atoms, written `/`, and their right-handed mirror images, written `\`. A pair of atoms forms a bosonic molecule `X = /\`, and every such molecule is a light ray. The atoms also carry an internal label, **tint**, gauged by a local U(4). Phase-coherent condensates of molecules are exact solutions of the model's Wheeler–DeWitt constraint, so at long wavelengths the network is a molecular superfluid. When the links between patches close, the superfluid carries massless tensor waves of the geometry: **a gravitational wave is a traveling wave in how neighboring atoms pair.**

> The `main` branch holds the current, single-paper version. It replaces the earlier two-paper series, which is kept on its own branches and tags.

## The two postulates

1. **Atoms.** There is no ambient space. The degrees of freedom are fermionic two-component spinor atoms of two species, `/` and its mirror image `\`, on abstract patches whose adjacency is purely combinatorial. Physical states are annihilated by a local Wheeler–DeWitt constraint, and the mirror map `/ ↔ \` maps the space of physical states to itself.
2. **Tint.** Each atom carries a tint label acted on by a local U(4); `/` atoms carry the fundamental representation and `\` atoms the conjugate. Tint is a gauge label.

The paper also states four assumptions: standard quantum mechanics, a cell structure, closure of the links (provisional), and a few modeling choices. Every result is tagged by how it is established: proved in the text, machine-checked (Rocq, Lean), computer algebra, numerics, a choice, or open.

## Abstract

We construct a pre-geometric model in which Lorentzian geometry and massless gravitational waves emerge from fermionic spinor atoms. It makes testable low-energy predictions. The model rests on two postulates and stated assumptions: (i) there is no ambient space; left-handed atoms (`/`) and their right-handed mirror images (`\`) sit on abstract patches, and physical states obey a local Wheeler–DeWitt constraint; (ii) each atom carries a label, tint, gauged by a local U(4). A molecule X = /\ is a null vector, and the atoms fix the light cone at every patch up to a conformal factor that measures how strongly they pair. Postulate (i) forces a mirror-odd constraint; for fixed SU(2) links we solve it exactly: the solutions are molecular states and phase-coherent molecular condensates, a molecular superfluid, and the zero-point energies of the two species cancel. The U(1) of U(4) forces the tetrad to enter as a pairing field, and Fermi statistics makes the smallest Weyl-curvature configuration an eight-atom molecule needing four tints. Link holonomies give the Cartan equations and the second Bianchi identity. Without further input the massless spin-2 modes are torsion waves. Requiring the links to close fixes the connection from the tetrad in closed form and yields massless tensor modes of the geometry: a gravitational wave is a traveling wave in how neighboring atoms pair. Their action is curvature squared with no Einstein term, so Newton's constant must be induced; the links also carry a helicity-0 breathing mode. The predictions are tensor waves on one light cone shared by all link excitations (consistent with GW170817), lattice dispersion with no polarization dependence at long wavelengths, and a breathing polarization unless the atoms gap it; an induced R² term would add a Yukawa force of strength 1/3. The algebra is machine-checked in Rocq and Lean 4.

## Main results

- **Light cone first, scale second.** For any number of tints, M^ab − T^a T^b = Ω² η^ab holds in every state, with T the tint-neutral molecule. Each patch carries the Minkowski light cone and one conformal factor Ω², nondegenerate when Ω² > 0. For fermionic atoms the operator determinant of a molecule equals the spin-singlet pair term, the operator form of Ω².
- **An exactly solvable constraint.** Postulate 1 forces the constraint to be mirror odd. Its physical states are molecular states and phase-coherent condensates; the zero-point energies of the two species cancel, and molecules are hard-core bosons.
- **Curvature molecules.** Fermi statistics makes the smallest Ricci configuration a four-atom molecule (at least two tints) and the smallest Weyl configuration an eight-atom molecule (at least four tints).
- **Geometry from links.** Closure defects of transported edges are torsion and plaquette holonomies are curvature; the second Bianchi identity is ∂∂ = 0 on the cell complex.
- **The tetrad must pair.** The U(1) factor of U(4) forbids chirality-mixing hopping, so the tetrad enters as a pairing (Cooper-channel) field.
- **Massless tensor modes.** Closure fixes the connection in closed form, θ_μ = (e^{iq} − 1) ẑ × δe_μ / y. On it the link action of every transverse-traceless wave is K = (d²/y²)(d² − ω²)|δe|² with d = 2 sin(q/2): a massless tensor mode of the geometry on the light cone of the links, with a curvature-squared action and no Einstein term.
- **Beyond one loop.** The closure-constrained links carry three massless modes per momentum: the two tensor polarizations and a helicity-0 breathing mode. At the next loop order uniform strain stays an exact flat direction, and a mode on the link light cone cannot decay into two link modes. The remaining two-loop contribution runs through displacement modes whose dynamics comes only from the atoms.
- **Compatible with several low-energy theories.** The network does not pick one theory of gravity. General relativity, Starobinsky R + R²/6M², and scalar–tensor theories with a heavy or screened scalar remain allowed; pure R² and a Riemann-squared-only action are excluded.

## The physical picture

A bond molecule pairs a `/` atom on one patch with a `\` atom on the next and plays the role of an edge vector of the geometry. For the plus polarization of a gravitational wave, bonds along one direction pair a little more strongly while bonds along the perpendicular direction pair a little less; half a period later the roles reverse. The cross polarization does the same along the diagonals. The links follow the pairings because closure makes them the Levi-Civita connection of the edges.

At long wavelengths the network is a molecular superfluid whose order parameter is the tetrad, as in the B phase of helium-3. Without closure it carries spin waves but has no rigidity of shape. With closure its shape becomes dynamical, and its shape waves are the graviton candidates. In the water-wave analogy, closure plays the role of incompressibility, and the Einstein term, not yet derived, plays the role of the restoring force.

## Predictions and observational tests

**Predictions of the model**

- Gravitational waves share one light cone with every excitation that propagates on links (GW170817: |Δv/c| ≲ 10⁻¹⁵).
- Link dispersion ω = (2c/a) sin(ka/2), so v_g = c[1 − (ka)²/8 + …], with no polarization dependence at long wavelengths.
- Two tensor polarizations, plus a helicity-0 breathing polarization unless the atoms gap it.

**Conditions the model must meet**

- At lattice momenta the tensor weight of both polarizations is spread over continuum lines within a few percent of the light cone; that spread must vanish at long wavelengths.
- Tint must not be a long-range force (otherwise ΔN_eff ≈ 0.85).

**Inherited from R + βR², if that action is induced**

- A Yukawa correction of strength 1/3 with range below about 8 × 10⁻⁵ m.
- If R² drives inflation, r ≈ 0.003–0.005; the corresponding n_s is in tension with current CMB + DESI data.

## Repository contents

| Path | Contents |
|---|---|
| `paper/molecular_spacetime.tex`, `paper/references.bib` | The paper (REVTeX 4.2). Compile with pdflatex → bibtex → pdflatex → pdflatex. |
| `paper/molecular_spacetime.pdf` | Compiled paper. |
| `paper/fig_overview.pdf`, `paper/fig_tensor_dispersion.pdf` | Figures, regenerated by `anc/make_figures.py`. |
| `anc/spacetime_molecules_companion.ipynb` | Companion notebook with the paper's section, proposition, and equation numbering: symbolic, numerical, and proof-assistant checks. |
| `anc/spacetime_molecules_dynamics.ipynb` | Dynamics notebook: the one-loop spectra of Sec. VII (saddle, coupled spectrum, closure-constrained tensor modes, Table IV), with its own checks. |
| `anc/MolecularSpacetime.v` | Rocq formalization (Coq ≥ 8.18, standard library only): 88 audited theorems, 80 closed under the global context, 8 real-number identities using only Rocq's real-library axioms. |
| `anc/MolecularSpacetime.lean` | Lean 4 formalization (core only, Lean ≥ 4.22) with the same 88 theorem names. |
| `anc/verify.sh`, `anc/Dockerfile`, `.github/workflows/verify.yml` | Compile both formal files and audit their axioms. |

### Reproducing the checks

```bash
cd anc
./verify.sh                    # compiles the Rocq and Lean files and audits their axioms
RUN_NOTEBOOK=1 ./verify.sh     # also runs both notebooks (about 15 min)
# or in a container:
docker build -t spacetime-molecules . && docker run --rm -v "$PWD":/work -w /work spacetime-molecules ./verify.sh
```

## Relation to earlier work

Several ingredients have antecedents: composite tetrads (Akama, Wetterich, Diakonov, Volovik), superfluid-vacuum and analog models, spin networks and loop quantum gravity, causal sets and causal dynamical triangulations, and lattice models with emergent helicity-2 modes (Gu–Wen, Xu). What is specific here is the combination: two chiral fermionic species whose composite is forced to be null; a mirror-antisymmetric Wheeler–DeWitt constraint solved exactly, with molecular condensates as its solutions; a tint gauge symmetry that fixes the channel in which the tetrad enters and ties Weyl curvature to four tints; and massless tensor modes of the geometry that follow from the closure of the links.

## Acknowledgments

The author used Claude Opus 5.5 (Anthropic) to assist with derivations, numerical code, the formalizations, and manuscript preparation, and ChatGPT (OpenAI) to review intermediate results. The author checked the derivations, code, and text and takes full responsibility for the content.

## Citation

See `CITATION.cff`, or:

```bibtex
@unpublished{Farmer2026SpacetimeMolecules,
  author = {Farmer, Hontas F.},
  title  = {Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions},
  year   = {2026},
  url    = {https://github.com/hontasf-qg/Spacetime-Molecules-A-Pre-Geometric-Model-with-Emergent-Spacetime-and-Gravity}
}
```
