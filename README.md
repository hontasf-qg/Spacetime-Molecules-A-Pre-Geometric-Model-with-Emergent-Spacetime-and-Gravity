# Spacetime Molecules: Lorentzian Geometry and Massless Spin-2 Waves from Two Postulates on Fermionic Spinor Atoms

**Hontas F. Farmer** · Chicago State University · [hfarmer@csu.edu](mailto:hfarmer@csu.edu)

There is no ambient space. Spacetime is built from fermionic spinor atoms of two kinds: left-handed atoms, written `/`, and their right-handed mirror images, written `\`. A pair of atoms forms a bosonic molecule `X = /\`, and every such molecule is a null vector. The atoms also carry an internal label called **tint**, which is gauged by a local U(4). Starting from two postulates, the model produces the light cone, the metric, the tetrad, the connection, curvature, the Bianchi identities, and massless geometric spin-2 waves.

> This `main` branch holds the combined, postulates-first version. It replaces the earlier two-paper series (v7.x and the dynamics draft). The older versions are kept on their own branches and tags.

---

## The two postulates

1. **Atoms.** There is no ambient space. The degrees of freedom are fermionic two-component spinor atoms of two species, `/` and its mirror image `\`. They sit on abstract patches whose adjacency is purely combinatorial. Physical states are annihilated by a local Wheeler–DeWitt constraint, and the mirror map `/ ↔ \` maps the space of physical states to itself.
2. **Tint.** Each atom carries a tint label acted on by a local U(4). `/` atoms carry the fundamental representation and `\` atoms the conjugate one. Tint is a gauge label.

The paper also states four assumptions explicitly: standard quantum mechanics, a cell structure, closure of the links (provisional), and a few modeling choices. Every result is tagged by how it is established: proved, machine-checked, symbolic, numerical, a choice, or open.

## Abstract

We derive Lorentzian geometry and massless spin-2 waves from two postulates. (i) There is no ambient space: the degrees of freedom are fermionic two-component spinor "atoms" of two species, left-handed ($/$) and their right-handed mirror images ($\backslash$), on abstract patches with combinatorial adjacency, and physical states obey a local Wheeler–DeWitt constraint. (ii) Each atom carries an internal label, tint, gauged by a local $U(4)$. A pair $X=/\backslash$ is a bosonic molecule and a null vector, and the atoms fix the light cone at every patch, in every state, up to a conformal factor. Postulate (i) forces the constraint to be odd under the mirror map. For fixed $SU(2)$ links we solve it exactly: its solutions are molecular states and molecular condensates, and the zero-point energies of the two species cancel. The $U(1)$ factor of $U(4)$ forces the tetrad to enter as a pairing field, and Fermi statistics makes the smallest Weyl-curvature configuration an eight-atom molecule that requires at least four tints. Link holonomies reproduce the Cartan structure equations, and the second Bianchi identity follows from the cell structure alone. In the one-loop spectrum of the simplest symmetric Lagrangian the massless spin-2 modes are torsion waves. Requiring the links to close (be torsion free) fixes the connection from the tetrad and yields two massless geometric tensor modes on the light cone of the links; their effective action is the rotation-sector part of a curvature-squared action, with no Einstein term, so Newton's constant must still be induced. Positivity of the molecular energies selects $+\beta R^2$ among Lorentz-invariant quadratic actions. We state the conditions that observation places on the construction. The algebraic results are machine-checked in Rocq and Lean 4, and the calculations are reproduced in a companion notebook.

## Main results

- **Light cone first, scale second.** For any number of tints, $M^{ab}-T^aT^b=\Omega^2\eta^{ab}$ holds in every state, where $T$ is the tint-neutral molecule. Each patch therefore carries the Minkowski light cone plus a single conformal factor.
- **Curvature molecules.** Fermi statistics fixes the smallest configurations with the quantum numbers of curvature. The Ricci molecule has four atoms and needs at least two tints. The Weyl molecule has eight atoms and needs at least four. Its helicity-carrying half is a tint singlet only at exactly four tints.
- **An exactly solvable constraint.** Postulate 1 forces the constraint to be mirror odd. Its physical states are molecular states and condensates, the zero-point energies of the two species cancel, and the molecules are hard-core bosons.
- **Geometry from links.** The closure defect of transported edges is torsion, and plaquette holonomy is curvature. The second Bianchi identity is the statement $\partial\partial=0$ on the cell complex.
- **The tetrad must pair.** The U(1) factor of U(4) forbids hopping that mixes the two chiralities, so the tetrad must enter as a pairing (Cooper-channel) field.
- **Massless spin-2 waves.** Closure fixes the connection in closed form, $\theta_\mu=(e^{iq}-1)\,\hat z\times\delta\mathbf e_\mu/y$. On that connection the link action of every transverse-traceless wave is $K=(d^2/y^2)(d^2-\omega^2)|\delta e|^2$ with $d=2\sin(q/2)$. This is a massless geometric tensor mode that travels on the light cone of the links.
- **Open.** The Einstein term, and with it Newton's constant, still has to be induced. We conjecture that the same induced term would make closure a low-energy consequence instead of an assumption.

## The physical picture

A bond molecule pairs a `/` atom on one patch with a `\` atom on the next, and it plays the role of an edge vector of the geometry. A **gravitational wave is a traveling ripple in how neighboring atoms are paired across their bonds**:

- For the plus polarization, bonds along one direction pair a little more strongly while bonds along the perpendicular direction pair a little less, and half a period later the roles reverse.
- The cross polarization does the same along the diagonals.

The links follow the pairings because closure makes them the Levi-Civita connection of the edges.

Seen from far away, the network is a molecular superfluid whose order parameter is the tetrad. Without closure it carries spin waves but has no rigidity of shape. With closure its shape becomes dynamical, and its shape waves are the graviton candidates. The analogy is water waves: closure plays the role of incompressibility, and the Einstein term, which is not yet derived, plays the role of the restoring force.

## How observation can test it

Each of the following would rule out a specific part of the construction:

- a speed difference between gravitational waves and light, or between the two tensor polarizations, that survives at long wavelengths;
- a third (scalar) gravitational-wave polarization at detector frequencies;
- a scalaron range above about $10^{-4}$ m;
- long-range tint forces, which would add extra radiation at the level of $\Delta N_{\rm eff}\approx0.85$ if the tint bosons were massless;
- if the $R^2$ term is the inflaton, a tensor-to-scalar ratio outside $r\simeq0.003$–$0.005$.

## Repository contents

| Path | Contents |
|---|---|
| `molecular_spacetime.tex`, `references.bib` | The paper (REVTeX 4.2, 15 pages). Compile with pdflatex → bibtex → pdflatex → pdflatex. |
| `fig_overview.pdf`, `fig_tensor_dispersion.pdf` | Figures, regenerated by `anc/make_figures.py`. |
| `anc/spacetime_molecules_companion.ipynb` | Companion notebook with the same section and proposition numbering as the paper. It runs 77 checks: symbolic, numerical, and both proof-assistant builds. |
| `anc/spacetime_molecules_II_companion.ipynb` | Dynamics notebook: the one-loop spectra of Sec. VII. |
| `anc/MolecularSpacetime.v` | Rocq formalization (Coq ≥ 8.18, standard library only). It has 83 audited theorems: 75 use no axioms, and 8 real-number identities use only Rocq's real-library axioms. |
| `anc/MolecularSpacetime.lean` | Lean 4 formalization (core only, Lean ≥ 4.22) with the same 83 theorem names. |
| `anc/verify.sh`, `anc/Dockerfile`, `.github/workflows/verify.yml` | Compile both formal files and check their axiom reports. |

### Reproducing the checks

```bash
cd anc
./verify.sh                    # compiles the Rocq and Lean files and audits their axioms
RUN_NOTEBOOK=1 ./verify.sh     # also runs the companion notebook (about 5 min)
# or, in a container:
docker build -t spacetime-molecules . && docker run --rm -v "$PWD":/work -w /work spacetime-molecules ./verify.sh
```

## Relation to earlier work

Several of the ingredients have antecedents:

- composite tetrads (Akama, Wetterich, Diakonov, Volovik);
- superfluid-vacuum and analog models;
- spin networks and loop quantum gravity;
- causal sets and causal dynamical triangulations;
- lattice models with emergent helicity-2 modes (Gu–Wen, Xu).

What is specific to this model is how they combine:

- two chiral fermionic species whose composite is forced to be null;
- a mirror-antisymmetric Wheeler–DeWitt constraint that is solved exactly;
- a tint gauge symmetry that fixes the channel in which the tetrad enters and ties Weyl curvature to four tints;
- massless geometric tensor modes that follow from the closure of the links.

## Research methods

The physical model, the two postulates, the tint property, and the questions pursued are the author's. The derivations, the numerical computations, the formalizations, and the LaTeX preparation were carried out with the assistance of an AI system (Anthropic's Claude). Intermediate results were also reviewed with a second AI system (OpenAI's ChatGPT). The author reviewed the derivations, code, and text and takes full responsibility for the content.

## Citation

```bibtex
@unpublished{Farmer2026SpacetimeMolecules,
  author = {Farmer, Hontas F.},
  title  = {Spacetime Molecules: Lorentzian Geometry and Massless Spin-2 Waves from Two Postulates on Fermionic Spinor Atoms},
  year   = {2026},
  note   = {Submitted to Phys. Rev. D}
}
```
