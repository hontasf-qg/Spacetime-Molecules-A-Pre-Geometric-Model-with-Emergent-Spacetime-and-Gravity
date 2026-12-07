# Spacetime Molecules and the Superfluid Continuum

**Gravitation and Observational Predictions**

H. F. Farmer, Department of Chemistry, Physics and Engineering, Chicago State University
([hfarmer@csu.edu](mailto:hfarmer@csu.edu), ORCID [0000-0003-1510-7786](https://orcid.org/0000-0003-1510-7786))

This repository holds the manuscript (prepared for *Foundations of Physics*), its bibliography, and one Jupyter notebook that recomputes
every number, draws every figure, and compiles the formal proofs behind the paper.

---

## The idea in plain language

### What is space made of?

General relativity tells us how space and time bend in response to matter. It does not tell us what space and time *are*. Two simple questions
make the gap obvious:

- When LIGO detects a gravitational wave, **what is it a wave of?** A sound wave is a wave of air molecules. What plays the role of the molecules?
- **Why is gravity so weak?** Newton's constant *G* has the value it has, but nothing in general relativity explains it.

This project explores a model in which both questions have definite answers.

### The ingredients

The model starts with two kinds of tiny objects, which we call **spacetime atoms**, or **Sp-atoms** for short. They have nothing to do with chemical atoms: they are
constituents of spacetime itself, not of matter in spacetime. Each is a spinor,
the kind of mathematical object that describes a spinning electron, and they come in two mirror-image versions: left-handed Sp-atoms, written `/`,
and right-handed Sp-atoms, written `\`.

The Sp-atoms sit on **patches**. Patches are linked to their neighbors like the points of a network, but the network does not sit *in* anything.
There is no background space. A patch is just a label, and "neighbor" is just a list of connections. Each Sp-atom also carries an internal label
called **tint**, with four possible values.

### A pair of Sp-atoms makes a spacetime molecule, and the light cone is already there

Put one `/` together with one `\` and you get a **spacetime molecule**, or **Sp-molecule**, written `X = /\`. Mathematically, every such Sp-molecule is what
physicists call a *null* vector: it sits exactly on the light cone, the boundary between what can and cannot be reached without going faster
than light.

So the light cone is not put in by hand. It arises already at the scale of a single spacetime molecule, before there is any notion of space or
distance, and every patch carries one automatically.

What a single patch *cannot* have is a shape. It carries one number, which measures how strongly its Sp-atoms pair up. Shape, curvature and
gravitational waves have to live in how patches connect to each other.

### Spacetime is a superfluid

The Sp-atoms obey a single timeless rule, a Wheeler–DeWitt constraint. That is the natural kind of rule for a theory of the whole universe,
where there is no outside clock. Because left and right Sp-atoms are mirror images, the rule takes a special form, and it can be solved exactly.

The allowed states are made of pairs: an unpaired Sp-atom is not allowed. Among them are states in which an enormous number of pairs move together
in lockstep. Physicists call such a state a **superfluid**. It is the same kind of state that makes superconductors carry current without
resistance and lets ultracold gases flow without friction. In this model, spacetime itself is that superfluid.

### A gravitational wave is a ripple in how Sp-atoms pair

In a pond, a wave is not water rushing across the pond. It is a pattern in how the water molecules move together.

Here, each **edge** between neighboring patches is a bond Sp-molecule: a `/` on one patch paired with a `\` on the next. A gravitational wave is a
ripple in how strongly those pairs bind. Bonds pointing one way pair a little more strongly while bonds at right angles pair a little less, then
the two swap. The pattern travels at the speed of light, and the mirrors of a gravitational-wave detector ride it.

Two conditions make this work:

- **The edges must fit together.** Going around any small loop of edges must bring you back where you started. This plays the role that
  incompressibility plays for water waves: it forces neighboring patches to move together, so the ripple is a wave of *shape* and not random
  jostling. (In the paper this "closure" condition is an assumption, and we state when we expect it to follow from the dynamics.)
- **The Sp-atoms must not absorb the wave.** The same mirror symmetry that shapes the rule guarantees this exactly.

### Why gravity is weak

On their own, these waves push on *spin*, not on mass and energy. A polarized wave carries a unit of "twist", and whether two waves attract or repel
depends on their relative handedness. That would be a strong spin force with no Newton's constant in it at all.

The superfluid fixes this. Its stiffness, its resistance to bending, screens the spin force within roughly one patch and leaves behind the
familiar attraction between all forms of energy. This works the way a superconductor screens magnetic fields.

How stiff is the superfluid? **A black hole tells us.**

- In this picture a black hole is a region where the network is packed toward the center, not destroyed. Its horizon is a surface that cuts
  through bond Sp-molecules, leaving one Sp-atom of each cut pair on each side.
- Those cut pairs are **entangled** across the horizon. Because the superfluid state is known exactly, that entanglement can be computed with
  no adjustable parameter: **4.43 units of entropy per patch area**.
- Bekenstein and Hawking showed that a black hole's entropy is its horizon area divided by 4*G* (in natural units). Setting the two equal fixes
  *G* in terms of the patch size *a*: **G = c³a² / (17.7 ħ)**.

Read with the measured value of *G*, this says **one patch of space is about 4.2 Planck lengths across**, about 7 × 10⁻³⁵ m.

The deeper message: the strength of gravity is set by how much spacetime is entangled across a surface. The more entanglement per unit area,
the weaker gravity is. Spacetime turns out to carry about one entangled spinor pair per bond, and that is what sets the value of *G* in units of
the patch size. On this reading, Newton's constant is not a coupling in the basic rules. It is a property of the state that spacetime is in.

### What the model predicts

- **All signals carried by the network's links travel on one light cone.**
- **A third polarization.** Besides the two familiar ones there is a "breathing" mode, in which space swells and shrinks equally in the
  directions across the wave.
- **Direction-dependent speed shifts.** If the network is slightly disordered, the speed of gravitational waves shifts by an amount that depends
  on their direction and polarization. Gravitational-wave events seen together with light, from different parts of the sky, can test this.
- **Echoes.** If the superfluid melts just outside a horizon, black-hole mergers would be followed by echoes about a quarter of a second
  later for a merger like the first one LIGO saw, and about an hour later for the heavy sources LISA will see.

### What is not settled

The paper collects its open problems in one place (Sec. 11.2).

- **Coupling matter to a vacuum with a rest frame.** A superfluid has a rest frame. That alone contradicts nothing: the universe already has
  one, the frame in which the cosmic microwave background looks the same in every direction. What matters is whether anything can *detect* it.
  The vacuum side of the model passes every current test. The open problem is matter: when ordinary matter, such as electrons and light,
  is coupled to the network in the simplest way, quantum effects make light travel at a speed that differs from gravity's by about 5 parts in
  10,000. Observations rule that out by more than eleven orders of magnitude. So matter has to be built into the model differently. The paper
  states this as a condition any matter sector must meet and lists three possible routes, one of them being to treat time on the same
  footing as space at the level of the Sp-molecules.
- **Thermality of the horizon.** Reading entanglement entropy as a black hole's thermodynamic entropy assumes the condensate looks thermal to an
  observer hovering outside the horizon. That is a definite calculation that has not yet been done.
- **Other assumptions.** The closure condition above is assumed, not yet derived. The four tints are a choice supported by, but not derived
  from, the model. The gauge bosons of tint, which we call tieons (by analogy with gluons), must not act at long range, or they would conflict with
  cosmology. Tieons are not photons: "photon" here always means the particle of light.

The model does not single out general relativity at the smallest scales. Which theory of gravity holds at accessible curvatures (general
relativity, or one of its curvature-squared extensions such as Starobinsky's) is left to observation.

---

## Main results

| Result | Section | Status |
|---|---|---|
| A `/\` spacetime molecule is a null vector: the null cone arises at the scale of one Sp-molecule, and every patch carries the Minkowski light cone, for any number of tints | 3 | proved; machine-checked |
| Within local quadratic constraints, mirror symmetry forces the constraint to be mirror odd | 4.1 | proved; machine-checked |
| The constraint is solved exactly; its physical states are molecular states and BCS-type condensates | 4.2–4.3 | proved; counts machine-checked |
| Link holonomies give curvature and closure defects give torsion; the Bianchi identity holds in group form | 5.1 | proved; machine-checked |
| With no intrinsic scale, curvature-squared actions are the natural continuum target | 5.2 | proved; machine-checked |
| The tetrad must enter as a pairing (Cooper-channel) field | 5.3 | proved; machine-checked |
| With closure: two massless tensor modes plus a breathing mode on the link light cone | 6.2 | proved, and numerical at one loop |
| Mirror response theorem: the Sp-atoms do not damp these waves | 6.3 | proved, and numerical |
| Bare gravitons carry spin charge; the forward residue changes sign with relative helicity | 7.1 | numerical (tree level) |
| Horizon entanglement entropy S = 4.43 A/a², with no adjustable parameter | 8.2 | numerical (exact condensate) |
| G = c³a²/(17.7 ħ), ℓ_P = 0.238 a, a ≈ 4.2 ℓ_P | 8.3 | follows from the line above via Bekenstein–Hawking |
| The Sp-atoms induce no Einstein term at one loop | 8.4 | numerical |
| One-loop matter coupling with continuous time gives a preferred-frame term of about 5 × 10⁻⁴ | 11.2 | numerical; stated as an open condition |

---

## Repository contents

| Path | What it is |
|---|---|
| `main.tex` | the manuscript (Springer Nature `sn-jnl` class, numbered Math & Physical Sciences reference style) |
| `references.bib` | bibliography; only works cited in the paper |
| `Fig1.pdf` … `Fig5.pdf` | the figures, written by the notebook (the journal template wants them beside `main.tex`, not in a subfolder) |
| `spacetime_molecules_notebook.ipynb` | Online Resource 1: the single companion notebook, stored with the outputs of the publication run |
| `LICENSE` | MIT License |
| `archive/` | earlier versions: the PRD-format manuscript and its companion notebook, and the follow-up letter on entropy and *G*, now merged into the paper |

The notebook's sections carry the numbers of the paper's sections. For example, notebook §8.2 is the computation behind Sec. 8.2 of the paper.

---

## Reproducing the results

### Requirements

- Python ≥ 3.10 with `numpy`, `scipy`, `sympy`, `matplotlib`, `mpmath`, `jax`, plus `nbformat`/`nbclient` (or Jupyter) to execute the notebook.
- Optional, for the formal proofs (notebook §10): Lean 4.22.0 (core library only) and Coq 8.18.0 (standard library only). Put `lean` and `coqc`
  on your `PATH`, or set `SM_LEAN=/path/to/lean`. If a tool is missing, its checks are recorded as `NOTRUN` and everything else still runs.

The publication run used Python 3.13.18, NumPy 2.5.3, SciPy 1.18.1, SymPy 1.14.0, Matplotlib 3.11.2, mpmath 1.3.0, JAX 0.12.1, Lean 4.22.0 and
Coq 8.18.0.

### Run

```bash
pip install numpy scipy sympy matplotlib mpmath jax nbformat nbclient ipykernel
SM_MODE=FULL jupyter nbconvert --to notebook --execute --inplace \
    --ExecutePreprocessor.timeout=7200 spacetime_molecules_notebook.ipynb
```

- `SM_MODE=FULL` is the publication run: about 20–30 minutes on one core. `SM_MODE=FAST` shrinks the lattices for a quick smoke test; do not
  quote its numbers.
- `SM_OUT=/some/dir` sends the outputs elsewhere (default: the working directory).
- No network access or external data is used, and all random seeds are fixed.

### Outputs

- `Fig1.pdf` … `Fig5.pdf`: the paper's figures.
- `generated/summary.json`, `generated/numbers.json`, `generated/tab_checks.tex`: every check, with its outcome, and every number quoted in the paper.
- `formal/`: the Lean and Rocq sources, compiled.

Every statement used in the paper is recorded as a check with a type: exact, symbolic, numerical, regression, independent reproduction, formal,
or argument. Regression checks are built to *fail* on overbroad versions of the claims. **In the publication run all 180 checks pass.**

### Building the paper

Download the Springer Nature LaTeX template and put `sn-jnl.cls` and `sn-mathphys-num.bst` next to `main.tex` (or start from the Springer Nature
template on Overleaf and upload these files). Then:

```bash
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

---

## Formal verification

The exact algebraic statements are machine-checked in two proof assistants with independent kernels:

- **One library of 88 theorems**, with the same names in Lean 4 and Rocq (Coq).
- **A second pair of files with 11 theorems in each language.** It covers the kernel counts, bounded nonresonance, the mirror lemma, the operator
  identity for a single Sp-atom, the group-valued Bianchi identity in an arbitrary group, and the dispersion algebra of the induced Einstein term.

All Lean theorems use at most the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Rocq, all 11 theorems of the second pair and
80 of the 88 are closed under the global context; the rest use only axioms of the real-number library.

A proof assistant certifies that a formal statement follows from its definitions, not that it says what the paper says. The notebook maps each
formal theorem to the statement it supports. Spectra, entropies and continuum limits are numerical, not formal.

---

## How this work was done

The author began this work with pen and paper, and then stylus and tablet, developing the proposal that spacetime can be modeled as built from
spacetime atoms (Sp-atoms) `/` and `\` that pair into spacetime molecules (Sp-molecules) `X = /\`, and working out their basic algebra and calculus
into a well-posed research question. ChatGPT Pro (OpenAI) and Claude Opus 5.5 and Claude Fable 5.2 (Anthropic) were then used to assist with drafting
the text, literature research, numerical calculations, and the formalization of proofs in Lean and Rocq. The author guided every step, checked every
word of the text by hand, verified that the formal proofs compile and that the companion notebook reproduces the results, and takes full
responsibility for every part of this work.

---

## Citing

```bibtex
@misc{Farmer2026SpacetimeMolecules,
  author       = {Farmer, Hontas F.},
  title        = {Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions},
  year         = {2026},
  note         = {Manuscript prepared for Foundations of Physics},
  howpublished = {\url{https://github.com/hontasf-qg/Spacetime-Molecules-A-Pre-Geometric-Model-with-Emergent-Spacetime-and-Gravity}}
}
```

## License

MIT License. See [`LICENSE`](LICENSE).
