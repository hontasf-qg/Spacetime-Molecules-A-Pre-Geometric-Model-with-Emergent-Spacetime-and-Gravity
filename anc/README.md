# Ancillary files

*Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions* (H. F. Farmer)

Also available at https://github.com/hontasf-qg/Spacetime-Molecules-A-Pre-Geometric-Model-with-Emergent-Spacetime-and-Gravity

| File | Contents |
|---|---|
| `spacetime_molecules_companion.ipynb` | Companion notebook, section by section with the paper's numbering. Each result is followed by its checks; the last cell lists all of them. The Lean build is reported as SKIP when Lean is not installed. Runtime about 5 min (`RUN_FULL = True`). |
| `spacetime_molecules_dynamics.ipynb` | Dynamics notebook: the one-loop spectra of Sec. VII (Results 1-3, Table IV, Fig. 2 data). Self-contained, about 10 min. |
| `MolecularSpacetime.v` | Rocq formalization (Coq 8.18, standard library). 88 audited theorems: 80 closed under the global context, 8 real-number identities using only the axioms of Rocq's real-number library. |
| `MolecularSpacetime.lean` | Lean 4 formalization (core only, Lean >= 4.22), with the same 88 theorem names. |
| `verify.sh` | Compiles both files and checks their axiom reports; `RUN_NOTEBOOK=1 ./verify.sh` also runs both notebooks. |
| `Dockerfile`, `verify.yml` | Container and GitHub Actions workflow that run `verify.sh`. |
| `make_figures.py` | Regenerates Figs. 1 and 2. |
| `requirements.txt` | Python packages for the notebook. |

Independence hypotheses in both formalizations are stated over coefficients in {-1, 0, 1} or {0, 1}, the form the proofs use; `sign_indep_witness` and `joint_indep_witness` show that they are satisfiable.
