# Ancillary material for "Newton's Constant as the Stiffness of a Spacetime Superfluid"

H. F. Farmer, Chicago State University (hfarmer@csu.edu)

## Files
| File | Purpose |
|---|---|
| `newtons_constant_stiffness_ancillary.ipynb` | Executed notebook. Reproduces every number and both figures of the Letter. Sections N0–N9 map onto the Letter as tabulated in its first cell. |
| `build_prl_notebook.py` | Script that generates the notebook from source. |
| `requirements.txt` | Python packages used. |
| `generated/prl_numbers.json` | Every number quoted in the Letter, as written by the notebook (N9). |
| `generated/fig1_data.csv`, `generated/fig2_data.csv` | Data behind Figs. 1 and 2. |

## Running
```
pip install -r requirements.txt
jupyter nbconvert --to notebook --execute --inplace newtons_constant_stiffness_ancillary.ipynb
```
* Runtime: about 4 minutes on one CPU core, including a one-time JIT compilation of about 1 minute.
* No network access or external data are needed. Random draws use fixed seeds.
* The notebook contains 21 assertions (`check(...)`). The final cell raises an error if any of them fails.
* Tested with Python 3.13, jax 0.12.1, numpy 2.5.3, sympy 1.14.0, matplotlib 3.x.

## Method in one paragraph
The Kogut–Susskind link action and the closure condition of the companion paper are implemented exactly. The links are written as power series in θ·θ that are holomorphic in the field components. Complex plane waves of arbitrary real lattice momentum are inserted into the Lagrangian of one unit cell, and multilinear vertices are obtained by nested forward-mode differentiation (JAX). The forward t-channel residue is computed in two parts: exchange of the three closure-physical modes, and the temporal-gauge gauge block (the Ω→0 limit gives the spin-Coulomb interaction). The residue is Richardson-extrapolated to Q→0. The code is validated by reproducing the companion paper's Eq. (13) and Prop. 17, and by recovering the known Coulomb and transverse channels of unconstrained lattice Yang–Mills theory.

## Notation
The dimensionless order-one coefficient in the connection mass, m_ω² = ζ g² M*², is written ζ (zeta) so that it is not confused with the speed of light. Newton's constant is then G = ζ g² / (8π m_ω²); in SI units, G = ζ g² ħc / (8π m_ω²).

## Relation to the companion paper
Conventions, and equation and proposition numbers cited as "companion", refer to H. F. Farmer, *Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions* (submitted to Phys. Rev. D), and its ancillary notebook.
