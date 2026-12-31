module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

/-!
# The projective zero-locus space of a cubic form

The projective zero set of a nonzero homogeneous cubic `F` in six variables, as a subspace of
complex projective 5-space `P^5(C)`: the projective points `p` at which `F` vanishes, with the
subspace topology of the quotient topology on `P^5(C) = (C^6 \ {0}) / C^*`.

This is the projective presentation `T_F` of the complex points of the cubic fourfold; it is a
subspace of `P^5(C)`, not the complex-point space of a scheme. Its identification with the
complex points of the cubic scheme `X = Proj(C[x_0,...,x_5]/(F))` (with the analytic topology,
the value of the analytification functor at `X`, which is what
`HodgeAtoms.cubicFourfoldComplexPointSpace` denotes) is a separate statement.
-/

@[expose] public section

/-- The projective zero-locus space of a nonzero homogeneous cubic `F`: the points of `P^5(C)`
at which `F` vanishes (at every nonzero vector representing the point), with the subspace
topology of the quotient topology of `P^5(C)`.

The locus is `TauCeti.complexProjectiveZeroLocus` for the singleton equation family
`fun _ : Fin 1 => F`; by homogeneity (`hhom`) membership is vanishing at any nonzero
representative (`TauCeti.complexProjectiveZeroLocus_mk_iff`).

This is the projective zero set `T_F`; the complex points `X(C)` of the cubic scheme, with the
analytic topology, are the value `HodgeAtoms.cubicFourfoldComplexPointSpace` of the
analytification functor, homeomorphic to it. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus"]
noncomputable def HodgeAtoms.cubicFourfoldComplexPoints
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    TopCat :=
  letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  let X := ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
  TopCat.of X
