module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

open QRR

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The rational family `fam d m`, the coefficients of `Q^d x^m`, is a point
`J_Y(t) = z + t(z) + ∑ (Q^d / m!) ⟨t(-ψ), …, t(-ψ), b_i / (z - ψ)⟩ b^i` of the equivariant
Givental cone of `Y`, with `t ∈ H_T^*(Y)[z][[Q, x]]` zero at `Q = x = 0`: the expansions of its
members at `z = ∞` are the coefficients of `J_Y(t)`, computed with the equivariant descendant
integrals of `Y`. -/
@[blueprint "is_equivariant_big_j_point"]
def IsEquivariantBigJPoint (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (A : InvertibleSheaf Y.over.left) {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) : Prop :=
  let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  ∃ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) M) (deg : Fin N → ℕ) (bd : Fin N → M)
    (corr : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom → (Fin m → Fin N) →
      (Fin m → ℕ) → Polynomial ℂ)
    (a : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) → ℤ → M),
    (∀ i k, k ≠ deg i → (b i) k = 0) ∧
    (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
      (if i = j then 1 else 0)) ∧
    (∀ m d, (d ≠ 0 ∨ 3 ≤ m) → ∀ i k,
      IsGeometricBorelDescendantValue Y m d (fun l => b (i l)) k (corr m d i k)) ∧
    (∀ d m, BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ (fam d m) (a d m)) ∧
    IsBigJStageFamily (novikovDegree Y) (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
      b deg bd 1 corr a

end HodgeAtoms
