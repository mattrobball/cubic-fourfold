module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The partial derivative `∂/∂x_k` on a localization of `ℂ[x₀,…,x₅]`, as a dual-number lift

For a point `x` of `Proj ℂ[x₀,…,x₅]`, with homogeneous prime `p = x`, of `ℂ[x₀,…,x₅]` and a variable index `k`, the ring map
`f ↦ f + (∂f/∂x_k) ε` of `ℂ[x₀,…,x₅]` into the dual numbers over the localization `A_p` (the full, not degree-zero, localization)
extends uniquely (by the universal property of localization) to a ring map
`A_p → A_p[ε]`, `b/t ↦ b/t + ((t ∂b - b ∂t)/t²) ε`. Its `ε`-part is the quotient-rule
partial derivative on `A_p`.
-/

public section

noncomputable section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The quotient-rule extension of `∂/∂x_k` to `A_p`, packaged as the ring map
`A_p → A_p[ε]`, `z ↦ z + (∂z/∂x_k) ε`, obtained from the universal property of the
localization applied to `f ↦ f + (∂f/∂x_k) ε`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial"]
def localizationDualPartial
    (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) (k : Fin 6) :
    Localization x.asHomogeneousIdeal.toIdeal.primeCompl →+*
      TrivSqZeroExt (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :=
  let p := x.asHomogeneousIdeal.toIdeal
  haveI : p.IsPrime := x.isPrime
  let L := Localization p.primeCompl
  let ι : MvPolynomial (Fin 6) ℂ →+* L := algebraMap _ L
  letI : CommRing (TrivSqZeroExt L L) := TrivSqZeroExt.commRing
  let g : MvPolynomial (Fin 6) ℂ →+* TrivSqZeroExt L L :=
    { toFun := fun f => TrivSqZeroExt.inl (ι f) + TrivSqZeroExt.inr (ι (pderiv k f))
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [Derivation.leibniz, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  have hg : ∀ t : p.primeCompl, IsUnit (g t) := fun t => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [g, ι] using IsLocalization.map_units L t
  @IsLocalization.lift (MvPolynomial (Fin 6) ℂ) _ p.primeCompl L _ _ (TrivSqZeroExt L L) _ _ g hg

end
