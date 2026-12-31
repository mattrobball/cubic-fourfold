module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.fundamental_class_pushforward
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology.Singular HodgeAtoms.IntegralKronecker
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a commuting square `j.hom ≫ i' = i ≫ e` over `Spec ℂ`, where `j` is an isomorphism
of smooth connected projective curves, pushing a chart-normalized integral class along
`i` and then `e` agrees with pushing the corresponding chart-normalized class along `i'`. -/
@[blueprint "chart_normalized_class_pushforward_sq"]
theorem chartNormalizedClass_pushforward_sq
    {P Dd S T : Over (Spec (.of ℂ))}
    [SmoothOfRelativeDimension 1 P.hom]
    [IsProjective P.hom] [ConnectedSpace P.left]
    [SmoothOfRelativeDimension 1 Dd.hom]
    [IsProjective Dd.hom] [ConnectedSpace Dd.left]
    (i : P ⟶ S) (i' : Dd ⟶ T) (e : S ⟶ T)
    (j : P ≅ Dd) (hsq : j.hom ≫ i' = i ≫ e)
    (α : Homology ℤ (TopCat.of (ComplexPoint P)) 2)
    (hα : ∀ (x : ComplexPoint P) (φ : OpenPartialHomeomorph (ComplexPoint P) (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint P) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom α =
          chartLocalClass 1 φ x hx)
    (β : Homology ℤ (TopCat.of (ComplexPoint Dd)) 2)
    (hβ : ∀ (x : ComplexPoint Dd) (φ : OpenPartialHomeomorph (ComplexPoint Dd) (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint Dd) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom β =
          chartLocalClass 1 φ x hx) :
    integralHomologyMap 2 (complexAnalytification.map (i ≫ e))
        ((homologyComparison (TopCat.of (ComplexPoint P)) 2).symm α) =
      integralHomologyMap 2 (complexAnalytification.map i')
        ((homologyComparison (TopCat.of (ComplexPoint Dd)) 2).symm β) := by
  have comp : ∀ {A B T : Over (Spec (.of ℂ))} (a : A ⟶ B) (b : B ⟶ T)
      (z : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (complexAnalytification.obj A)),
      integralHomologyMap 2 (complexAnalytification.map (a ≫ b)) z =
        integralHomologyMap 2 (complexAnalytification.map b)
          (integralHomologyMap 2 (complexAnalytification.map a) z) := by
    intro A B T a b z
    rw [complexAnalytification.map_comp]
    simp only [integralHomologyMap_def, Functor.map_comp]
    rfl
  have transport : integralHomologyMap 2 (complexAnalytification.map j.hom)
        ((homologyComparison (TopCat.of (ComplexPoint P)) 2).symm α) =
      (homologyComparison (TopCat.of (ComplexPoint Dd)) 2).symm β := by
    haveI : Smooth P.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := P.hom)
    haveI : Smooth Dd.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := Dd.hom)
    haveI : AlgebraicGeometry.IsIntegral P.left := Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace P.hom
    haveI : AlgebraicGeometry.IsIntegral Dd.left := Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace Dd.hom
    let j' : P.left ≅ Dd.left := (Over.forget _).mapIso j
    let A : SmoothProjectiveComplexVariety :=
      { scheme := P.left
        structureMap := P.hom }
    let B : SmoothProjectiveComplexVariety :=
      { scheme := Dd.left
        structureMap := Dd.hom }
    have hpush := @fundamentalClass_pushforward_of_iso A B j' (Over.w j.hom) 1
      (inferInstanceAs (SmoothOfRelativeDimension 1 P.hom))
      (inferInstanceAs (SmoothOfRelativeDimension 1 Dd.hom))
    have hp := integral_complex_fundamental_class 1 P
    have hd := integral_complex_fundamental_class 1 Dd
    have h₁ := hp.unique hα (Classical.choose_spec hp.exists)
    have h₂ := hd.unique (Classical.choose_spec hd.exists) hβ
    apply (homologyComparison (TopCat.of (ComplexPoint Dd)) 2).injective
    have h₃ := (homologyComparison (TopCat.of (ComplexPoint P)) 2).apply_symm_apply α
    have h₄ := (homologyComparison (TopCat.of (ComplexPoint Dd)) 2).apply_symm_apply β
    refine (homologyComparison_naturality 2 (complexAnalytification.map j.hom) _).trans ?_
    exact (congrArg (homologyMap ℤ 2 (complexAnalytification.map j.hom)) (h₃.trans h₁)).trans
      (hpush.trans (h₂.trans h₄.symm))
  rw [← hsq,
    comp j.hom i' ((homologyComparison (TopCat.of (ComplexPoint P)) 2).symm α),
    transport]

end HodgeAtoms
