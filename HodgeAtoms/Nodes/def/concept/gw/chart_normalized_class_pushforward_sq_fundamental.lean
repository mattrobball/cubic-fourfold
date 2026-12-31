module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.chart_normalized_class_pushforward_sq
public import HodgeAtoms.Nodes.«def».concept.gw.map_finsum_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology.Singular HodgeAtoms.IntegralKronecker
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pushforward of the finsum of unique chart-normalized fundamental classes reindexes along a
source-curve isomorphism, for an abstract family of smooth connected projective curves. -/
@[blueprint "chart_normalized_class_pushforward_sq_fundamental"]
theorem chartNormalizedClass_pushforward_sq_fundamental
    {C C' Y : Over (Spec (.of ℂ))}
    (f : C ⟶ Y) (f' : C' ⟶ Y) (eC : C ≅ C') (he : eC.hom ≫ f' = f)
    {I I' : Type*} (σ : I ≃ I')
    (D : I → Over (Spec (.of ℂ))) (D' : I' → Over (Spec (.of ℂ)))
    [∀ W, SmoothOfRelativeDimension 1 (D W).hom]
    [∀ W, IsProjective (D W).hom]
    [∀ W, ConnectedSpace (D W).left]
    [∀ W', SmoothOfRelativeDimension 1 (D' W').hom]
    [∀ W', IsProjective (D' W').hom]
    [∀ W', ConnectedSpace (D' W').left]
    (i : ∀ W, D W ⟶ C) (i' : ∀ W', D' W' ⟶ C')
    (hj : ∀ W, ∃ j : D W ≅ D' (σ W), j.hom ≫ i' (σ W) = i W ≫ eC.hom)
    (hfin : Function.HasFiniteSupport fun W : I =>
      integralHomologyMap 2 (complexAnalytification.map (i W))
        ((homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 (D W))))) :
    integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, integralHomologyMap 2 (complexAnalytification.map (i W))
          ((homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 (D W))))) =
      integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W', integralHomologyMap 2 (complexAnalytification.map (i' W'))
          ((homologyComparison (TopCat.of (ComplexPoint (D' W'))) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 (D' W'))))) := by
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
  let u (W : I) :=
    integralHomologyMap 2 (complexAnalytification.map (i W))
      ((homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
        (Classical.choose (integral_complex_fundamental_class 1 (D W))))
  let v (W' : I') :=
    integralHomologyMap 2 (complexAnalytification.map (i' W'))
      ((homologyComparison (TopCat.of (ComplexPoint (D' W'))) 2).symm
        (Classical.choose (integral_complex_fundamental_class 1 (D' W'))))
  let G := integralHomologyMap 2 (complexAnalytification.map eC.hom)
  have hpt : ∀ W : I, G (u W) = v (σ W) := by
    intro W
    obtain ⟨jO, hsq⟩ := hj W
    let z := (homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
      (Classical.choose (integral_complex_fundamental_class 1 (D W)))
    exact (comp (i W) eC.hom z).symm.trans
      (chartNormalizedClass_pushforward_sq (i W) (i' (σ W)) eC.hom jO hsq
        (Classical.choose (integral_complex_fundamental_class 1 (D W)))
        (Classical.choose_spec (integral_complex_fundamental_class 1 (D W))).1
        (Classical.choose (integral_complex_fundamental_class 1 (D' (σ W))))
        (Classical.choose_spec (integral_complex_fundamental_class 1 (D' (σ W)))).1)
  have hmain : G (∑ᶠ W, u W) = ∑ᶠ W', v W' :=
    map_finsum_equiv σ G (u := u) (v := v) hfin hpt
  have hcompf : ∀ z : IntegralSingularHomology 2 (complexAnalytification.obj C),
      integralHomologyMap 2 (complexAnalytification.map f) z =
        integralHomologyMap 2 (complexAnalytification.map f')
          (integralHomologyMap 2 (complexAnalytification.map eC.hom) z) := by
    intro z
    rw [← he]
    exact comp eC.hom f' z
  exact (hcompf (∑ᶠ W, u W)).trans
    (congrArg (integralHomologyMap 2 (complexAnalytification.map f')) hmain)

end HodgeAtoms
