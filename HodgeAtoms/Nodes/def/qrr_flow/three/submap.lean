module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.subline_frames
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.line_frames_map
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.pull_relation
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped DirectSum
namespace HodgeAtoms
open Stack QRR

/-- The continuous projective map of a subline pulls the hyperplane class back
to the complexified exponential class of its dual. -/
theorem qrrFlowSublineMap (F : SmoothProjectiveComplexVariety)
    (Z : Over (Spec (.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    [CompactSpace (ComplexPoint Z)] (f : Z ⟶ F.over)
    (r : ℕ) (V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r)
    (atlas : TopologicalVectorBundleOnPointsAtlas F.over r V'.obj.obj)
    (L : InvertibleSheaf Z.left)
    (ι : L.obj ⟶ (Scheme.Modules.pullback f.left).obj V'.obj.obj)
    (hι : ∀ x : ComplexPoint Z, Mono ((Scheme.Modules.pullback x.left).map ι)) :
    let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
    let πTop : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ (Fin r → ℂ) W) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let ξ : OrdinaryCohomologyRing P ℂ :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 pK
    ∃ g : C(ComplexPoint Z, P),
      πTop.hom.comp g = Point.continuousMap f ∧
      ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L.dual))  := by
  intro W P πTop c1TautInt unliftK pK ξ
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let Λ := topologicalLineBundleOnPoints Z L.obj t
  let V := topologicalVectorBundleOnPoints F.over r V' atlas
  let u := Point.continuousMap f
  obtain ⟨v, hv, hv0, hcomp⟩ := qrrFlowSublineFrames Z F.over f r V' L ι hι atlas
  have hx1 : ∀ x : ComplexPoint Z, x ∈ Λ.baseSet (Λ.indexAt x) := fun x => Λ.mem_baseSet_at x
  have hx2 : ∀ x : ComplexPoint Z, u x ∈ V.baseSet (V.indexAt (u x)) := fun x => V.mem_baseSet_at (u x)
  let w : ComplexPoint Z → Fin r → ℂ := fun x => v (Λ.indexAt x) (V.indexAt (u x)) x
  have hw0 : ∀ x, w x ≠ 0 := fun x => hv0 _ _ x (hx1 x) (hx2 x)
  have hT := continuous_line_frames_totalMap _ _ (Fin r → ℂ) Λ V u v w hv fun i j x hi hj =>
    hcomp i (Λ.indexAt x) j (V.indexAt (u x)) x hi (hx1 x) hj (hx2 x)
  obtain ⟨g, hg, hc1⟩ := exists_projectiveBundle_map_of_line _ _ (Fin r → ℂ) Λ V u w hw0 hT
  have hpK := singularClass_change_unlift_pullback_int ℂ (TopCat.ofHom g) _ _ hc1
  refine ⟨g, hg, ?_⟩
  have hL : algebraicLineBundleComplexFirstChern Z L =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Z))).1).hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ)
          (TopCat.of (ComplexPoint Z))).1.2 2).hom
          (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ)))) := by
    refine (algebraicLineBundleComplexFirstChern_eq Z L).trans ?_
    exact singularCohomologyULiftEquiv_apply ℂ _ 2 _
  rw [algebraicLineBundleFirstChernClass_dual, complexIntegralClass_neg,
    complexIntegralClass_algebraicLineBundleFirstChernClass, neg_neg, hL]
  change (ordinaryCohomologyPullback ℂ (TopCat.ofHom g).hom).toLinearMap ξ = _
  rw [ordinaryCohomologyPullback_toLinearMap]
  let H (Y : TopCat.{0}) (n : ℕ) : Type :=
    Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  have hx : ξ = DirectSum.lof ℂ ℕ (H (TopCat.of P)) 2 pK := rfl
  rw [hx]
  rw [DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof ℂ ℕ (H (TopCat.of (ComplexPoint Z))) 2) hpK
end HodgeAtoms
