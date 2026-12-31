module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Comma.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.lift_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
private theorem quotientSlice_lift_point {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] [Smooth A.hom]
    {D : Type*} [Category* D] (P : D ⥤ (quotientSlice A C).CoGrothendieck) [P.Full]
    (x z : D) (s : (P.obj x).fiber.E ⟶ (P.obj z).fiber.E)
    (hs : IsIso (s ≫ (P.obj z).fiber.π))
    (hc : s ≫ (P.obj z).fiber.eps = (P.obj x).fiber.eps) :
    ∃ f : z ⟶ x, s ≫ normalQuotientCarrierMap (P.map f) = 𝟙 _ := by
  let b := asIso (s ≫ (P.obj z).fiber.π)
  have hp : (b.inv ≫ s) ≫ (P.obj z).fiber.π = 𝟙 _ :=
    (Category.assoc _ _ _).trans b.inv_hom_id
  have he : (b.inv ≫ s) ≫ (P.obj z).fiber.eps = b.inv ≫ (P.obj x).fiber.eps :=
    (Category.assoc _ _ _).trans (congrArg (b.inv ≫ ·) hc)
  obtain ⟨g, _, hg⟩ := quotientSlice_lift_section (P.obj z) (P.obj x) (b.inv ≫ s) hp b.inv he
  refine ⟨P.preimage g, ?_⟩
  rw [P.map_preimage]
  apply (cancel_epi b.inv).mp
  rw [← Category.assoc, hg, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On the test given by the torsor itself, the marked atlas section over
its cone map lifts the identity point through an arrow of the total stack. -/
theorem conormalAtlas_marked_cover {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let _A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    let P := conormalQuotientTotal d
    ∀ (atlas : (schemeStack C.left).toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor),
    let atPoint (T : Over U) (c : T ⟶ C) :=
      (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
    let z (T : Over U) (c : T ⟶ C) :
        (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T.left, atPoint T c⟩
    ∀ (s : ∀ (T : Over U) (c : T ⟶ C), T ⟶ (P.obj (z T c)).fiber.E),
    (∀ (T : Over U) (c : T ⟶ C),
      ((s T c).left ≫ (P.obj (z T c)).fiber.π.left) ≫ eqToHom (atPoint T c).2 = 𝟙 T.left ∧
      (s T c).left ≫ (P.obj (z T c)).fiber.eps.left = c.left) →
    ∀ x, let y := (P.obj x).fiber
      ∃ f : z y.E y.eps ⟶ x, s y.E y.eps ≫ normalQuotientCarrierMap (P.map f) = 𝟙 _ := by
  intro A C P atlas atPoint z s properties x y
  let _ : GrpObj A := conormalTranslationGrpObjAdapter H
  let _ : ModObj A C := conormalTranslationAction d
  have : Smooth A.hom := (conormalGroup_smooth H hH).1
  have : P.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice A C)
  apply quotientSlice_lift_point P x (z y.E y.eps) (s y.E y.eps)
  · have h := (properties y.E y.eps).1
    have he : (s y.E y.eps ≫ (P.obj (z y.E y.eps)).fiber.π).left =
        eqToHom (atPoint y.E y.eps).2.symm := by
      apply (cancel_mono (eqToHom (atPoint y.E y.eps).2)).mp
      rw [eqToHom_trans, eqToHom_refl]
      exact h
    have hi : IsIso (s y.E y.eps ≫ (P.obj (z y.E y.eps)).fiber.π).left := by
      rw [he]
      infer_instance
    exact Over.isIso_of_isIso_left _
  · exact Over.OverMorphism.ext (properties y.E y.eps).2

end HodgeAtoms.Stack
