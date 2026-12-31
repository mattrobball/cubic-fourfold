module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.point_coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.translation_criterion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.arrow_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.cone_action.api

public section

open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory
open scoped MonoidalCategory AddMonObj MonObj


open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- The universal translation on an additive action gives the groupoid
presentation in any coordinates that intertwine it with the quotient action. -/
theorem Stack.quotientStackOver_translation_groupoid {U : Scheme.{0}}
    (G P C : Over U) [GrpObj G] [ModObj G P] [Smooth G.hom] [IsAffineHom G.hom]
    [AddGrpObj G] [AddModObj G C] (e : C ⟶ P)
    (hmul : ∀ (T : Over U) (h g : T ⟶ G), h + g = h * g)
    (ha : ∀ (T : Over U) (x y : T ⟶ C) (g : T ⟶ G),
      g +ᵥ x = y ↔ y ≫ e = lift g (x ≫ e) ≫ γ[G,P]) :
    let X := (quotientStackOver G P).X
    let F := X.toSchPseudofunctor
    let ξ := SliceExtension.mk (F := quotientSlice G P) P.hom (trivialQuotientStackObj G P)
    let pt := (F.map e.left.op.toLoc).toFunctor.obj ξ
    (∀ (T : Scheme.{0}) (x y : T ⟶ C.left),
      ((F.map x.op.toLoc).toFunctor.obj pt ⟶ (F.map y.op.toLoc).toFunctor.obj pt) →
      x ≫ C.hom = y ≫ C.hom) →
    IsAddActionGroupoidPresentation G C F pt := by
  intro X F ξ pt hb
  let act := AddModObj.vadd (M := G) (X := C)
  have hu : fst G C +ᵥ snd G C = act := by
    rw [Hom.vadd_def]
    simp [act]
  let θ (T : Over U) (x y : T ⟶ C) :=
    (Equiv.subtypeEquivRight (fun g => ha T x y g)).trans
      (Equiv.ofBijective _ (trivialQuotientFibreTranslation_bijective G P e T x y))
  let α := θ (G ⊗ C) (snd G C) act ⟨fst G C, hu⟩
  refine isAddActionGroupoidPresentation_of_translation G C X _ hb α θ ?_ ?_
  · intro T x y g hg
    exact trivialQuotientFibreTranslation_pull G P e (G ⊗ C) (snd G C) act (fst G C)
      ((ha _ _ _ _).mp hu) T (lift g x) x y g (lift_snd _ _) hg (lift_fst _ _)
      ((ha _ _ _ _).mp hg)
  · intro T x y z g h hg hh he
    have aux (k : T ⟶ G) (hk : k = h * g) (he' : k +ᵥ x = z) :
        θ T x z ⟨k, he'⟩ = θ T x y ⟨g, hg⟩ ≫ θ T y z ⟨h, hh⟩ := by
      subst k
      exact trivialQuotientFibreTranslation_comp G P e T x y z g h
        ((ha _ _ _ _).mp hg) ((ha _ _ _ _).mp hh) ((ha _ _ _ _).mp he')
    exact aux _ (hmul T h g) he

/-- The Čech arrows of the trivial torsor atlas are translations through d. -/
theorem translationConeGroupoid {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    let G := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₀)
    let B := dualPicardChartSymmetricConeAlgebra
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD
    let _ : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
    let _ := dualPicardChartTranslationConeAddModObj d hD
    IsAddActionGroupoidPresentation G (Over.mk (gradedConeProj B))
      (vectorBundleTranslationQuotient d).X.toSchPseudofunctor
      (((dualPicardChartAtlas d hD).app ⟨op (gradedConeScheme B)⟩).toFunctor.obj
        ⟨⟨𝟙 (gradedConeScheme B)⟩⟩) := by
  intro G B
  let _ : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
  let _ := dualPicardChartTranslationConeAddModObj d hD
  let A := vectorBundleTranslationAction d
  let P := A.2.X
  let C := Over.mk (gradedConeProj B)
  let e : C ⟶ P := (dualPicardChartConeSchemeTotalSpaceOverIso F₁ hD).hom
  let _ : GrpObj G := A.1.grp
  let _ : ModObj G P := A.2.mod
  let _ : Smooth G.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  let X := (vectorBundleTranslationQuotient d).X
  let F := X.toSchPseudofunctor
  let ξ := vectorBundleTranslationQuotientTrivialPoint d
  have hc := dualPicardChartAtlas_point_coordinates d hD
  rw [dualPicardChartAtlas_point, hc.1]
  have hb : ∀ (T : Scheme.{0}) (x y : T ⟶ C.left),
      ((F.map x.op.toLoc).toFunctor.obj ((F.map e.left.op.toLoc).toFunctor.obj ξ) ⟶
        (F.map y.op.toLoc).toFunctor.obj ((F.map e.left.op.toLoc).toFunctor.obj ξ)) →
      x ≫ C.hom = y ≫ C.hom := by
    intro T x y φ
    have hb := vectorBundleTranslationQuotient_arrow_base d (x ≫ e.left) (y ≫ e.left)
      ((F.mapComp e.left.op.toLoc x.op.toLoc).hom.toNatTrans.app ξ ≫ φ ≫
        (F.mapComp e.left.op.toLoc y.op.toLoc).inv.toNatTrans.app ξ)
    rwa [Category.assoc, Category.assoc, Over.w e] at hb


  dsimp only [ξ] at hb
  rw [hc.2] at hb ⊢
  let _ : IsAffineHom G.hom := ((totalSpaceScheme U).obj F₀).prop
  exact quotientStackOver_translation_groupoid G P C e
    (fun _ _ _ => rfl) (dualPicardChartCone_action_iff d hD) hb

end HodgeAtoms
