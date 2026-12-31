module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.evaluation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

/-- Evaluation of a tensor coefficient on scheme charts commutes with
a morphism of the coefficient modules on the base. -/
theorem dmTensorCoefficientEvaluation_map
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) {J J' : DifferentialStackModules T} (α : J ⟶ J') :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let RT := structureSheafCommRing T.toSchPseudofunctor
    let v := (modulePullback RT RP (inducedEtaleRingedToposMorphism πP hT hP)).map α
    let L := modulePullback RP RX (inducedEtaleRingedToposMorphism r hP hX)
    let G : DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u+1} (ringCatSheaf RC) :=
      restrictModuleToSchemeCharts X
    (𝟙 ΩX ⊗ₘ G.map (L.map (𝟙 (dmModulePullbackObj hY hP fP TY) ⊗ₘ v))) ≫
        dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J' =
      dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J ≫ G.map (L.map v) := by
  unfold dmTensorCoefficientEvaluation
  dsimp only
  have h : ∀ {C D E : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} D] [Category.{u + 1} E]
      [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
      {F : C ⥤ D} {G : D ⥤ E} {hF : F.LaxMonoidal} {hG : G.LaxMonoidal}
      {A B : C} {ev : A ⊗ B ⟶ 𝟙_ C} {J K : C} (v : J ⟶ K),
      (𝟙 (G.obj (F.obj A)) ⊗ₘ G.map (F.map (𝟙 B ⊗ₘ v))) ≫
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G hG (F.obj A) (F.obj (B ⊗ K)) ≫
            G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hF A (B ⊗ K) ≫
              F.map ((α_ A B K).inv ≫ ev ▷ K ≫ (λ_ K).hom))) =
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G hG (F.obj A) (F.obj (B ⊗ J)) ≫
          G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hF A (B ⊗ J) ≫
            F.map ((α_ A B J).inv ≫ ev ▷ J ≫ (λ_ J).hom))) ≫
          G.map (F.map v) := by
    intro C D E _ _ _ _ _ _ F G hF hG A B ev J K v
    exact tensorEvaluation_naturality_two_functors F G ev v
  apply h

end HodgeAtoms.Stack
