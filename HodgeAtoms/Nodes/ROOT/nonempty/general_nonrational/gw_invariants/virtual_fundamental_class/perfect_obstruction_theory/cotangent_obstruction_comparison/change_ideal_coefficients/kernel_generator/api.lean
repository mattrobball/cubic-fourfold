module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.top_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.open_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.kernel_top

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
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u
open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

private theorem chartGenerator_map_of_cast (T : Scheme.{u})
    {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing T))} (c : A ⟶ B)
    (x : ((Zar T).obj A).val.obj (small (⊤ : T.Opens)))
    (y : ((Zar T).obj B).val.obj (small (⊤ : T.Opens)))
    (h : (c.val.app (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj ⊤))).hom
          (cast (etaleZariskiDirectImage_obj_eq_top T A ⊤) x) =
      cast (etaleZariskiDirectImage_obj_eq_top T B ⊤) y) :
    ((Zar T).map c).val.app (small (⊤ : T.Opens)) x = y := by
  have hc := etaleZariskiDirectImage_map_app_cast_open T c ⊤
    (cast (etaleZariskiDirectImage_obj_eq_top T A ⊤) x)
  rw [h] at hc
  simp only [cast_eq] at hc
  exact hc

set_option cleanup.letToHave false in
/-- The canonical change of ideal sends the class of a pulled-back
global ideal section to the class of its image. -/
theorem chartKernelPullback_generator_map
    {T V₁ V₂ : Scheme.{u}} {i₁ : T ⟶ V₁} {i₂ : T ⟶ V₂}
    (hi₁ : Thickening i₁) (hi₂ : Thickening i₂) {b : V₁ ⟶ V₂} (hb' : i₂ = i₁ ≫ b)
    (k : (Scheme.Modules.pullback b).obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom b ≫ (i₂.ker.comap b).sheafι) :
    let I₂ := (normalChartEtaleModule V₂).obj i₂.ker.sheaf
    let g₂ := inducedEtaleRingedToposMorphism (schemeStackMap i₂) (SDM V₂) (SDM T)
    let R₂ := (Sheaf.ringedInverseImage g₂.geometric).obj (EtaleRing V₂)
    let t₂ : Sheaf.RingedToposMorphism (EtaleRing V₂) R₂ := ⟨g₂.geometric, 𝟙 R₂⟩
    let M₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let I₁ := (normalChartEtaleModule V₁).obj i₁.ker.sheaf
    let g₁ := inducedEtaleRingedToposMorphism (schemeStackMap i₁) (SDM V₁) (SDM T)
    let R₁ := (Sheaf.ringedInverseImage g₁.geometric).obj (EtaleRing V₁)
    let t₁ : Sheaf.RingedToposMorphism (EtaleRing V₁) R₁ := ⟨g₁.geometric, 𝟙 R₁⟩
    let M₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let v : M₂ ⟶ M₁ := (Scheme.Modules.pullbackCongr hb').hom.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i₁ b).inv.app i₂.ker.sheaf ≫ (Scheme.Modules.pullback i₁).map k
    ∀
      (l₂ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj M₂.val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₂))
      (r₂ : uliftModulePresheaf.{u+1} V₂.ringCatSheaf.obj i₂.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf V₂ I₂)
      (e₂ : (Sheaf.modulePullback.{u+1} _ _ t₂).obj I₂ ≅ cotangentKernelInSourceRing.{u+1} g₂.structureMap)
      (m₂ : (Sheaf.modulePullback.{u+1} _ _ g₂).obj I₂ ⟶ comparisonIdeal i₂)
      (l₁ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj M₁.val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₁))
      (r₁ : uliftModulePresheaf.{u+1} V₁.ringCatSheaf.obj i₁.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf V₁ I₁)
      (e₁ : (Sheaf.modulePullback.{u+1} _ _ t₁).obj I₁ ≅ cotangentKernelInSourceRing.{u+1} g₁.structureMap)
      (m₁ : (Sheaf.modulePullback.{u+1} _ _ g₁).obj I₁ ⟶ comparisonIdeal i₁),
      isChartEtaleModuleComparison V₂ i₂.ker.sheaf I₂ r₂ (𝟙 _) →
      isChartCotangentKernelComparison i₂ e₂ →
      isChartConormalModuleMap i₂ e₂ m₂ →
      isChartModulePullbackMap i₂ i₂.ker.sheaf I₂ (comparisonIdeal i₂) r₂ l₂ m₂ →
      isChartEtaleModuleComparison V₁ i₁.ker.sheaf I₁ r₁ (𝟙 _) →
      isChartCotangentKernelComparison i₁ e₁ →
      isChartConormalModuleMap i₁ e₁ m₁ →
      isChartModulePullbackMap i₁ i₁.ker.sheaf I₁ (comparisonIdeal i₁) r₁ l₁ m₁ →
      ∀ s : Γ(i₂.ker.sheaf, ⊤),
        let x := ((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s
        ((Zar T).map (squareZeroIdealChangeMap hi₁ hi₂ hb'.symm)).val.app (small (⊤ : T.Opens))
          (l₂.hom.app (op ⊤) (ULift.up x)) =
            l₁.hom.app (op ⊤) (ULift.up (v.app ⊤ x)) := by
  intro I₂ g₂ R₂ t₂ M₂ I₁ g₁ R₁ t₁ M₁ v l₂ r₂ e₂ m₂ l₁ r₁ e₁ m₁
    hr₂ he₂ hm₂ hl₂ hr₁ he₁ hm₁ hl₁ s x
  obtain ⟨s', hs', hv⟩ := chartKernelPullback_top hb'.symm k hk s
  obtain ⟨p₂, hp₂⟩ := chartConormal_unit_top i₂ hi₂ l₂ r₂ e₂ m₂ hr₂ he₂ hm₂ hl₂ s
  obtain ⟨p₁, hp₁⟩ := chartConormal_unit_top i₁ hi₁ l₁ r₁ e₁ m₁ hr₁ he₁ hm₁ hl₁ s'
  rw [hs'] at hp₁
  have h := squareZeroIdealChangeMap_of_open_values hi₁ hi₂ hb'.symm p₂ p₁
    (i₂.ker.sheafι.app ⊤ s) _ _ hp₂ hp₁
  have hx : x = i₂.pullbackSections i₂.ker.sheaf ⊤ s := by
    rw [Scheme.Hom.pullbackSections_apply]
  have hv' : v.app ⊤ x = i₁.pullbackSections i₁.ker.sheaf ⊤ s' := by
    rw [hx]
    exact hv
  rw [hv', hx]
  exact chartGenerator_map_of_cast T (squareZeroIdealChangeMap hi₁ hi₂ hb'.symm)
    (l₂.hom.app (op ⊤) (ULift.up (i₂.pullbackSections i₂.ker.sheaf ⊤ s)))
    (l₁.hom.app (op ⊤) (ULift.up (i₁.pullbackSections i₁.ker.sheaf ⊤ s'))) h

end HodgeAtoms.Stack
