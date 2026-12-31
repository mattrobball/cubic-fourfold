module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.evaluation_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.kernel_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realize_next.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.differential_iso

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
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

/-- It suffices to test the section formula on any family whose image
contains the chosen affine generators. -/
theorem chartModuleModel_map_of_units {R : CommRingCat.{u}} {L : ModuleCat.{u} R}
    {M N : (Spec R).Modules} (e : M ≅ tilde L) (v : M ⟶ N)
    {B B' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (Spec R)))}
    (b : B ⟶ B')
    (s : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj M.val ≅
      schemeEtaleZariskiModulePresheaf (Spec R) B)
    (s' : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf (Spec R) B')
    {ι : Type u} (q : ι → Γ(M, ⊤))
    (hq : ∀ y : L, ∃ z, e.hom.app ⊤ (q z) = tilde.toOpen L ⊤ y)
    (h : ∀ z, let x := q z
      ((Zar (Spec R)).map b).val.app (small (⊤ : (Spec R).Opens)) (s.hom.app (op ⊤) (ULift.up x)) =
        s'.hom.app (op ⊤) (ULift.up (v.app ⊤ x))) :
    ∀ (V : (Spec R).Opens) (x : Γ(M, V)),
      ((Zar (Spec R)).map b).val.app (small V) (s.hom.app (op V) (ULift.up x)) =
        s'.hom.app (op V) (ULift.up (v.app V x)) := by
  apply chartModuleModel_map_of_generators e v b s s'
  intro y
  obtain ⟨z, hz⟩ := hq y
  have he : e.inv.app ⊤ (tilde.toOpen L ⊤ y) = q z := by
    rw [← hz]
    exact congrArg (fun f => f.app ⊤ (q z)) e.hom_inv_id
  dsimp only
  rw [he]
  exact h z

/-- Agreement on global ideal generators implies agreement on every open of the affine base. -/
theorem chartKernelPullback_model_map
    {R : CommRingCat.{u}} {L : ModuleCat.{u} R} {V₁ V₂ : Scheme.{u}} {i₁ : (Spec R) ⟶ V₁} {i₂ : (Spec R) ⟶ V₂}
    (hi₁ : Thickening i₁) (hi₂ : Thickening i₂) {b : V₁ ⟶ V₂} (hb : i₁ ≫ b = i₂)
    (hb' : i₂ = i₁ ≫ b)
    (k : (Scheme.Modules.pullback b).obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom b ≫ (i₂.ker.comap b).sheafι) :
    let I₂ := (normalChartEtaleModule V₂).obj i₂.ker.sheaf
    let g₂ := inducedEtaleRingedToposMorphism (schemeStackMap i₂) (SDM V₂) (SDM (Spec R))
    let R₂ := (Sheaf.ringedInverseImage g₂.geometric).obj (EtaleRing V₂)
    let t₂ : Sheaf.RingedToposMorphism (EtaleRing V₂) R₂ := ⟨g₂.geometric, 𝟙 R₂⟩
    let M₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let I₁ := (normalChartEtaleModule V₁).obj i₁.ker.sheaf
    let g₁ := inducedEtaleRingedToposMorphism (schemeStackMap i₁) (SDM V₁) (SDM (Spec R))
    let R₁ := (Sheaf.ringedInverseImage g₁.geometric).obj (EtaleRing V₁)
    let t₁ : Sheaf.RingedToposMorphism (EtaleRing V₁) R₁ := ⟨g₁.geometric, 𝟙 R₁⟩
    let M₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let v : M₂ ⟶ M₁ := (Scheme.Modules.pullbackCongr hb').hom.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i₁ b).inv.app i₂.ker.sheaf ≫ (Scheme.Modules.pullback i₁).map k
    ∀ (e : M₂ ≅ tilde L)
      (_ : ∀ y : L, ∃ z : Γ(i₂.ker.sheaf, ⊤),
        e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ z) =
          tilde.toOpen L ⊤ y)
      (l₂ : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj M₂.val ≅
        schemeEtaleZariskiModulePresheaf (Spec R) (comparisonIdeal i₂))
      (r₂ : uliftModulePresheaf.{u+1} V₂.ringCatSheaf.obj i₂.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf V₂ I₂)
      (e₂ : (Sheaf.modulePullback.{u+1} _ _ t₂).obj I₂ ≅ cotangentKernelInSourceRing.{u+1} g₂.structureMap)
      (m₂ : (Sheaf.modulePullback.{u+1} _ _ g₂).obj I₂ ⟶ comparisonIdeal i₂)
      (l₁ : uliftModulePresheaf.{u+1} (Spec R).ringCatSheaf.obj M₁.val ≅
        schemeEtaleZariskiModulePresheaf (Spec R) (comparisonIdeal i₁))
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
      ∀ (V : (Spec R).Opens) (x : Γ(M₂, V)),
        ((Zar (Spec R)).map (squareZeroIdealChangeMap hi₁ hi₂ hb)).val.app (small V)
          (l₂.hom.app (op V) (ULift.up x)) =
            l₁.hom.app (op V) (ULift.up (v.app V x)) := by
  intro I₂ g₂ R₂ t₂ M₂ I₁ g₁ R₁ t₁ M₁ v e hgen
    l₂ r₂ e₂ m₂ l₁ r₁ e₁ m₁ ht₂ hc₂ hm₂ hp₂ ht₁ hc₁ hm₁ hp₁
  have hu := chartKernelPullback_generator_map hi₁ hi₂ hb' k hk
    l₂ r₂ e₂ m₂ l₁ r₁ e₁ m₁ ht₂ hc₂ hm₂ hp₂ ht₁ hc₁ hm₁ hp₁
  have hproof : hb'.symm = hb := Subsingleton.elim _ _
  rw [hproof] at hu
  exact chartModuleModel_map_of_units e v (squareZeroIdealChangeMap hi₁ hi₂ hb) l₂ l₁
    (fun s => ((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s)
    hgen hu

set_option backward.isDefEq.respectTransparency true in
/-- A compatible map of Zariski models and a common differential realization suffice
to check the chart square on the evaluation pairings. -/
theorem chartCoefficientSquare_of_section_models
    {S T Y V₂ V₁ : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (i₂ : T ⟶ V₂) (i₁ : T ⟶ V₁) (b₂' : V₂ ⟶ S) (b₁' : V₁ ⟶ S)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
    (α : comparisonIdeal i₂ ⟶ comparisonIdeal i₁) :
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
    (SDM S) (SDM Y)).structureMap).1
  let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let h₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let h₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let hX := algebraicSpace_isDeligneMumford X
  let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let B : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair y).1
    (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J₂ h₂
  let K₁ : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J₁ h₁
  let Charts := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  let F := restrictModuleToSchemeCharts X
  let D : SheafOfModules.{u+1} (ringCatSheaf RC) :=
    F.obj (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω))
  let I (J : Modules (schemeStack T)) : SheafOfModules.{u+1} (ringCatSheaf RC) :=
    F.obj (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
  ∀ (hf₂' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂'))
    (hf₁' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁'))
    (w₂ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₂) ≅
      fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')
    (w₁ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₁) ≅
      fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')
    (φ : (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂') ⟶
      (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁'))
    (v : J₂ ⟶ J₁)
    (d₂ : D ≅ B) (j₂ : I (comparisonIdeal i₂) ≅ K₂) (j₁ : I (comparisonIdeal i₁) ≅ K₁)
    (l₂ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj J₂.val ≅
      schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₂))
    (l₁ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj J₁.val ≅
      schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₁)),
    isChartPullbackRealizationIso hP πP X r π eπ J₂ h₂ (comparisonIdeal i₂) l₂ j₂ →
    isChartPullbackRealizationIso hP πP X r π eπ J₁ h₁ (comparisonIdeal i₁) l₁ j₁ →
    (∀ (V : T.Opens) (x : Γ(J₂, V)),
      ((Zar T).map α).val.app (small V) (l₂.hom.app (op V) (ULift.up x)) =
        l₁.hom.app (op V) (ULift.up (v.app V x))) →
    let C₂ : (dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₂) :
        SheafOfModules.{u+1} (ringCatSheaf RC)) ≅ (ihom B).obj K₂ := w₂
    let C₁ : (dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₁) :
        SheafOfModules.{u+1} (ringCatSheaf RC)) ≅ (ihom B).obj K₁ := w₁
    (d₂.hom ⊗ₘ C₂.hom) ≫ (ihom.ev B).app K₂ =
      dmTensorCoefficientEvaluation (SDM Y) (SDM T) hP fP πP X r Ω (comparisonIdeal i₂) ≫ j₂.hom →
    (d₂.hom ⊗ₘ C₁.hom) ≫ (ihom.ev B).app K₁ =
      dmTensorCoefficientEvaluation (SDM Y) (SDM T) hP fP πP X r Ω (comparisonIdeal i₁) ≫ j₁.hom →
    (∀ (U : Charts) (t : ((ihom B).obj K₂).val.obj (op U)) (x : B.val.obj (op U)),
      let ev := (SheafOfModules.ihomObjEquiv (R := RC) B K₂ U t).val.app (op (Over.mk (𝟙 U)))
      let ev' := (SheafOfModules.ihomObjEquiv (R := RC) B K₁ U
        (φ.hom.app (op U) t)).val.app (op (Over.mk (𝟙 U)))
      ev' x = ULift.up (((Scheme.Modules.pullback
        (schemeChartToBase U (algebraicSpaceStackMap π))).map v).app ⊤ (ev x).down)) →
    dmChartCoefficientSquare (SDM Y) (SDM T) hP fP πP X r TY α
      ((SheafOfModules.toSheaf (O X)).mapIso w₂) ((SheafOfModules.toSheaf (O X)).mapIso w₁) φ := by
  intro Ω TY J₂ J₁ h₂ h₁ hX RC B K₂ K₁ Charts F D I hf₂' hf₁' w₂ w₁ φ v d₂ j₂ j₁
    l₂ l₁ hj₂ hj₁ hv' C₂ C₁ he₂ he₁ hval
  have hw := chartPullbackRealizationIso_map hP πP X r π eπ v
    (Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf)
    (Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf)
    α l₂ l₁ hv' j₂ j₁ hj₂ hj₁
  have hs := dmChartCoefficientSquare_of_evaluations (Y := ofAlgSpace (AlgSpace.ofScheme.obj Y))
    (T := ofAlgSpace (AlgSpace.ofScheme.obj T)) (P := P) π v
    (Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf)
    (Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf)
    (SDM Y) (SDM T) hP fP πP r Ω α
    (B := quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair y).1
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y))
  have ha := hs d₂
  have hj := ha j₂ j₁
  have hco := hj C₂ C₁
  have hφ₀ := hco φ
  refine hφ₀ ?_ ?_ ?_ ?_
  ·
    refine Eq.trans ?_ (he₂.trans ?_)
    · congr 1
    · congr 1
  ·
    refine Eq.trans ?_ (he₁.trans ?_)
    · congr 1
    · congr 1
  · exact hw
  · exact hval

end HodgeAtoms.Stack
