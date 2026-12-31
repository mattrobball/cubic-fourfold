module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

private theorem etaleDirectImageCastEval_laws
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (M₀ : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (∀ {Z₁ Z₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z₁ ⟶ Z₂)
        (x₁ : M₀.val.obj (op Z₁)) (x₂ : M₀.val.obj (op Z₂))
        (q : ((sectionPairFunctor g hX hX').obj Z₁).obj.obj (op U))
        (b₁ b₂ : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          M₀).val.obj (op U)),
      x₁ = M₀.val.map f.op x₂ →
      b₁ = etaleDirectImageCastEval g hX hX' Z₁
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z₁) x₁))
        U q →
      b₂ = etaleDirectImageCastEval g hX hX' Z₂
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z₂) x₂))
        U (((sectionPairFunctor g hX hX').map f).hom.app (op U) q) →
      b₁ = b₂) ∧
    (∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (x₁₂ x₁ x₂ : M₀.val.obj (op Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U))
        (b₁₂ b₁ b₂ : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          M₀).val.obj (op U)),
      x₁₂ = x₁ + x₂ →
      b₁₂ = etaleDirectImageCastEval g hX hX' Z
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z) x₁₂))
        U q →
      b₁ = etaleDirectImageCastEval g hX hX' Z
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z) x₁))
        U q →
      b₂ = etaleDirectImageCastEval g hX hX' Z
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z) x₂))
        U q →
      b₁₂ = b₁ + b₂) ∧
    (∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (r' : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z))
        (x₁ x₂ : M₀.val.obj (op Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U))
        (b₁ b₂ : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          M₀).val.obj (op U)),
      x₁ = r' • x₂ →
      b₁ = etaleDirectImageCastEval g hX hX' Z
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z) x₁))
        U q →
      b₂ = etaleDirectImageCastEval g hX hX' Z
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀).val.app (op Z) x₂))
        U q →
      ∃ rU : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op U),
        b₁ = rU • b₂) := by
  classical
  -- Step 1: Abstract laws for `etaleDirectImageCastEval` with a variable target module `A`.
  have hcast_apply : ∀ {α β γ : Type (u + 1)} (h : α = β) (f : β → γ) (g' : α → γ),
      HEq f g' → ∀ a : α, f (cast h a) = g' a := by
    intro α β γ h f g' hfg a
    cases h
    simp only [eq_of_heq hfg, cast_eq]
  have heval_eq : ∀ (A : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
        (op Z))
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op W)),
      etaleDirectImageCastEval g hX hX' Z t W q =
        (show (sectionPairFunctor g hX hX').obj Z ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
          t).hom.app (op W) q := by
    intro A Z t W q
    rw [etaleDirectImageCastEval_eq_cast]
    exact hcast_apply (inducedEtaleDirectImage_obj_eq g hX hX' A (op Z))
      (fun η => η.hom.app (op W) q)
      (fun a => (show (sectionPairFunctor g hX hX').obj Z ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
            a).hom.app (op W) q)
      HEq.rfl t
  have heval_map : ∀ (A : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      {Z₁ Z₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z₁ ⟶ Z₂)
      (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
        (op Z₂))
      (q : ((sectionPairFunctor g hX hX').obj Z₁).obj.obj (op U)),
      etaleDirectImageCastEval g hX hX' Z₁
          (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.map
            f.op t) U q =
        etaleDirectImageCastEval g hX hX' Z₂ t U
          (((sectionPairFunctor g hX hX').map f).hom.app (op U) q) := by
    intro A Z₁ Z₂ f t q
    refine (heval_eq A Z₁ _ U q).trans (Eq.trans ?_ (heval_eq A Z₂ t U _).symm)
    rfl
  have heval_add : ∀ (A : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (t₁ t₂ : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
        A).val.obj (op Z))
      (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      etaleDirectImageCastEval g hX hX' Z (t₁ + t₂) U q =
        etaleDirectImageCastEval g hX hX' Z t₁ U q +
          etaleDirectImageCastEval g hX hX' Z t₂ U q := by
    intro A Z t₁ t₂ q
    rw [heval_eq, heval_eq, heval_eq]
    let φ := inducedEtaleRingedToposMorphism g hX hX'
    let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
    let Sx := structureSheafCommRing X'.toSchPseudofunctor
    let T := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf Sx) ⋙
      sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj A
    let hXadd := CategoryTheory.Sheaf.moduleSheafAdditiveObject Sx A
    let hF := @CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _
      φ.geometric.R inferInstance
    let hY : AddGrpObj (φ.geometric.R.obj T) :=
      @CategoryTheory.Functor.addGrpObjObj _ _ _ _ _ _ φ.geometric.R hF T hXadd
    let : φ.geometric.R.Monoidal := hF
    have hadd := CategoryTheory.Sheaf.moduleDirectImage_add_app φ A (op Z) inferInstance t₁ t₂
    have hμ : ((hF.μ T T).hom.app (op Z)
          ((show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₁),
            (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₂))).hom.app (op U) q =
        ((show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₁).hom.app (op U) q,
          (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₂).hom.app (op U) q) := by
      have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (CategoryTheory.Functor.Monoidal.μ_fst φ.geometric.R T T)) (op Z))
        ((t₁, t₂) : (φ.geometric.R.obj T).obj.obj (op Z) ×
          (φ.geometric.R.obj T).obj.obj (op Z))
      have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (CategoryTheory.Functor.Monoidal.μ_snd φ.geometric.R T T)) (op Z))
        ((t₁, t₂) : (φ.geometric.R.obj T).obj.obj (op Z) ×
          (φ.geometric.R.obj T).obj.obj (op Z))
      exact Prod.ext
        (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) (op U)) q)
        (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) (op U)) q)
    refine (congrArg (fun z : ((Sheaf.moduleDirectImage φ).obj A).val.obj (op Z) =>
      (show (sectionPairFunctor g hX hX').obj Z ⟶ T from z).hom.app (op U) q) hadd).trans ?_
    change (hXadd.toAddMonObj.add.hom.app (op U))
        (((hF.μ T T).hom.app (op Z)
          ((show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₁),
            (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t₂))).hom.app (op U) q) = _
    rw [hμ]
    rfl
  have heval_smul : ∀ (A : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (r : (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z))
      (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
        A).val.obj (op Z))
      (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      ∃ rU : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op U),
        etaleDirectImageCastEval g hX hX' Z (r • t) U q =
          rU • etaleDirectImageCastEval g hX hX' Z t U q := by
    intro A Z r t q
    let φ := inducedEtaleRingedToposMorphism g hX hX'
    let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
    let : @BraidedCategory (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : φ.geometric.R.Braided :=
      CategoryTheory.Functor.Braided.ofChosenFiniteProducts φ.geometric.R
    let Sx := structureSheafCommRing X'.toSchPseudofunctor
    let SR := (sheafCompose (etaleTopology X'.toSchPseudofunctor)
      (forget CommRingCat.{u + 1})).obj Sx
    let T := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf Sx) ⋙
      sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj A
    let hF := @CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _
      φ.geometric.R inferInstance
    let : φ.geometric.R.Monoidal := hF
    let rS : (TauCeti.SheafOfModules.ringCatSheaf
        ((Sheaf.ringedDirectImage φ.geometric).obj Sx)).obj.obj (op Z) :=
      (RingCat.Hom.hom
        (((sheafCompose (etaleTopology X.toSchPseudofunctor)
          (forget₂ CommRingCat RingCat.{u + 1})).map
          (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx)
            φ.structureMap)).hom.app (op Z))) r
    refine ⟨(show (sectionPairFunctor g hX hX').obj Z ⟶ SR from rS).hom.app (op U) q, ?_⟩
    rw [heval_eq, heval_eq]
    have hsmul := CategoryTheory.Sheaf.moduleDirectImage_smul_app φ A (op Z) r t
    refine (congrArg (fun z : ((Sheaf.moduleDirectImage φ).obj A).val.obj (op Z) =>
      (show (sectionPairFunctor g hX hX').obj Z ⟶ T from z).hom.app (op U) q) hsmul).trans ?_
    have hμ : ((hF.μ SR T).hom.app (op Z)
          ((show (sectionPairFunctor g hX hX').obj Z ⟶ SR from rS),
            (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t))).hom.app (op U) q =
        ((show (sectionPairFunctor g hX hX').obj Z ⟶ SR from rS).hom.app (op U) q,
          (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t).hom.app (op U) q) := by
      have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (CategoryTheory.Functor.Monoidal.μ_fst φ.geometric.R SR T)) (op Z))
        ((rS, t) : (φ.geometric.R.obj SR).obj.obj (op Z) ×
          (φ.geometric.R.obj T).obj.obj (op Z))
      have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (CategoryTheory.Functor.Monoidal.μ_snd φ.geometric.R SR T)) (op Z))
        ((rS, t) : (φ.geometric.R.obj SR).obj.obj (op Z) ×
          (φ.geometric.R.obj T).obj.obj (op Z))
      exact Prod.ext
        (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) (op U)) q)
        (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) (op U)) q)
    change (CategoryTheory.Sheaf.moduleSheafScalarAction Sx A).hom.app (op U)
        (((hF.μ SR T).hom.app (op Z)
          ((show (sectionPairFunctor g hX hX').obj Z ⟶ SR from rS),
            (show (sectionPairFunctor g hX hX').obj Z ⟶ T from t))).hom.app (op U) q) = _
    rw [hμ]
    rfl
  let A₀ := (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).obj M₀
  let η : M₀ ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A₀ :=
    (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).unit.app M₀
  refine ⟨?_, ?_, ?_⟩
  · intro Z₁ Z₂ f x₁ x₂ q b₁ b₂ hx hb₁ hb₂
    subst hb₁; subst hb₂; subst hx
    exact (congrArg (fun z => etaleDirectImageCastEval g hX hX' Z₁ z U q)
      (PresheafOfModules.naturality_apply η.val f.op x₂)).trans (heval_map A₀ f _ q)
  · intro Z x₁₂ x₁ x₂ q b₁₂ b₁ b₂ hx hb₁₂ hb₁ hb₂
    subst hb₁₂; subst hb₁; subst hb₂; subst hx
    exact (congrArg (fun z => etaleDirectImageCastEval g hX hX' Z z U q)
      (map_add (η.val.app (op Z)).hom x₁ x₂)).trans (heval_add A₀ Z _ _ q)
  · intro Z r' x₁ x₂ q b₁ b₂ hx hb₁ hb₂
    subst hb₁; subst hb₂; subst hx
    obtain ⟨rU, hrU⟩ := heval_smul A₀ Z r' (η.val.app (op Z) x₂) q
    exact ⟨rU, (congrArg (fun z => etaleDirectImageCastEval g hX hX' Z z U q)
      (map_smul (η.val.app (op Z)).hom r' x₂)).trans hrU⟩

private theorem stackFiniteLocallyFree_etalePullbackBasicSection_laws
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) :
    (∀ {Z₁ Z₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z₁ ⟶ Z₂)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z₂))
        (q : ((sectionPairFunctor g hX hX').obj Z₁).obj.obj (op U)),
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z₁
          ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f.op t) U q =
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z₂ t U
          (((sectionPairFunctor g hX hX').map f).hom.app (op U) q)) ∧
    (∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (t₁ t₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z (t₁ + t₂) U q =
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t₁ U q +
          stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t₂ U q) ∧
    (∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (r : globalFunctions Z.V.obj)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      ∃ rU : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op U),
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z (r • t) U q =
          rU • stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t U q) := by
  have hcast_id : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (x : (stackFiniteLocallyFree_toEtale F).val.obj (op Z)),
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm x :
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale F)).val.obj (op Z)) = x :=
    fun Z x => cast_eq (restrictScalars_etale_obj_eq hX F (op Z)).symm x
  have hb_pt : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z))
      (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t U q =
        etaleDirectImageCastEval g hX hX' Z
          ((((Sheaf.modulePullbackDirectImageAdjunction
                (structureSheafCommRing X.toSchPseudofunctor)
                (structureSheafCommRing X'.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g hX hX')).unit.app
              ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
                (stackFiniteLocallyFree_toEtale F))).val.app (op Z)
            (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
              (stackFiniteLocallyFree_toEtaleSection F (op Z) t)))) U q :=
    fun Z t q => stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' F Z t U q
  refine ⟨?_, ?_, ?_⟩
  · intro Z₁ Z₂ f t q
    refine (etaleDirectImageCastEval_laws g hX hX' U
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))).1 f
      (cast (restrictScalars_etale_obj_eq hX F (op Z₁)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z₁)
          ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f.op t)))
      (cast (restrictScalars_etale_obj_eq hX F (op Z₂)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z₂) t))
      q
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z₁
        ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f.op t) U q)
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z₂ t U
        (((sectionPairFunctor g hX hX').map f).hom.app (op U) q))
      ?_ ?_ ?_
    · exact (hcast_id Z₁ _).trans
        ((stackFiniteLocallyFree_toEtaleSection_naturality F f.op t).trans
          (congrArg (((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F)).val.map f.op).hom (hcast_id Z₂ _).symm))
    · refine (hb_pt Z₁ _ q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z₁ u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z₁) z)) rfl
    · refine (hb_pt Z₂ t (((sectionPairFunctor g hX hX').map f).hom.app (op U) q)).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z₂ u U
        (((sectionPairFunctor g hX hX').map f).hom.app (op U) q)) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z₂) z)) rfl
  · intro Z t₁ t₂ q
    refine (etaleDirectImageCastEval_laws g hX hX' U
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))).2.1 Z
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z) (t₁ + t₂)))
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z) t₁))
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z) t₂))
      q
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z (t₁ + t₂) U q)
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t₁ U q)
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t₂ U q)
      ?_ ?_ ?_ ?_
    · exact (hcast_id Z _).trans
        ((stackFiniteLocallyFree_toEtaleSection_add F (op Z) t₁ t₂).trans
          (congrArg₂ (· + ·) (hcast_id Z _).symm (hcast_id Z _).symm))
    · refine (hb_pt Z (t₁ + t₂) q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z) z)) rfl
    · refine (hb_pt Z t₁ q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z) z)) rfl
    · refine (hb_pt Z t₂ q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z) z)) rfl
  · intro Z r t q
    let r' : (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z) :=
      ((structureSheafComparison X).inv.hom.app (op Z)).hom
        (((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op Z)).hom r)
    have hr' : ((structureSheafComparison X).hom.hom.app (op Z)).hom r' =
        (((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op Z)).hom r) :=
      congrArg (fun k : structureSheaf X.toSchPseudofunctor ⟶
          structureSheaf X.toSchPseudofunctor =>
        (k.hom.app (op Z)).hom
          (((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
            (op Z)).hom r))
        (structureSheafComparison X).inv_hom_id
    refine (etaleDirectImageCastEval_laws g hX hX' U
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))).2.2 Z r'
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z) (r • t)))
      (cast (restrictScalars_etale_obj_eq hX F (op Z)).symm
        (stackFiniteLocallyFree_toEtaleSection F (op Z) t))
      q
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z (r • t) U q)
      (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t U q)
      ?_ ?_ ?_
    · refine (hcast_id Z _).trans ?_
      refine (stackFiniteLocallyFree_toEtaleSection_smul F (op Z) r t).trans ?_
      rw [← hr']
      exact congrArg (r' • ·) (hcast_id Z _).symm
    · refine (hb_pt Z (r • t) q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z) z)) rfl
    · refine (hb_pt Z t q).trans ?_
      refine congrArg (fun u => etaleDirectImageCastEval g hX hX' Z u U q) ?_
      exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F))).val.app (op Z) z)) rfl
private theorem frameSpan_from_laws
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (A₀ : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (hs : ∀ (j : V.V.obj.Elements) (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth V j),
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
          (F.carrier.val.obj (op x)),
        ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V'))
    (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj (op U))
    (ev : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z) →
      ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U) → A₀.val.obj (op U))
    (hbasic_map_V : ∀ {Z₁ Z₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z₁ ⟶ Z₂)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z₂))
        (q : ((sectionPairFunctor g hX hX').obj Z₁).obj.obj (op U)),
      ev Z₁ ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f.op t) q =
        ev Z₂ t (((sectionPairFunctor g hX hX').map f).hom.app (op U) q))
    (hbasic_add : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (t₁ t₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      ev Z (t₁ + t₂) q = ev Z t₁ q + ev Z t₂ q)
    (hbasic_smul : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (r : globalFunctions Z.V.obj)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier Z))
        (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      ∃ rU : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op U),
        ev Z (r • t) q = rU • ev Z t q) :
    ∃ coeff : Fin ρ → globalFunctions U.V.obj,
      ev V' s' p' =
        ∑ k, (((structureSheafComparison X').inv.hom.app (op U)).hom
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op U)).hom (coeff k))) •
          ev V (s k) p := by
  classical
  have hbasic_zero : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (q : ((sectionPairFunctor g hX hX').obj Z).obj.obj (op U)),
      ev Z 0 q = 0 := by
    intro Z q
    have h := hbasic_add Z 0 0 q
    rw [add_zero] at h
    exact add_right_cancel (by rw [zero_add]; exact h.symm)
  -- Step 3: Form the chart fibre product `P = V ×_X V'` and lift `(p, p')` to `q`.
  have hW := chartFibrePresheaf_isAlgebraicSpace X hX V V'
  have hv := compositionRepresentableEtale _ _
    ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale V V' hW)) V.isEtale
  let P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := chartFibreObject hW hv
  let p₁ : P ⟶ V := chartFibreProj₁ hW hv
  let p₂ : P ⟶ V' := chartFibreProj₂ hW hv
  have hlim : IsLimit (BinaryFan.mk p₁ p₂) := chartFibreIsLimit hW hv
  have : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor g hX hX') :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  let E := sectionPairFunctor g hX hX' ⋙
    sheafToPresheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)) ⋙
    (evaluation _ _).obj (op U)
  have hfanU : IsLimit (BinaryFan.mk (E.map p₁) (E.map p₂)) :=
    (isLimitMapConeBinaryFanEquiv E p₁ p₂) (isLimitOfPreserves E hlim)
  let liftq := BinaryFan.IsLimit.lift' hfanU
    (TypeCat.ofHom fun _ : PUnit.{u + 2} => p)
    (TypeCat.ofHom fun _ : PUnit.{u + 2} => p')
  let q : ((sectionPairFunctor g hX hX').obj P).obj.obj (op U) := liftq.1 PUnit.unit
  have hq₁ : ((sectionPairFunctor g hX hX').map p₁).hom.app (op U) q = p :=
    congrArg (fun f => f PUnit.unit) liftq.2.1
  have hq₂ : ((sectionPairFunctor g hX hX').map p₂).hom.app (op U) q = p' :=
    congrArg (fun f => f PUnit.unit) liftq.2.2
  -- Step 4: Over `P`, expand `p₂^* s'` in the pulled-back frame `p₁^* s`.
  let sP : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier P) :=
    fun k => (stackFiniteLocallyFree_etalePresheaf F.carrier).map p₁.op (s k)
  let s'P : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier P) :=
    (stackFiniteLocallyFree_etalePresheaf F.carrier).map p₂.op s'
  have hbasis : ∀ j : P.V.obj.Elements,
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
            (op (etaleElemToCoGroth P j)))
          (F.carrier.val.obj (op (etaleElemToCoGroth P j))),
        ∀ k, b k = (sP k).1 j := by
    intro j
    exact hs ((NatTrans.mapElements p₁.φ.hom).obj j)
      (etaleElemToCoGroth P j) (etaleSiteHomToCoGroth p₁ j)
  choose b hb using hbasis
  let c : Fin ρ → globalFunctions P.V.obj := fun k =>
    ⟨fun j => (b j).repr (s'P.1 j) k, by
      intro j₁ j₂ u
      let φu := (etaleElemHomToCoGroth P u).op
      let mapR :=
        ((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.map φu).hom
      have hcompat_s' : (F.carrier.val.map φu).hom (s'P.1 j₁) = s'P.1 j₂ := s'P.2 u
      have hcompat_s : ∀ k', (F.carrier.val.map φu).hom ((b j₁) k') = (b j₂) k' := by
        intro k'
        rw [hb j₁ k', hb j₂ k']
        exact (sP k').2 u
      have hexp : s'P.1 j₂ = ∑ k', mapR ((b j₁).repr (s'P.1 j₁) k') • (b j₂) k' := by
        have h0 := congrArg (F.carrier.val.map φu).hom ((b j₁).sum_repr (s'P.1 j₁)).symm
        rw [hcompat_s', map_sum] at h0
        refine h0.trans (Finset.sum_congr rfl fun k' _ => ?_)
        rw [(F.carrier.val.map φu).hom.map_smul, hcompat_s k']
        rfl
      have hrepr : (b j₂).repr (s'P.1 j₂) k = mapR ((b j₁).repr (s'P.1 j₁) k) := by
        rw [hexp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
        · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro k' _ hk'
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hk'.symm, smul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      exact hrepr.symm⟩
  have hexpP : s'P = ∑ k, c k • sP k := by
    apply Subtype.ext
    funext j
    have hsum : ((∑ k, c k • sP k).1) j = ∑ k, (b j).repr (s'P.1 j) k • (b j) k := by
      simp only [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hb j k]
      rfl
    rw [hsum, (b j).sum_repr (s'P.1 j)]
  -- Step 5: Push the expansion to basic sections and pull back scalars via `η_U`.
  have hsum_basic : ∀ (t : Finset (Fin ρ))
      (f : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier P)),
      ev P (∑ k ∈ t, f k) q = ∑ k ∈ t, ev P (f k) q := by
    intro t f
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hbasic_zero P q
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, hbasic_add, ih]
  have hterm : ∀ k : Fin ρ, ∃ rU : (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op U),
      ev P (c k • sP k) q = rU • ev V (s k) p := by
    intro k
    obtain ⟨rU, hrU⟩ := hbasic_smul P (c k) (sP k) q
    refine ⟨rU, hrU.trans ?_⟩
    rw [hbasic_map_V p₁ (s k) q, hq₁]
  choose rU hrU using hterm
  have heta : Function.Bijective (fun x : globalFunctions U.V.obj =>
      ((structureSheafComparison X').inv.hom.app (op U)).hom
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op U)).hom x)) := by
    have : IsIso (toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) :=
      CategoryTheory.isIso_toSheafify _ (structurePresheaf_isSheaf X')
    have h1 : Function.Bijective
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op U)).hom) :=
      (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    have h2 : Function.Bijective
        (((structureSheafComparison X').inv.hom.app (op U)).hom) :=
      (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    exact h2.comp h1
  choose coeff hcoeff using fun k => heta.2 (rU k)
  refine ⟨coeff, ?_⟩
  rw [← hq₂, ← hbasic_map_V p₂ s' q]
  change ev P s'P q = _
  rw [hexpP, hsum_basic Finset.univ]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (hrU k).trans (congrArg (· • _) (hcoeff k).symm)

/-- Over any étale object `U` of the source with a frame pair `p`, every basic
pullback section is a combination of the frame basic pullback sections, with
coefficients in the global functions of `U` transported to the commutative
structure sheaf of the source. -/
@[blueprint "stackFiniteLocallyFree_etalePullbackBasicSection_frameSpan"]
theorem stackFiniteLocallyFree_etalePullbackBasicSection_frameSpan
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (hs : ∀ (j : V.V.obj.Elements) (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth V j),
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
          (F.carrier.val.obj (op x)),
        ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V'))
    (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj (op U)) :
    ∃ coeff : Fin ρ → globalFunctions U.V.obj,
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V' s' U p' =
        ∑ k, (((structureSheafComparison X').inv.hom.app (op U)).hom
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op U)).hom (coeff k))) •
          stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V (s k) U p := by
  have hlaws := stackFiniteLocallyFree_etalePullbackBasicSection_laws g hX hX' F U
  exact frameSpan_from_laws g hX hX' F
    ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F)))
    V ρ s hs U p V' s' p'
    (fun Z t q => stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F Z t U q)
    hlaws.1 hlaws.2.1 hlaws.2.2

end HodgeAtoms.Stack
