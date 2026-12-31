module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem isIso_unit_of_equiv_adj {C₁ D₁ C₂ D₂ : Type*}
    [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]
    {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} (adj₁ : L₁ ⊣ R₁) [IsIso adj₁.unit]
    {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
    (eC : C₂ ≌ C₁) (eD : D₂ ≌ D₁)
    (comm : eD.functor ⋙ R₁ ≅ R₂ ⋙ eC.functor) :
    IsIso adj₂.unit := by
  let L' : C₂ ⥤ D₂ := (eC.functor ⋙ L₁) ⋙ eD.inverse
  let R' : D₂ ⥤ C₂ := (eD.functor ⋙ R₁) ⋙ eC.inverse
  let adj' : L' ⊣ R' := (eC.toAdjunction.comp adj₁).comp eD.symm.toAdjunction
  let isoR : R₂ ≅ R' :=
    (Functor.rightUnitor R₂).symm ≪≫ Functor.isoWhiskerLeft R₂ eC.unitIso ≪≫
      (Functor.associator R₂ eC.functor eC.inverse).symm ≪≫
      Functor.isoWhiskerRight comm.symm eC.inverse
  let isoL : L₂ ≅ L' := adj₂.leftAdjointUniq (adj'.ofNatIsoRight isoR.symm)
  have : L₁.Full := adj₁.fullyFaithfulLOfIsIsoUnit.full
  have : L₁.Faithful := adj₁.fullyFaithfulLOfIsIsoUnit.faithful
  have : L₂.Full := Functor.Full.of_iso isoL.symm
  have : L₂.Faithful := Functor.Faithful.of_iso isoL.symm
  have : ∀ X : C₂, IsIso (adj₂.unit.app X) := fun X => by
    have : IsSplitEpi (adj₂.unit.app X) := ⟨⟨adj₂.unitSplitEpiOfLFull X⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  exact NatIso.isIso_of_isIso_app adj₂.unit

private theorem isIso_unit_of_site_equiv {C D : Type (u + 1)}
    [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (eqv : C ≌ D)
    [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (S_sh : Sheaf J RingCat.{u + 1}) (R_sh : Sheaf K RingCat.{u + 1})
    (φIso : S_sh ≅ (eqv.functor.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_sh)
    {T₀ : C} (hT₀ : IsTerminal T₀) {T : D} (hT : IsTerminal T)
    [IsIso (associatedSheafAdjunction S_sh hT₀).unit] :
    IsIso (associatedSheafAdjunction R_sh hT).unit := by
  let ψ : R_sh ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{u + 1} K J).obj S_sh :=
    ⟨Functor.whiskerRight (NatTrans.op eqv.counit) R_sh.obj ≫
      Functor.whiskerLeft eqv.inverse.op φIso.inv.hom⟩
  have H₁ : Functor.whiskerRight (NatTrans.op eqv.counit) R_sh.obj =
      ψ.hom ≫ eqv.inverse.op.whiskerLeft φIso.hom.hom := by
    apply NatTrans.ext
    funext W'
    let a : R_sh.obj.obj W' ⟶ R_sh.obj.obj (op (eqv.functor.obj (eqv.inverse.obj W'.unop))) :=
      R_sh.obj.map (eqv.counit.app W'.unop).op
    let b : R_sh.obj.obj (op (eqv.functor.obj (eqv.inverse.obj W'.unop))) ⟶
        S_sh.obj.obj (op (eqv.inverse.obj W'.unop)) :=
      φIso.inv.hom.app (op (eqv.inverse.obj W'.unop))
    let c : S_sh.obj.obj (op (eqv.inverse.obj W'.unop)) ⟶
        R_sh.obj.obj (op (eqv.functor.obj (eqv.inverse.obj W'.unop))) :=
      φIso.hom.hom.app (op (eqv.inverse.obj W'.unop))
    have hi : b ≫ c = 𝟙 _ :=
      NatTrans.congr_app (congrArg InducedCategory.Hom.hom φIso.inv_hom_id) _
    change a = (a ≫ b) ≫ c
    rw [Category.assoc, hi, Category.comp_id]
  have H₂ : φIso.hom.hom ≫ eqv.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op eqv.unit) S_sh.obj = 𝟙 S_sh.obj := by
    apply NatTrans.ext
    funext W
    let a : S_sh.obj.obj W ⟶ R_sh.obj.obj (op (eqv.functor.obj W.unop)) := φIso.hom.hom.app W
    let b : R_sh.obj.obj (op (eqv.functor.obj W.unop)) ⟶
        R_sh.obj.obj (op (eqv.functor.obj (eqv.inverse.obj (eqv.functor.obj W.unop)))) :=
      R_sh.obj.map (eqv.counit.app (eqv.functor.obj W.unop)).op
    let c : R_sh.obj.obj (op (eqv.functor.obj (eqv.inverse.obj (eqv.functor.obj W.unop)))) ⟶
        S_sh.obj.obj (op (eqv.inverse.obj (eqv.functor.obj W.unop))) :=
      φIso.inv.hom.app (op (eqv.inverse.obj (eqv.functor.obj W.unop)))
    let d : S_sh.obj.obj (op (eqv.inverse.obj (eqv.functor.obj W.unop))) ⟶ S_sh.obj.obj W :=
      S_sh.obj.map (eqv.unit.app W.unop).op
    let a' : R_sh.obj.obj (op (eqv.functor.obj W.unop)) ⟶ S_sh.obj.obj W := φIso.inv.hom.app W
    have hnat : R_sh.obj.map (eqv.functor.map (eqv.unit.app W.unop)).op ≫ a' = c ≫ d :=
      φIso.inv.hom.naturality (eqv.unit.app W.unop).op
    have hi : a ≫ a' = 𝟙 (S_sh.obj.obj W) :=
      NatTrans.congr_app (congrArg InducedCategory.Hom.hom φIso.hom_inv_id) W
    have hba : b ≫ R_sh.obj.map (eqv.functor.map (eqv.unit.app W.unop)).op = 𝟙 _ := by
      dsimp only [b]
      rw [← R_sh.obj.map_comp, ← op_comp]
      exact (congrArg (fun f => R_sh.obj.map f.op) (eqv.functor_unit_comp W.unop)).trans
        (R_sh.obj.map_id _)
    change a ≫ (b ≫ c) ≫ d = 𝟙 (S_sh.obj.obj W)
    rw [Category.assoc b c d, ← hnat, ← Category.assoc b _ a', hba, Category.id_comp, hi]
  let eD : SheafOfModules.{u + 1} R_sh ≌ SheafOfModules.{u + 1} S_sh :=
    SheafOfModules.pushforwardPushforwardEquivalence eqv φIso.hom ψ H₁ H₂
  let eT : eqv.functor.obj T₀ ≅ T :=
    IsTerminal.uniqueUpToIso (hT₀.isTerminalObj eqv.functor) hT
  let eR : S_sh.obj.obj (op T₀) ≅ R_sh.obj.obj (op T) :=
    ((sheafToPresheaf _ _).mapIso φIso).app (op T₀) ≪≫ R_sh.obj.mapIso eT.op.symm
  let eRing : ↥(S_sh.obj.obj (op T₀)) ≃+* ↥(R_sh.obj.obj (op T)) :=
    { toFun := eR.hom.hom
      invFun := eR.inv.hom
      left_inv := fun x => congrFun (congrArg DFunLike.coe (congrArg RingCat.Hom.hom eR.hom_inv_id)) x
      right_inv := fun x => congrFun (congrArg DFunLike.coe (congrArg RingCat.Hom.hom eR.inv_hom_id)) x
      map_mul' := eR.hom.hom.map_mul'
      map_add' := eR.hom.hom.map_add' }
  let eC : ModuleCat.{u + 1} (R_sh.obj.obj (op T)) ≌ ModuleCat.{u + 1} (S_sh.obj.obj (op T₀)) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv eRing
  let comm : eD.functor ⋙ SheafOfModules.evaluation S_sh (op T₀) ≅
      SheafOfModules.evaluation R_sh (op T) ⋙ eC.functor :=
    NatIso.ofComponents (fun M => by
      dsimp [eD, eC, SheafOfModules.pushforwardPushforwardEquivalence]
      let g : M.val.obj (op (eqv.functor.obj T₀)) ⟶
          (ModuleCat.restrictScalars (R_sh.obj.map eT.inv.op).hom).obj (M.val.obj (op T)) :=
        M.val.map eT.inv.op
      haveI : Mono g := (ModuleCat.mono_iff_injective g).2 (fun x y hxy => by
        have hinv : ∀ z : M.val.obj (op (eqv.functor.obj T₀)),
            M.val.map eT.hom.op (M.val.map eT.inv.op z) = z := fun z => by
          have h := PresheafOfModules.map_comp_apply M.val eT.inv.op eT.hom.op z
          have hc : eT.inv.op ≫ eT.hom.op = 𝟙 (op (eqv.functor.obj T₀)) := by
            rw [← op_comp, eT.hom_inv_id, op_id]
          have hid : M.val.map (𝟙 (op (eqv.functor.obj T₀))) z = z :=
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.val.map_id _)) z
          exact h.symm.trans ((PresheafOfModules.map_apply_congr hc z).trans hid)
        exact (hinv x).symm.trans ((congrArg (M.val.map eT.hom.op) hxy).trans (hinv y)))
      haveI : Epi g := (ModuleCat.epi_iff_surjective g).2 (fun y =>
        ⟨M.val.map eT.hom.op (y : M.val.obj (op T)), by
          let y' : M.val.obj (op T) := y
          change M.val.map eT.inv.op (M.val.map eT.hom.op y') = y'
          have h := PresheafOfModules.map_comp_apply M.val eT.hom.op eT.inv.op y'
          have hc : eT.hom.op ≫ eT.inv.op = 𝟙 (op T) := by rw [← op_comp, eT.inv_hom_id, op_id]
          have hid : M.val.map (𝟙 (op T)) y' = y' :=
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.val.map_id _)) y'
          exact h.symm.trans ((PresheafOfModules.map_apply_congr hc y').trans hid)⟩)
      refine (ModuleCat.restrictScalars (φIso.hom.hom.app (op T₀)).hom).mapIso
          (@asIso _ _ _ _ g (isIso_of_mono_of_epi g)) ≪≫
        (ModuleCat.restrictScalarsComp' _ _ _ rfl).app (M.val.obj (op T))) (fun {M N} f => by
      ext x
      dsimp [eD, eC, SheafOfModules.pushforwardPushforwardEquivalence]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.val.naturality eT.inv.op)) x).symm)
  exact isIso_unit_of_equiv_adj
    (associatedSheafAdjunction S_sh hT₀)
    (associatedSheafAdjunction R_sh hT)
    eC eD comm

private theorem etaleSiteHom_isEtale_pseudo {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => (ofAlgSpace U.V).isGroupoid T, fun T => (ofAlgSpace V.V).isGroupoid T,
    fun T t => ?_⟩
  let tX : (schemeStack T).toSchPseudofunctor ⟶ X :=
    t ≫ (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
  obtain ⟨RU, hU⟩ := U.isEtale.2.2 T tX
  obtain ⟨RV, hV⟩ := V.isEtale.2.2 T tX
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
    (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X)
    (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
    (EtaleSiteHom.φ f) (EtaleSiteHom.α f) (fun k x => EtaleSiteHom.α_naturality f k x) t RU RV
  have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hU hV
  obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := U.V) (Y := V.V)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) (t := t)
    (isAlgebraicSpace_pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)
      U.V.property (IsAlgebraicSpace.yoneda_obj T) V.V.property)
    (IsPullback.of_hasPullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (e : S = pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)),
      HoldsViaSome @Etale (eqToHom e ≫ pullback.snd (EtaleSiteHom.φ f).hom
        (homOfStrongTrans t)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact hq
  rw [hb]
  exact key e

/-- Morphisms of the small étale site of a pseudofunctor are étale on spaces. -/
theorem etaleSiteHom_isEtale_forPseudofunctor {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) :=
  etaleSiteHom_isEtale_pseudo f

set_option backward.isDefEq.respectTransparency false in
def pseudofunctorChartPostcomp {X : SchPseudofunctor.{u}} (U : AlgebraicSpaceEtaleObject X) :
    AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor ⥤ AlgebraicSpaceEtaleObject X where
  obj W := ⟨W.V, W.v.vcomp U.v, compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩
  map {W₁ W₂} f :=
    ⟨f.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f.iso U.v ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u})
        (CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom) W₂.v U.v⟩
  map_id W := EtaleSiteHom.ext_α rfl (fun T x => by
    have hId : ∀ {Z : SchPseudofunctor.{u}} (A : AlgebraicSpaceEtaleObject Z)
        (S : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj S), (EtaleSiteHom.α (𝟙 A) S y).hom = 𝟙 _ := by
      intro Z A S y
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (𝟙 A : A ⟶ A).iso ⟨S⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    refine heq_of_eq ?_
    have hm : (EtaleSiteHom.α
        (⟨(𝟙 W : W ⟶ W).φ,
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (𝟙 W : W ⟶ W).iso U.v ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u})
            (CategoryTheory.Pseudofunctor.ofPresheafMap (𝟙 W : W ⟶ W).φ.hom) W.v U.v⟩ :
          (⟨W.V, W.v.vcomp U.v, compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩ :
            AlgebraicSpaceEtaleObject X) ⟶
          ⟨W.V, W.v.vcomp U.v, compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩)
        T x) = (U.v.app ⟨T⟩).toFunctor.mapIso (EtaleSiteHom.α (𝟙 W) T x) := by
      apply Iso.ext; simp [EtaleSiteHom.α]
    rw [hm, Functor.mapIso_hom, hId, hId, (U.v.app ⟨T⟩).toFunctor.map_id]
    rfl)
  map_comp {W₁ W₂ W₃} f₁ f₂ := EtaleSiteHom.ext_α rfl (fun T x => by
    let obj : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor →
        AlgebraicSpaceEtaleObject X := fun W =>
      ⟨W.V, W.v.vcomp U.v, compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩
    let mp : ∀ {A B : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor},
        (A ⟶ B) → (obj A ⟶ obj B) := fun {A B} f =>
      ⟨f.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f.iso U.v ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u})
          (CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom) B.v U.v⟩
    have hm : ∀ {A B : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
        (f : A ⟶ B) (y : A.V.obj.obj T),
        (mp f).α T y = (U.v.app ⟨T⟩).toFunctor.mapIso (f.α T y) := by
      intro A B f y; apply Iso.ext; simp [mp, EtaleSiteHom.α]
    refine heq_of_eq ?_
    change (EtaleSiteHom.α (mp (f₁ ≫ f₂)) T x).hom = (EtaleSiteHom.α (mp f₁ ≫ mp f₂) T x).hom
    rw [hm, etaleSiteHom_α_comp, Functor.mapIso_trans, Iso.trans_hom, etaleSiteHom_α_comp,
      Iso.trans_hom, hm, hm])

set_option backward.isDefEq.respectTransparency false in
/-- On every slice, postcomposition by a chart is an equivalence. -/
theorem pseudofunctorChartPostcomp_over_isEquivalence {X : SchPseudofunctor.{u}}
    (U : AlgebraicSpaceEtaleObject X)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :
    (Over.post (pseudofunctorChartPostcomp U) :
      Over W ⥤ Over ((pseudofunctorChartPostcomp U).obj W)).IsEquivalence := by
  let F := pseudofunctorChartPostcomp U
  let Y := (ofAlgSpace U.V).toSchPseudofunctor
  have hthin : ∀ (S : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a₁ a₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj b) (k l : a₁ ⟶ a₂),
      k = l := fun _ _ _ _ k l => Subsingleton.elim k l
  have hYthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (a₁ a₂ : Y.obj b) (k l : a₁ ⟶ a₂), k = l :=
    fun b a₁ a₂ k l => Subsingleton.elim k l
  have hα_eq : ∀ {A B : AlgebraicSpaceEtaleObject X} {k₁ k₂ : A ⟶ B}, k₁ = k₂ →
      ∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T), HEq (k₁.α T x).hom (k₂.α T x).hom := by
    rintro A B k _ rfl T x; rfl
  have hFα : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject Y} (f : W₁ ⟶ W₂)
      (T : Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T),
      (F.map f).α T x = (U.v.app ⟨T⟩).toFunctor.mapIso (f.α T x) := by
    intro W₁ W₂ f T x
    apply Iso.ext
    simp [F, pseudofunctorChartPostcomp, EtaleSiteHom.α]
  have : (Over.post F : Over W ⥤ Over (F.obj W)).Faithful := ⟨fun {Z₁ Z₂} a b hab => by
    apply Over.OverMorphism.ext
    have hφ : a.left.φ = b.left.φ := congrArg (fun m => m.left.φ) hab
    refine EtaleSiteHom.ext_α hφ (fun T x => ?_)
    have hφx : a.left.φ.hom.app T x = b.left.φ.hom.app T x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hφ) T) x
    have aux : ∀ {z₁ z₂ : Z₂.left.V.obj.obj T}, z₁ = z₂ →
        ∀ (m₁ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
            (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
          (m₂ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
            (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
          HEq m₁ m₂ := by
      rintro _ _ rfl m₁ m₂
      exact heq_of_eq (hYthin ⟨T⟩ _ _ m₁ m₂)
    exact aux hφx (a.left.α T x).hom (b.left.α T x).hom⟩
  have : (Over.post F : Over W ⥤ Over (F.obj W)).Full := ⟨fun {Z₁ Z₂} h => by
    have hw : h.left ≫ F.map Z₂.hom = F.map Z₁.hom := h.w
    have hφ : h.left.φ ≫ Z₂.hom.φ = Z₁.hom.φ := congrArg EtaleSiteHom.φ hw
    have hφx : ∀ (T : Scheme.{u}ᵒᵖ) (x : Z₁.left.V.obj.obj T),
        Z₂.hom.φ.hom.app T (h.left.φ.hom.app T x) = Z₁.hom.φ.hom.app T x := fun T x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hφ) T) x
    let aLeft : Z₁.left ⟶ Z₂.left := EtaleSiteHom.ofComponents h.left.φ
      (fun T x => Z₁.hom.α T x ≪≫
        eqToIso (congrArg (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
          (hφx T x).symm) ≪≫
        (Z₂.hom.α T (h.left.φ.hom.app T x)).symm)
      (fun {_ T'} _ _ => hYthin ⟨T'⟩ _ _ _ _)
    have ha_w : aLeft ≫ Z₂.hom = Z₁.hom := EtaleSiteHom.ext_α hφ (fun T x => by
      rw [etaleSiteHom_α_comp, etaleSiteHom_α_ofComponents]
      have aux : ∀ {z₁ z₂ : W.V.obj.obj T} (hz : z₂ = z₁)
          (a₁ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
          (a₂ : (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))) ≅
            (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
          HEq ((a₁.hom ≫ (eqToIso (congrArg
            (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r))) hz.symm)).hom ≫
            a₂.inv) ≫ a₂.hom) a₁.hom := by
        rintro _ _ rfl a₁ a₂; simp
      exact aux (hφx T x) (Z₁.hom.α T x) (Z₂.hom.α T (h.left.φ.hom.app T x)))
    refine ⟨Over.homMk aLeft ha_w, Over.OverMorphism.ext (EtaleSiteHom.ext_α rfl (fun T x => ?_))⟩
    refine heq_of_eq ?_
    change ((F.map aLeft).α T x).hom = (h.left.α T x).hom
    rw [hFα, Functor.mapIso_hom, etaleSiteHom_α_ofComponents]
    have hw1 := hα_eq hw T x
    rw [etaleSiteHom_α_comp, Iso.trans_hom, hFα, hFα] at hw1
    have aux : ∀ {z₁ z₂ : W.V.obj.obj T} (hz : z₂ = z₁)
        (m_h : ((F.obj Z₁.left).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
          ((F.obj Z₂.left).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))))
        (a₁ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
        (a₂ : (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))) ≅
          (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
        HEq (m_h ≫ (U.v.app ⟨T⟩).toFunctor.map a₂.hom) ((U.v.app ⟨T⟩).toFunctor.map a₁.hom) →
        (U.v.app ⟨T⟩).toFunctor.map (a₁.hom ≫ (eqToIso (congrArg
          (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r))) hz.symm)).hom ≫
          a₂.inv) = m_h := by
      rintro _ _ rfl m_h a₁ a₂ hm
      have hm' : m_h ≫ (U.v.app ⟨T⟩).toFunctor.map a₂.hom = (U.v.app ⟨T⟩).toFunctor.map a₁.hom :=
        eq_of_heq hm
      rw [← cancel_mono ((U.v.app ⟨T⟩).toFunctor.map a₂.hom), ← (U.v.app ⟨T⟩).toFunctor.map_comp,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hm']
      simp
    exact aux (hφx T x) (h.left.α T x).hom (Z₁.hom.α T x) (Z₂.hom.α T (h.left.φ.hom.app T x)) hw1⟩
  have : (Over.post F : Over W ⥤ Over (F.obj W)).EssSurj := ⟨fun Z' => by
    have hφ_et : IsEtaleSpaceHom Z'.hom.φ := etaleSiteHom_isEtale_pseudo Z'.hom
    let mapφ : (ofAlgSpace Z'.left.V).toSchPseudofunctor ⟶ (ofAlgSpace W.V).toSchPseudofunctor :=
      CategoryTheory.Pseudofunctor.ofPresheafMap Z'.hom.φ.hom
    let Z : AlgebraicSpaceEtaleObject Y :=
      ⟨Z'.left.V, mapφ.vcomp W.v,
        compositionRepresentableEtale mapφ W.v ((isEtaleSpaceHom_iff _).1 hφ_et) W.isEtale⟩
    let zHom : Z ⟶ W := EtaleSiteHom.ofComponents Z'.hom.φ (fun _ _ => Iso.refl _)
      (fun {_ T'} _ _ => hYthin ⟨T'⟩ _ _ _ _)
    have hFZ_nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : Z'.left.V.obj.obj T),
        (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
          ((F.obj W).v.app ⟨T'⟩).toFunctor.map (Discrete.eqToHom
            (ConcreteCategory.congr_hom (Z'.hom.φ.hom.naturality u) x)) ≫
          (((F.obj W).v).naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x))) := by
      intro T T' u x
      let g' : Y ⟶ X := U.v
      let vW : (ofAlgSpace W.V).toSchPseudofunctor ⟶ Y := W.v
      have hc₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app (mapφ ≫ vW) g' u.toLoc
        (ULift.up (Discrete.mk x))
      have hc₂ := Pseudofunctor.StrongTrans.comp_naturality_hom_app mapφ vW u.toLoc
        (ULift.up (Discrete.mk x))
      have hc₃ := Pseudofunctor.StrongTrans.comp_naturality_hom_app vW g' u.toLoc
        (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x)))
      have ht : ((mapφ.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) =
          Discrete.eqToHom (ConcreteCategory.congr_hom (Z'.hom.φ.hom.naturality u) x) :=
        hthin W.V.obj ⟨T'⟩ _ _ _ _
      calc (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
          = (g'.app ⟨T'⟩).toFunctor.map (((mapφ ≫ vW).naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) ≫
            (g'.naturality u.toLoc).hom.toNatTrans.app _ := hc₁
        _ = (g'.app ⟨T'⟩).toFunctor.map ((vW.app ⟨T'⟩).toFunctor.map
              ((mapφ.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
              (vW.naturality u.toLoc).hom.toNatTrans.app _) ≫
            (g'.naturality u.toLoc).hom.toNatTrans.app _ := by rw [hc₂]; rfl
        _ = (g'.app ⟨T'⟩).toFunctor.map ((vW.app ⟨T'⟩).toFunctor.map
              ((mapφ.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
            ((g'.app ⟨T'⟩).toFunctor.map ((vW.naturality u.toLoc).hom.toNatTrans.app _) ≫
              (g'.naturality u.toLoc).hom.toNatTrans.app _) := by
          rw [(g'.app ⟨T'⟩).toFunctor.map_comp, Category.assoc]
        _ = _ := by rw [ht]; exact congrArg (_ ≫ ·) hc₃.symm
    let eHom : F.obj Z ⟶ Z'.left := EtaleSiteHom.ofComponents (𝟙 Z'.left.V)
      (fun T x => (Z'.hom.α T x).symm)
      (fun {T T'} u x => by
        have hnat := Z'.hom.α_naturality u x
        have hid : ∀ (m : (ULift.up (Discrete.mk (Z'.left.V.obj.map u x)) :
            (ofAlgSpace Z'.left.V).toSchPseudofunctor.obj ⟨T'⟩) ⟶
              ULift.up (Discrete.mk (Z'.left.V.obj.map u x))),
            (Z'.left.v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [hthin Z'.left.V.obj ⟨T'⟩ _ _ m (𝟙 _), (Z'.left.v.app ⟨T'⟩).toFunctor.map_id]
        change (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.map u.toLoc).toFunctor.map (Z'.hom.α T x).inv =
          (Z'.hom.α T' (Z'.left.V.obj.map u x)).inv ≫ (Z'.left.v.app ⟨T'⟩).toFunctor.map _ ≫
            (Z'.left.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
        rw [hid, Category.id_comp, hFZ_nat u x, ← cancel_epi (Z'.hom.α T' (Z'.left.V.obj.map u x)).hom,
          Iso.hom_inv_id_assoc,
          ← cancel_mono ((X.map u.toLoc).toFunctor.map (Z'.hom.α T x).hom),
          Category.assoc, Category.assoc, Category.assoc,
          ← (X.map u.toLoc).toFunctor.map_comp, Iso.inv_hom_id, (X.map u.toLoc).toFunctor.map_id]
        erw [Category.comp_id]
        exact hnat.symm)
    let eInv : Z'.left ⟶ F.obj Z := EtaleSiteHom.ofComponents (𝟙 Z'.left.V)
      (fun T x => Z'.hom.α T x)
      (fun {T T'} u x => by
        have hid : ∀ (m : (ULift.up (Discrete.mk (Z'.left.V.obj.map u x)) :
            (ofAlgSpace Z'.left.V).toSchPseudofunctor.obj ⟨T'⟩) ⟶
              ULift.up (Discrete.mk (Z'.left.V.obj.map u x))),
            ((F.obj Z).v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [hthin Z'.left.V.obj ⟨T'⟩ _ _ m (𝟙 _), ((F.obj Z).v.app ⟨T'⟩).toFunctor.map_id]
        erw [hid, Category.id_comp, hFZ_nat u x]
        exact Z'.hom.α_naturality u x)
    have he_w : eHom ≫ Z'.hom = F.map zHom := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents, hFα,
        Functor.mapIso_hom, etaleSiteHom_α_ofComponents]
      change (Z'.hom.α T x).inv ≫ (Z'.hom.α T x).hom = (U.v.app ⟨T⟩).toFunctor.map (𝟙 _)
      rw [Iso.inv_hom_id, (U.v.app ⟨T⟩).toFunctor.map_id]
      rfl)
    have hα_id : ∀ {A : AlgebraicSpaceEtaleObject X} (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
        (EtaleSiteHom.α (𝟙 A) T x).hom = 𝟙 _ := fun {A} T x => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (𝟙 A : A ⟶ A).iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    refine ⟨Over.mk zHom, ⟨Over.isoMk
      { hom := eHom
        inv := eInv
        hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
          refine heq_of_eq ?_
          rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
            etaleSiteHom_α_ofComponents, hα_id]
          exact Iso.inv_hom_id _)
        inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
          refine heq_of_eq ?_
          rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
            etaleSiteHom_α_ofComponents, hα_id]
          exact Iso.hom_inv_id _) } he_w⟩⟩⟩
  exact {}

/-- Postcomposition by a chart preserves the underlying algebraic space. -/
theorem pseudofunctorChartPostcomp_obj {X : SchPseudofunctor.{u}}
    (U : AlgebraicSpaceEtaleObject X)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :
    (pseudofunctorChartPostcomp U).obj W =
      ⟨W.V, W.v.vcomp U.v, compositionRepresentableEtale W.v U.v W.isEtale U.isEtale⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chartPostcomp_mem_topology_iff {X : SchPseudofunctor.{u}}
    (U : AlgebraicSpaceEtaleObject X)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) (S : Sieve W) :
    S ∈ etaleTopology (ofAlgSpace U.V).toSchPseudofunctor W ↔
      S.functorPushforward (pseudofunctorChartPostcomp U) ∈
        etaleTopology X ((pseudofunctorChartPostcomp U).obj W) := by
  let F := pseudofunctorChartPostcomp U
  have := etalePrecoverage_stableComposition (ofAlgSpace U.V).toSchPseudofunctor
  have := etalePrecoverage_stableBaseChange (ofAlgSpace U.V).toSchPseudofunctor
  have := etalePrecoverage_hasPullbacks (ofAlgSpace U.V).toSchPseudofunctor
  have := etalePrecoverage_hasIsos (ofAlgSpace U.V).toSchPseudofunctor
  have := etalePrecoverage_stableComposition X
  have := etalePrecoverage_stableBaseChange X
  have := etalePrecoverage_hasPullbacks X
  have := etalePrecoverage_hasIsos X
  rw [etaleTopology, etaleTopology,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨R, hR, hRS⟩
    let R' : Presieve (F.obj W) := fun Z' f =>
      ∃ (Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) (a : Z ⟶ W),
        R a ∧ ∃ e : Z' = F.obj Z, f = eqToHom e ≫ F.map a
    refine ⟨R', ⟨?_, ?_⟩, ?_⟩
    · rintro Z' f ⟨Z, a, ha, rfl, rfl⟩
      rw [eqToHom_refl, Category.id_comp]; exact hR.1 a ha
    · intro x
      obtain ⟨Z, a, ha, y, hy⟩ := hR.2 x
      exact ⟨F.obj Z, F.map a, ⟨Z, a, ha, rfl, (Category.id_comp _).symm⟩, y, hy⟩
    · rintro Z' f ⟨Z, a, ha, rfl, rfl⟩
      rw [eqToHom_refl, Category.id_comp]
      exact ⟨Z, a, 𝟙 (F.obj Z), hRS Z a ha, (Category.id_comp _).symm⟩
  · rintro ⟨R', hR', hR'S⟩
    have := pseudofunctorChartPostcomp_over_isEquivalence U W
    let E := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
    let R : Presieve W := fun Z a =>
      ∃ (Z' : AlgebraicSpaceEtaleObject X) (f : Z' ⟶ F.obj W),
        R' f ∧ ∃ (e : F.obj Z ≅ Z'), e.hom ≫ f = F.map a
    refine ⟨R, ⟨fun _ a _ => etaleSiteHom_isEtale_pseudo a, fun x => ?_⟩, ?_⟩
    · obtain ⟨Z', f, hf, y, hy⟩ := hR'.2 x
      let Z := E.inverse.obj (Over.mk f)
      let eOver : (Over.post F).obj Z ≅ Over.mk f := E.counitIso.app (Over.mk f)
      let e : F.obj Z.left ≅ Z' := (Over.forget _).mapIso eOver
      have he : e.hom ≫ f = F.map Z.hom := eOver.hom.w
      refine ⟨Z.left, Z.hom, ⟨Z', f, hf, e, he⟩, Points.map e.inv.φ.hom y, ?_⟩
      have hφ_eq : Z.hom.φ = e.hom.φ ≫ f.φ := (congrArg EtaleSiteHom.φ he).symm
      have hinv : e.inv.φ.hom ≫ e.hom.φ.hom = 𝟙 Z'.V.obj :=
        congrArg InducedCategory.Hom.hom (congrArg EtaleSiteHom.φ e.inv_hom_id)
      calc Points.map Z.hom.φ.hom (Points.map e.inv.φ.hom y)
          = Points.map (e.inv.φ.hom ≫ Z.hom.φ.hom) y := (pointsMap_comp _ _ _).symm
        _ = Points.map ((e.inv.φ.hom ≫ e.hom.φ.hom) ≫ f.φ.hom) y := by rw [hφ_eq]; rfl
        _ = Points.map f.φ.hom y := by rw [hinv, Category.id_comp]
        _ = x := hy
    · rintro Z a ⟨Z', f, hf, e, he⟩
      obtain ⟨Z₀, s, k, hs, hks⟩ := hR'S Z' f hf
      have hOver : (Over.post F).obj (Over.mk a) ⟶ (Over.post F).obj (Over.mk s) :=
        Over.homMk (e.hom ≫ k) (by
          change (e.hom ≫ k) ≫ F.map s = F.map a
          rw [Category.assoc, ← hks, he])
      let l := (Over.post F).preimage hOver
      have hl : l.left ≫ s = a := l.w
      rw [← hl]
      exact S.downward_closed hs l.left

set_option backward.isDefEq.respectTransparency false in
/-- On the slice of `X_et` over an affine étale object `U`, the unit of the associated-sheaf
adjunction at the terminal object is an isomorphism. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_associated_sheaf_unit_iso"]
theorem affineEtaleAssociatedSheafUnitIsIso (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A) :
    IsIso (associatedSheafAdjunction ((structureSheaf X).over U) Over.mkIdTerminal).unit := by
  let Y : StackInGroupoids.{u} := ofAlgSpace U.V
  let U₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := identityChart U.V
  have hunit₀ : IsIso (associatedSheafAdjunction ((structureSheaf Y.toSchPseudofunctor).over U₀)
      Over.mkIdTerminal).unit :=
    affineSlice_associatedSheaf_unit_isIso Y (algebraicSpace_isDeligneMumford U.V) U₀
      ⟨A, hA, ⟨eqToIso (identityChart_underlying U.V) ≪≫ e⟩⟩
  let F := pseudofunctorChartPostcomp U
  have : (Over.post F : Over U₀ ⥤ Over (F.obj U₀)).IsEquivalence :=
    pseudofunctorChartPostcomp_over_isEquivalence U U₀
  let φId : U.V ⟶ U.V := 𝟙 U.V
  let U₀' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨U.V, CategoryTheory.Pseudofunctor.ofPresheafMap φId.hom,
      (isEtaleSpaceHom_iff φId).mp (iso_isEtaleSpaceHom (Iso.refl U.V))⟩
  have hFU₀_nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : U.V.obj.obj T),
      (((F.obj U₀').v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro T T' u x
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      CategoryTheory.Pseudofunctor.ofPresheafMap φId.hom
    let g' : Y.toSchPseudofunctor ⟶ X := U.v
    have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app idY g' u.toLoc
      (ULift.up (Discrete.mk x))
    have ht : (idY.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ :=
      Subsingleton.elim _ _
    change ((idY ≫ g').naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = _
    rw [hc, ht, (g'.app ⟨T'⟩).toFunctor.map_id, Category.id_comp]
    rfl
  have hα_id : ∀ {A : AlgebraicSpaceEtaleObject X} (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α (𝟙 A) T x).hom = 𝟙 _ := fun {A} T x => by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (𝟙 A : A ⟶ A).iso ⟨T⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  let eU₀' : F.obj U₀' ≅ U :=
    { hom := EtaleSiteHom.ofComponents (𝟙 U.V) (fun _ _ => Iso.refl _) (fun {T T'} u x => by
        have ht : ∀ (m : (ULift.up (Discrete.mk (U.V.obj.map u x)) :
            Y.toSchPseudofunctor.obj ⟨T'⟩) ⟶ ULift.up (Discrete.mk (U.V.obj.map u x))),
            (U.v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [Subsingleton.elim m (𝟙 _), (U.v.app ⟨T'⟩).toFunctor.map_id]
        change (((F.obj U₀').v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.map u.toLoc).toFunctor.map (𝟙 _) =
          𝟙 _ ≫ (U.v.app ⟨T'⟩).toFunctor.map _ ≫
            (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
        rw [ht]
        erw [(X.map u.toLoc).toFunctor.map_id, Category.comp_id, Category.id_comp, Category.id_comp,
          hFU₀_nat u x])
      inv := EtaleSiteHom.ofComponents (𝟙 U.V) (fun _ _ => Iso.refl _) (fun {T T'} u x => by
        have ht : ∀ (m : (ULift.up (Discrete.mk (U.V.obj.map u x)) :
            Y.toSchPseudofunctor.obj ⟨T'⟩) ⟶ ULift.up (Discrete.mk (U.V.obj.map u x))),
            ((F.obj U₀').v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [Subsingleton.elim m (𝟙 _), ((F.obj U₀').v.app ⟨T'⟩).toFunctor.map_id]
        change (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.map u.toLoc).toFunctor.map (𝟙 _) =
          𝟙 _ ≫ ((F.obj U₀').v.app ⟨T'⟩).toFunctor.map
              (_ : (ULift.up (Discrete.mk (U.V.obj.map u x)) : Y.toSchPseudofunctor.obj ⟨T'⟩) ⟶
                ULift.up (Discrete.mk (U.V.obj.map u x))) ≫
            (((F.obj U₀').v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
        rw [ht]
        erw [(X.map u.toLoc).toFunctor.map_id, Category.comp_id, Category.id_comp, Category.id_comp,
          hFU₀_nat u x])
      hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
        refine heq_of_eq ?_
        rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
          etaleSiteHom_α_ofComponents, hα_id]
        exact Category.id_comp _)
      inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
        refine heq_of_eq ?_
        rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
          etaleSiteHom_α_ofComponents, hα_id]
        exact Category.id_comp _) }
  let eU₀ : F.obj U₀ ≅ U := F.mapIso (eqToIso (identityChart_eq U.V)) ≪≫ eU₀'
  let eqv : Over U₀ ≌ Over U :=
    (Over.post F : Over U₀ ⥤ Over (F.obj U₀)).asEquivalence.trans (Over.mapIso eU₀)
  let J := (etaleTopology Y.toSchPseudofunctor).over U₀
  let K := (etaleTopology X).over U
  have hmem : ∀ (W : Over U₀) (S : Sieve W),
      S ∈ J W ↔ S.functorPushforward eqv.functor ∈ K (eqv.functor.obj W) := by
    intro W S
    change S ∈ ((etaleTopology Y.toSchPseudofunctor).over U₀) W ↔
      S.functorPushforward eqv.functor ∈ ((etaleTopology X).over U) (eqv.functor.obj W)
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      chartPostcomp_mem_topology_iff U W.left]
    have hEqS : (Sieve.overEquiv (eqv.functor.obj W)) (S.functorPushforward eqv.functor) =
        ((Sieve.overEquiv W) S).functorPushforward F := by
      ext Z' f
      rw [Sieve.overEquiv_iff]
      constructor
      · rintro ⟨Z, s, k, hs, hks⟩
        have hs' : S (Over.homMk s.left rfl : Over.mk (s.left ≫ W.hom) ⟶ W) := by
          have heq : (Over.homMk s.left rfl : Over.mk (s.left ≫ W.hom) ⟶ W) =
              (Over.homMk (𝟙 Z.left) (by simp [s.w]) : Over.mk (s.left ≫ W.hom) ⟶ Z) ≫ s := by
            ext; simp
          exact heq ▸ S.downward_closed hs _
        refine ⟨Z.left, s.left, k.left, (Sieve.overEquiv_iff S s.left).2 hs', ?_⟩
        exact congrArg CommaMorphism.left hks
      · rintro ⟨Z, s, k, hs, hks⟩
        refine ⟨Over.mk (s ≫ W.hom), Over.homMk s rfl,
          Over.homMk k (by
            change k ≫ F.map (s ≫ W.hom) ≫ eU₀.hom = f ≫ (eqv.functor.obj W).hom
            rw [F.map_comp, Category.assoc, ← Category.assoc k, ← hks]
            rfl),
          (Sieve.overEquiv_iff S s).1 hs, Over.OverMorphism.ext hks⟩
    rw [hEqS]
    rfl
  have : eqv.functor.IsCocontinuous J K := ⟨fun {W S} hS => by
    rw [hmem]
    refine K.superset_covering (fun Z' f hf => ?_) hS
    refine ⟨eqv.inverse.obj Z',
      eqv.functor.preimage (eqv.counitIso.hom.app Z' ≫ f),
      eqv.counitIso.inv.app Z', ?_, ?_⟩
    · change S (eqv.functor.map _)
      rw [eqv.functor.map_preimage]
      exact S.downward_closed hf _
    · rw [eqv.functor.map_preimage, Iso.inv_hom_id_app_assoc]⟩
  have : eqv.inverse.IsCocontinuous K J := ⟨fun {W' S} hS => by
    have h1 : S.functorPushforward eqv.functor ∈ K (eqv.functor.obj (eqv.inverse.obj W')) :=
      (hmem _ _).1 hS
    refine K.superset_covering ?_ (K.pullback_stable (eqv.counitIso.inv.app W') h1)
    rintro Z' f ⟨Z, s, k, hs, hks⟩
    change S (eqv.inverse.map f)
    have hfac : eqv.inverse.map f =
        eqv.inverse.map k ≫ eqv.unitIso.inv.app Z ≫ s := by
      apply eqv.functor.map_injective
      simpa using hks
    rw [hfac, ← Category.assoc]
    exact S.downward_closed hs _⟩
  have : eqv.symm.functor.IsCocontinuous K J := ‹eqv.inverse.IsCocontinuous K J›
  have : eqv.functor.IsContinuous J K := eqv.symm.toAdjunction.isContinuous_of_isCocontinuous K J
  have : eqv.inverse.IsContinuous K J := eqv.toAdjunction.isContinuous_of_isCocontinuous J K
  let S_sh := (structureSheaf Y.toSchPseudofunctor).over U₀
  let R_sh := (structureSheaf X).over U
  have hYsheaf := structurePresheaf_isSheaf_gen Y.toSchPseudofunctor
  have hXsheaf := structurePresheaf_isSheaf_gen X
  let pIso : (Over.forget U₀).op ⋙ structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat ≅
      (eqv.functor ⋙ Over.forget U).op ⋙ structurePresheaf X ⋙ forget₂ CommRingCat RingCat :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      dsimp; rw [Category.id_comp, Category.comp_id]; rfl)
  let φIso : S_sh ≅ (eqv.functor.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R_sh :=
    ObjectProperty.isoMk _
      (Functor.isoWhiskerLeft (Over.forget U₀).op (isoSheafify _ hYsheaf).symm ≪≫
        pIso ≪≫
        Functor.isoWhiskerLeft (eqv.functor ⋙ Over.forget U).op (isoSheafify _ hXsheaf))
  exact isIso_unit_of_site_equiv eqv S_sh R_sh φIso Over.mkIdTerminal Over.mkIdTerminal


private abbrev idAlgSpaceChart (V : AlgSpace.{u}) := identityChart V

private noncomputable def slicePostcompComparison (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) :
    (HodgeAtoms.Stack.pseudofunctorChartPostcomp U).obj (idAlgSpaceChart U.V) ⟶ U :=
  (HodgeAtoms.Stack.pseudofunctorChartPostcomp U).map (eqToHom (identityChart_eq U.V)) ≫
    ⟨𝟙 U.V, Iso.refl _⟩

private noncomputable def slicePostcompOver (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) :
    Over (idAlgSpaceChart U.V) ⥤ Over U :=
  Over.post (HodgeAtoms.Stack.pseudofunctorChartPostcomp U) ⋙
    Over.map (slicePostcompComparison X U)

private lemma slicePostcompOver_isEquivalence (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) :
    (slicePostcompOver X U).IsEquivalence := by
  haveI : IsIso (slicePostcompComparison X U) := by
    unfold slicePostcompComparison
    let U₀' : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨U.V, CategoryTheory.Pseudofunctor.ofPresheafMap ((𝟙 U.V : U.V ⟶ U.V).hom),
        (isEtaleSpaceHom_iff (𝟙 U.V)).mp (iso_isEtaleSpaceHom (Iso.refl U.V))⟩
    let f : (HodgeAtoms.Stack.pseudofunctorChartPostcomp U).obj U₀' ⟶ U :=
      ⟨𝟙 U.V, Iso.refl _⟩
    haveI : IsIso (EtaleSiteHom.φ f) := by
      change IsIso (𝟙 U.V)
      infer_instance
    haveI : IsIso f := etaleSiteHom_isIso_of_underlying_isIso f
    change IsIso ((HodgeAtoms.Stack.pseudofunctorChartPostcomp U).map
      (eqToHom (identityChart_eq U.V)) ≫ f)
    infer_instance
  haveI : (Over.post (HodgeAtoms.Stack.pseudofunctorChartPostcomp U) :
      Over (idAlgSpaceChart U.V) ⥤
        Over ((HodgeAtoms.Stack.pseudofunctorChartPostcomp U).obj
          (idAlgSpaceChart U.V))).IsEquivalence :=
    pseudofunctorChartPostcomp_over_isEquivalence U _
  change ((Over.post (HodgeAtoms.Stack.pseudofunctorChartPostcomp U)) ⋙
    Over.map (slicePostcompComparison X U)).IsEquivalence
  infer_instance

private lemma overEtale_coverPreserving
    {X₁ X₂ : SchPseudofunctor.{u}}
    {U₁ : AlgebraicSpaceEtaleObject X₁} {U₂ : AlgebraicSpaceEtaleObject X₂}
    (eqv : Over U₁ ≌ Over U₂)
    (eV : ∀ Z : Over U₁, Z.left.V ≅ (eqv.functor.obj Z).left.V)
    (heV : ∀ {Z₁ Z₂ : Over U₁} (f : Z₁ ⟶ Z₂),
      EtaleSiteHom.φ f.left ≫ (eV Z₂).hom =
        (eV Z₁).hom ≫ EtaleSiteHom.φ (eqv.functor.map f).left)
    {Z : Over U₁} {S : Sieve Z}
    (hS : S ∈ ((etaleTopology X₁).over U₁) Z) :
    S.functorPushforward eqv.functor ∈ ((etaleTopology X₂).over U₂) (eqv.functor.obj Z) := by
  have : (etalePrecoverage X₁).IsStableUnderComposition := etalePrecoverage_stableComposition X₁
  have : (etalePrecoverage X₁).IsStableUnderBaseChange := etalePrecoverage_stableBaseChange X₁
  have : (etalePrecoverage X₁).HasPullbacks := etalePrecoverage_hasPullbacks X₁
  have : (etalePrecoverage X₁).HasIsos := etalePrecoverage_hasIsos X₁
  have hS' : Sieve.overEquiv Z S ∈ (etalePrecoverage X₁).toGrothendieck Z.left :=
    (GrothendieckTopology.mem_over_iff _ _).1 hS
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS'
  obtain ⟨R, hR, hRS⟩ := hS'
  rw [GrothendieckTopology.mem_over_iff]
  let R' : Presieve (eqv.functor.obj Z).left := fun Y g =>
    ∃ (W' : AlgebraicSpaceEtaleObject X₁) (f : W' ⟶ Z.left) (_ : R f)
      (hY : Y = (eqv.functor.obj (Over.mk (f ≫ Z.hom))).left),
      g = eqToHom hY ≫ (eqv.functor.map (Over.homMk f rfl : Over.mk (f ≫ Z.hom) ⟶ Z)).left
  have hR'_mem : R' ∈ etalePrecoverage X₂ (eqv.functor.obj Z).left := by
    refine ⟨?_, ?_⟩
    · rintro Y g -
      exact etaleSiteHom_isEtale_forPseudofunctor (X := X₂) g
    · intro x
      obtain ⟨W', f, hf, y, hy⟩ := hR.2 (Points.map (eV Z).inv.hom x)
      let f' : Over.mk (f ≫ Z.hom) ⟶ Z := Over.homMk f rfl
      refine ⟨(eqv.functor.obj (Over.mk (f ≫ Z.hom))).left, (eqv.functor.map f').left,
        ⟨W', f, hf, rfl, (Category.id_comp _).symm⟩,
        Points.map (eV (Over.mk (f ≫ Z.hom))).hom.hom y, ?_⟩
      rw [← pointsMap_comp]
      have hφ : (eV (Over.mk (f ≫ Z.hom))).hom.hom ≫ (EtaleSiteHom.φ (eqv.functor.map f').left).hom =
          (EtaleSiteHom.φ f).hom ≫ (eV Z).hom.hom :=
        congrArg InducedCategory.Hom.hom (heV f').symm
      rw [hφ, pointsMap_comp, hy, ← pointsMap_comp]
      have he : (eV Z).inv.hom ≫ (eV Z).hom.hom = 𝟙 _ :=
        congrArg InducedCategory.Hom.hom (eV Z).inv_hom_id
      rw [he, pointsMap_id]
  refine (etaleTopology X₂).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hR'_mem)
  intro Y g hg
  obtain ⟨Y', a, b, ⟨W', f, hf, rfl, hb⟩, rfl⟩ := hg
  rw [Sieve.overEquiv_iff, hb, eqToHom_refl, Category.id_comp]
  let f' : Over.mk (f ≫ Z.hom) ⟶ Z := Over.homMk f rfl
  refine ⟨Over.mk (f ≫ Z.hom), f', Over.homMk a (by
    show a ≫ (eqv.functor.obj (Over.mk (f ≫ Z.hom))).hom =
      (a ≫ (eqv.functor.map f').left) ≫ (eqv.functor.obj Z).hom
    rw [Category.assoc, Over.w (eqv.functor.map f')]), ?_, rfl⟩
  rw [← Sieve.overEquiv_iff]
  exact hRS _ _ hf

private lemma isContinuous_of_equiv_coverPreserving
    {C : Type (u + 1)} [SmallCategory C] {D : Type (u + 1)} [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (eqv : C ≌ D)
    (hcov : ∀ {Z : C} {S : Sieve Z}, S ∈ J Z → S.functorPushforward eqv.functor ∈ K (eqv.functor.obj Z)) :
    eqv.functor.IsContinuous J K :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed K eqv.functor fun _ =>
      ⟨eqv.inverse.obj _, eqv.counitIso.app _⟩)
    ⟨fun hS => hcov hS⟩

private lemma associatedSheaf_cechH1_transport
    {C : Type (u + 1)} [SmallCategory C] {D : Type (u + 1)} [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (eqv : C ≌ D)
    [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J]
    {R₀ : Sheaf J RingCat.{u + 1}} {R : Sheaf K RingCat.{u + 1}}
    (α : R₀ ≅ (eqv.functor.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R)
    {T₀ : C} (hT₀ : IsTerminal T₀) {T : D} (hT : IsTerminal T)
    {V₀ : C} {V : D} (eV : eqv.functor.obj V₀ ≅ V)
    (hvanish : ∀ (M₀ : ModuleCat.{u + 1} (R₀.obj.obj (op T₀)))
      (c₀ : ∀ (W₀ : C) (_w₁ _w₂ : W₀ ⟶ V₀),
        ((associatedSheafFunctor R₀ hT₀).obj M₀).val.obj (op W₀)),
      (∀ {W' W : C} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V₀),
        ((associatedSheafFunctor R₀ hT₀).obj M₀).val.presheaf.map g.op (c₀ W w₁ w₂) =
          c₀ W' (g ≫ w₁) (g ≫ w₂)) →
      (∀ (W : C) (w₁ w₂ w₃ : W ⟶ V₀), c₀ W w₁ w₂ + c₀ W w₂ w₃ = c₀ W w₁ w₃) →
      ∃ k₀ : ((associatedSheafFunctor R₀ hT₀).obj M₀).val.obj (op V₀),
        ∀ (W : C) (w₁ w₂ : W ⟶ V₀),
          ((associatedSheafFunctor R₀ hT₀).obj M₀).val.presheaf.map w₁.op k₀ -
          ((associatedSheafFunctor R₀ hT₀).obj M₀).val.presheaf.map w₂.op k₀ = c₀ W w₁ w₂)
    (M : ModuleCat.{u + 1} (R.obj.obj (op T)))
    (c : ∀ (W : D) (_w₁ _w₂ : W ⟶ V),
      ((associatedSheafFunctor R hT).obj M).val.obj (op W))
    (hnat : ∀ {W' W : D} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V),
      ((associatedSheafFunctor R hT).obj M).val.presheaf.map g.op (c W w₁ w₂) =
        c W' (g ≫ w₁) (g ≫ w₂))
    (hcoc : ∀ (W : D) (w₁ w₂ w₃ : W ⟶ V), c W w₁ w₂ + c W w₂ w₃ = c W w₁ w₃) :
    ∃ kV : ((associatedSheafFunctor R hT).obj M).val.obj (op V),
      ∀ (W : D) (w₁ w₂ : W ⟶ V),
        ((associatedSheafFunctor R hT).obj M).val.presheaf.map w₁.op kV -
        ((associatedSheafFunctor R hT).obj M).val.presheaf.map w₂.op kV = c W w₁ w₂ := by
  let αHom (Z : Cᵒᵖ) : R₀.obj.obj Z ⟶ R.obj.obj (op (eqv.functor.obj Z.unop)) := α.hom.hom.app Z
  let αInv (Z : Cᵒᵖ) : R.obj.obj (op (eqv.functor.obj Z.unop)) ⟶ R₀.obj.obj Z := α.inv.hom.app Z
  have hα_hi : ∀ Z : Cᵒᵖ, αHom Z ≫ αInv Z = 𝟙 (R₀.obj.obj Z) := fun Z =>
    congrArg (fun t => t.hom.app Z) α.hom_inv_id
  have hα_ih : ∀ Z : Cᵒᵖ, αInv Z ≫ αHom Z = 𝟙 (R.obj.obj (op (eqv.functor.obj Z.unop))) := fun Z =>
    congrArg (fun t => t.hom.app Z) α.inv_hom_id
  have hαInv_nat : ∀ {Z₁ Z₂ : Cᵒᵖ} (g : Z₁ ⟶ Z₂),
      R.obj.map (eqv.functor.map g.unop).op ≫ αInv Z₂ = αInv Z₁ ≫ R₀.obj.map g := fun g =>
    α.inv.hom.naturality g
  let β : R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{u + 1} K J).obj R₀ :=
    { hom :=
        { app := fun W =>
            let cW : eqv.functor.obj (eqv.inverse.obj W.unop) ⟶ W.unop := eqv.counit.app W.unop
            R.obj.map cW.op ≫ αInv (op (eqv.inverse.obj W.unop))
          naturality := fun {W₁ W₂} f => by
            let c₁ : eqv.functor.obj (eqv.inverse.obj W₁.unop) ⟶ W₁.unop := eqv.counit.app W₁.unop
            let c₂ : eqv.functor.obj (eqv.inverse.obj W₂.unop) ⟶ W₂.unop := eqv.counit.app W₂.unop
            have hc : eqv.functor.map (eqv.inverse.map f.unop) ≫ c₁ = c₂ ≫ f.unop :=
              eqv.counit.naturality f.unop
            change R.obj.map f ≫ (R.obj.map c₂.op ≫ αInv (op (eqv.inverse.obj W₂.unop))) =
              (R.obj.map c₁.op ≫ αInv (op (eqv.inverse.obj W₁.unop))) ≫
                R₀.obj.map (eqv.inverse.map f.unop).op
            rw [← Category.assoc, ← R.obj.map_comp]
            have hcomp : f ≫ c₂.op = (c₂ ≫ f.unop).op := rfl
            rw [hcomp, ← hc, op_comp, R.obj.map_comp, Category.assoc]
            refine (congrArg (R.obj.map c₁.op ≫ ·)
              (hαInv_nat (eqv.inverse.map f.unop).op)).trans ?_
            rw [Category.assoc] } }
  have H₁ : Functor.whiskerRight (NatTrans.op eqv.counit) R.obj =
      β.hom ≫ eqv.inverse.op.whiskerLeft α.hom.hom := by
    apply NatTrans.ext
    funext W
    let cW : eqv.functor.obj (eqv.inverse.obj W.unop) ⟶ W.unop := eqv.counit.app W.unop
    change R.obj.map cW.op =
      (R.obj.map cW.op ≫ αInv (op (eqv.inverse.obj W.unop))) ≫ αHom (op (eqv.inverse.obj W.unop))
    rw [Category.assoc, hα_ih, Category.comp_id]
  have H₂ : α.hom.hom ≫ eqv.functor.op.whiskerLeft β.hom ≫
      Functor.whiskerRight (NatTrans.op eqv.unit) R₀.obj = 𝟙 R₀.obj := by
    apply NatTrans.ext
    funext Z
    let cFZ : eqv.functor.obj (eqv.inverse.obj (eqv.functor.obj Z.unop)) ⟶ eqv.functor.obj Z.unop :=
      eqv.counit.app (eqv.functor.obj Z.unop)
    change αHom Z ≫ (R.obj.map cFZ.op ≫ αInv (op (eqv.inverse.obj (eqv.functor.obj Z.unop)))) ≫
        R₀.obj.map (eqv.unit.app Z.unop).op = 𝟙 (R₀.obj.obj Z)
    rw [Category.assoc]
    have hnat_u : R.obj.map (eqv.functor.map (eqv.unit.app Z.unop)).op ≫ αInv Z =
        αInv (op (eqv.inverse.obj (eqv.functor.obj Z.unop))) ≫
          R₀.obj.map (eqv.unit.app Z.unop).op :=
      hαInv_nat (eqv.unit.app Z.unop).op
    rw [← hnat_u, ← Category.assoc (R.obj.map cFZ.op), ← R.obj.map_comp, ← op_comp]
    have htri : eqv.functor.map (eqv.unit.app Z.unop) ≫ cFZ = 𝟙 (eqv.functor.obj Z.unop) :=
      eqv.functor_unit_comp Z.unop
    rw [htri]
    change αHom Z ≫ R.obj.map (𝟙 (op (eqv.functor.obj Z.unop))) ≫ αInv Z = 𝟙 (R₀.obj.obj Z)
    rw [R.obj.map_id, Category.id_comp, hα_hi]
  let eMod : SheafOfModules.{u + 1} R ≌ SheafOfModules.{u + 1} R₀ :=
    SheafOfModules.pushforwardPushforwardEquivalence eqv α.hom β H₁ H₂
  let hFT₀ : IsTerminal (eqv.functor.obj T₀) :=
    IsTerminal.ofUniqueHom (fun W => (eqv.counitIso.app W).inv ≫
      eqv.functor.map (hT₀.from (eqv.inverse.obj W))) (fun W m => by
        let eW : eqv.functor.obj (eqv.inverse.obj W) ≅ W := eqv.counitIso.app W
        change m = eW.inv ≫ eqv.functor.map (hT₀.from (eqv.inverse.obj W))
        rw [Iso.eq_inv_comp]
        have hm := hT₀.hom_ext (eqv.functor.preimage (eW.hom ≫ m))
          (hT₀.from (eqv.inverse.obj W))
        rw [← hm, eqv.functor.map_preimage])
  let eT : eqv.functor.obj T₀ ≅ T := hFT₀.uniqueUpToIso hT
  let rIso : R₀.obj.obj (op T₀) ≅ R.obj.obj (op T) :=
    { hom := αHom (op T₀) ≫ R.obj.map eT.inv.op
      inv := R.obj.map eT.hom.op ≫ αInv (op T₀)
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc (R.obj.map eT.inv.op), ← R.obj.map_comp, ← op_comp,
          eT.hom_inv_id, op_id, R.obj.map_id, Category.id_comp, hα_hi]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (αInv (op T₀)), hα_ih, Category.id_comp,
          ← R.obj.map_comp, ← op_comp, eT.inv_hom_id, op_id, R.obj.map_id] }
  let rEquiv : R₀.obj.obj (op T₀) ≃+* R.obj.obj (op T) := rIso.ringCatIsoToRingEquiv
  let eRing : ModuleCat.{u + 1} (R.obj.obj (op T)) ≌ ModuleCat.{u + 1} (R₀.obj.obj (op T₀)) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv rEquiv
  let adj₁ := eRing.symm.toAdjunction.comp (associatedSheafAdjunction R hT)
  let adj₂ := (associatedSheafAdjunction R₀ hT₀).comp eMod.symm.toAdjunction
  let natR : SheafOfModules.evaluation R (op T) ⋙ eRing.functor ≅
      eMod.functor ⋙ SheafOfModules.evaluation R₀ (op T₀) :=
    NatIso.ofComponents (fun F =>
      let A1 : ModuleCat.{u + 1} (R₀.obj.obj (op T₀)) :=
        (SheafOfModules.evaluation R (op T) ⋙ eRing.functor).obj F
      let A2 : ModuleCat.{u + 1} (R₀.obj.obj (op T₀)) :=
        (eMod.functor ⋙ SheafOfModules.evaluation R₀ (op T₀)).obj F
      have hring : ∀ r : R₀.obj.obj (op T₀),
          (R.obj.map eT.hom.op).hom (rIso.hom.hom r) = (αHom (op T₀)).hom r := fun r => by
        have hc : R.obj.map eT.inv.op ≫ R.obj.map eT.hom.op = 𝟙 _ := by
          rw [← R.obj.map_comp, ← op_comp, eT.hom_inv_id, op_id, R.obj.map_id]
        exact congrArg (fun g : R.obj.obj (op (eqv.functor.obj T₀)) ⟶ _ =>
          g.hom ((αHom (op T₀)).hom r)) hc
      have hring_inv : ∀ r : R₀.obj.obj (op T₀),
          (R.obj.map eT.inv.op).hom ((αHom (op T₀)).hom r) = rIso.hom.hom r := fun _ => rfl
      let mkHom {X₁ X₂ : ModuleCat.{u + 1} (R₀.obj.obj (op T₀))} (toFun : X₁ → X₂)
          (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
          (hsmul : ∀ (r : R₀.obj.obj (op T₀)) (x : X₁), toFun (r • x) = r • toFun x) : X₁ ⟶ X₂ :=
        ModuleCat.ofHom { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
      { hom := mkHom (X₁ := A1) (X₂ := A2)
          (fun x => F.val.map eT.hom.op x)
          (fun x y => map_add (F.val.map eT.hom.op).hom x y)
          (fun r x => by
            let x' : F.val.obj (op T) := x
            change F.val.map eT.hom.op ((rIso.hom.hom r) • x') =
              ((αHom (op T₀)).hom r) • (F.val.map eT.hom.op x')
            refine ((F.val.map eT.hom.op).hom.map_smul (rIso.hom.hom r) x').trans ?_
            change ((R.obj.map eT.hom.op).hom (rIso.hom.hom r)) • (F.val.map eT.hom.op x') = _
            rw [hring r])
        inv := mkHom (X₁ := A2) (X₂ := A1)
          (fun y => F.val.map eT.inv.op y)
          (fun x y => map_add (F.val.map eT.inv.op).hom x y)
          (fun r y => by
            let y' : F.val.obj (op (eqv.functor.obj T₀)) := y
            change F.val.map eT.inv.op (((αHom (op T₀)).hom r) • y') =
              (rIso.hom.hom r) • (F.val.map eT.inv.op y')
            refine ((F.val.map eT.inv.op).hom.map_smul ((αHom (op T₀)).hom r) y').trans ?_
            change ((R.obj.map eT.inv.op).hom ((αHom (op T₀)).hom r)) • (F.val.map eT.inv.op y') = _
            rw [hring_inv r])
        hom_inv_id := by
          ext x
          let x' : F.val.obj (op T) := x
          change F.val.map eT.inv.op (F.val.map eT.hom.op x') = x'
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, eT.inv_hom_id, op_id]
          change F.val.presheaf.map (𝟙 (op T)) x' = x'
          rw [F.val.presheaf.map_id]
          rfl
        inv_hom_id := by
          ext y
          let y' : F.val.obj (op (eqv.functor.obj T₀)) := y
          change F.val.map eT.hom.op (F.val.map eT.inv.op y') = y'
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, eT.hom_inv_id, op_id]
          change F.val.presheaf.map (𝟙 (op (eqv.functor.obj T₀))) y' = y'
          rw [F.val.presheaf.map_id]
          rfl })
      (fun {F₁ F₂} f => by
        ext x
        exact (PresheafOfModules.naturality_apply f.val eT.hom.op x).symm)
  let natL : eRing.inverse ⋙ associatedSheafFunctor R hT ≅
      associatedSheafFunctor R₀ hT₀ ⋙ eMod.inverse :=
    adj₁.leftAdjointUniq (adj₂.ofNatIsoRight natR.symm)
  let M₀ : ModuleCat.{u + 1} (R₀.obj.obj (op T₀)) := eRing.functor.obj M
  let KR := (associatedSheafFunctor R hT).obj M
  let K₀ := (associatedSheafFunctor R₀ hT₀).obj M₀
  let eK_inv : KR ≅ eMod.inverse.obj K₀ :=
    (associatedSheafFunctor R hT).mapIso (eRing.unitIso.app M) ≪≫ natL.app M₀
  let eK : eMod.functor.obj KR ≅ K₀ :=
    eMod.functor.mapIso eK_inv ≪≫ eMod.counitIso.app K₀
  let φK (Z : C) : KR.val.obj (op (eqv.functor.obj Z)) →+ K₀.val.obj (op Z) :=
    (eK.hom.val.app (op Z)).hom.toAddMonoidHom
  let ψK (Z : C) : K₀.val.obj (op Z) →+ KR.val.obj (op (eqv.functor.obj Z)) :=
    (eK.inv.val.app (op Z)).hom.toAddMonoidHom
  have hφψ : ∀ (Z : C) (x : KR.val.obj (op (eqv.functor.obj Z))), ψK Z (φK Z x) = x := fun Z x =>
    congrArg (fun g => g.val.app (op Z) x) eK.hom_inv_id
  have hψφ : ∀ (Z : C) (y : K₀.val.obj (op Z)), φK Z (ψK Z y) = y := fun Z y =>
    congrArg (fun g => g.val.app (op Z) y) eK.inv_hom_id
  have hφnat : ∀ {Z' Z : C} (g : Z' ⟶ Z) (x : KR.val.obj (op (eqv.functor.obj Z))),
      φK Z' (KR.val.presheaf.map (eqv.functor.map g).op x) = K₀.val.presheaf.map g.op (φK Z x) :=
    fun {Z' Z} g x => PresheafOfModules.naturality_apply eK.hom.val g.op x
  have hψnat : ∀ {Z' Z : C} (g : Z' ⟶ Z) (y : K₀.val.obj (op Z)),
      ψK Z' (K₀.val.presheaf.map g.op y) = KR.val.presheaf.map (eqv.functor.map g).op (ψK Z y) :=
    fun {Z' Z} g y => PresheafOfModules.naturality_apply eK.inv.val g.op y
  let c₀ (W₀ : C) (w₁ w₂ : W₀ ⟶ V₀) : K₀.val.obj (op W₀) :=
    φK W₀ (c (eqv.functor.obj W₀) (eqv.functor.map w₁ ≫ eV.hom) (eqv.functor.map w₂ ≫ eV.hom))
  have hnat₀ : ∀ {W' W : C} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V₀),
      K₀.val.presheaf.map g.op (c₀ W w₁ w₂) = c₀ W' (g ≫ w₁) (g ≫ w₂) := by
    intro W' W g w₁ w₂
    dsimp only [c₀]
    rw [← hφnat, hnat]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have hcoc₀ : ∀ (W : C) (w₁ w₂ w₃ : W ⟶ V₀), c₀ W w₁ w₂ + c₀ W w₂ w₃ = c₀ W w₁ w₃ := by
    intro W w₁ w₂ w₃
    dsimp only [c₀]
    rw [← map_add, hcoc]
  obtain ⟨k₀, hk₀⟩ := hvanish M₀ c₀ hnat₀ hcoc₀
  let kV : KR.val.obj (op V) := KR.val.presheaf.map eV.inv.op (ψK V₀ k₀)
  refine ⟨kV, fun W w₁ w₂ => ?_⟩
  let W₀ : C := eqv.inverse.obj W
  let eW : eqv.functor.obj W₀ ≅ W := eqv.counitIso.app W
  let u₁ : W₀ ⟶ V₀ := eqv.functor.preimage (eW.hom ≫ w₁ ≫ eV.inv)
  let u₂ : W₀ ⟶ V₀ := eqv.functor.preimage (eW.hom ≫ w₂ ≫ eV.inv)
  have hu₁ : eqv.functor.map u₁ ≫ eV.hom = eW.hom ≫ w₁ := by
    simp [u₁]
  have hu₂ : eqv.functor.map u₂ ≫ eV.hom = eW.hom ≫ w₂ := by
    simp [u₂]
  have hpull_kV : ∀ (w : W ⟶ V) (u : W₀ ⟶ V₀),
      eqv.functor.map u ≫ eV.hom = eW.hom ≫ w →
      KR.val.presheaf.map (eW.hom ≫ w).op kV = ψK W₀ (K₀.val.presheaf.map u.op k₀) := by
    intro w u hu
    rw [hψnat]
    dsimp only [kV]
    change (KR.val.presheaf.map eV.inv.op ≫ KR.val.presheaf.map (eW.hom ≫ w).op) (ψK V₀ k₀) = _
    rw [← KR.val.presheaf.map_comp, ← op_comp, ← hu, Category.assoc, eV.hom_inv_id, Category.comp_id]
  have hstep : KR.val.presheaf.map eW.hom.op
      (KR.val.presheaf.map w₁.op kV - KR.val.presheaf.map w₂.op kV) =
      KR.val.presheaf.map eW.hom.op (c W w₁ w₂) := by
    rw [map_sub]
    have h1 : KR.val.presheaf.map eW.hom.op (KR.val.presheaf.map w₁.op kV) =
        KR.val.presheaf.map (eW.hom ≫ w₁).op kV := by
      rw [op_comp, KR.val.presheaf.map_comp]; rfl
    have h2 : KR.val.presheaf.map eW.hom.op (KR.val.presheaf.map w₂.op kV) =
        KR.val.presheaf.map (eW.hom ≫ w₂).op kV := by
      rw [op_comp, KR.val.presheaf.map_comp]; rfl
    have hsub : ψK W₀ (K₀.val.presheaf.map u₁.op k₀) - ψK W₀ (K₀.val.presheaf.map u₂.op k₀) =
        ψK W₀ (K₀.val.presheaf.map u₁.op k₀ - K₀.val.presheaf.map u₂.op k₀) :=
      (map_sub (ψK W₀) _ _).symm
    rw [h1, h2, hpull_kV w₁ u₁ hu₁, hpull_kV w₂ u₂ hu₂]
    refine hsub.trans ?_
    exact (congrArg (ψK W₀) (hk₀ W₀ u₁ u₂)).trans (by dsimp only [c₀]; rw [hφψ, hu₁, hu₂, ← hnat])
  have hcancel : ∀ x y : KR.val.obj (op W),
      KR.val.presheaf.map eW.hom.op x = KR.val.presheaf.map eW.hom.op y → x = y := by
    intro x y hxy
    have hx : KR.val.presheaf.map eW.inv.op (KR.val.presheaf.map eW.hom.op x) = x := by
      change (KR.val.presheaf.map eW.hom.op ≫ KR.val.presheaf.map eW.inv.op) x = x
      rw [← KR.val.presheaf.map_comp, ← op_comp, eW.inv_hom_id, op_id, KR.val.presheaf.map_id]; rfl
    have hy : KR.val.presheaf.map eW.inv.op (KR.val.presheaf.map eW.hom.op y) = y := by
      change (KR.val.presheaf.map eW.hom.op ≫ KR.val.presheaf.map eW.inv.op) y = y
      rw [← KR.val.presheaf.map_comp, ← op_comp, eW.inv_hom_id, op_id, KR.val.presheaf.map_id]; rfl
    rw [← hx, ← hy, hxy]
  exact hcancel _ _ hstep

/-- On the slice of `X_et` over an affine étale object `U`, every natural 1-cocycle of an
associated sheaf of modules on a single affine cover of the terminal is a coboundary. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_associated_sheaf_cech_h1_vanish"]
theorem affineEtaleAssociatedSheafCechH1Vanish (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (_hA : IsAffine A)
    (_e : U.V ≅ AlgSpace.ofScheme.obj A)
    (V : Over U) (_hVaff : IsAffineEtaleObject V.left)
    (_hVcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U)))
    (M : ModuleCat.{u + 1} (((structureSheaf X).over U).obj.obj (op (Over.mk (𝟙 U)))))
    (c : ∀ (W : Over U) (_w₁ _w₂ : W ⟶ V),
      ((associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal).obj M).val.obj
        (op W))
    (_hnat : ∀ {W' W : Over U} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V),
      ((associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal).obj M).val.presheaf.map
        g.op (c W w₁ w₂) = c W' (g ≫ w₁) (g ≫ w₂))
    (_hcoc : ∀ (W : Over U) (w₁ w₂ w₃ : W ⟶ V),
      c W w₁ w₂ + c W w₂ w₃ = c W w₁ w₃) :
    ∃ kV : ((associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal).obj M).val.obj
        (op V),
      ∀ (W : Over U) (w₁ w₂ : W ⟶ V),
        ((associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal).obj M).val.presheaf.map
          w₁.op kV -
        ((associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal).obj M).val.presheaf.map
          w₂.op kV = c W w₁ w₂ := by
  let Y : StackInGroupoids.{u} := ofAlgSpace U.V
  have hY : IsDeligneMumford Y := algebraicSpace_isDeligneMumford U.V
  let U₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := idAlgSpaceChart U.V
  have hU₀ : IsAffineEtaleObject U₀ :=
    ⟨A, _hA, ⟨eqToIso (identityChart_underlying U.V) ≪≫ _e⟩⟩
  let G : Over U₀ ⥤ Over U := slicePostcompOver X U
  have : G.IsEquivalence := slicePostcompOver_isEquivalence X U
  let eqv : Over U₀ ≌ Over U := G.asEquivalence
  have hcov_fwd : ∀ {Z : Over U₀} {S : Sieve Z},
      S ∈ ((etaleTopology Y.toSchPseudofunctor).over U₀) Z →
      S.functorPushforward eqv.functor ∈ ((etaleTopology X).over U) (eqv.functor.obj Z) :=
    fun hS => overEtale_coverPreserving eqv (fun Z => Iso.refl Z.left.V)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) hS
  have hcov_bwd : ∀ {W : Over U} {S : Sieve W},
      S ∈ ((etaleTopology X).over U) W →
      S.functorPushforward eqv.symm.functor ∈
        ((etaleTopology Y.toSchPseudofunctor).over U₀) (eqv.symm.functor.obj W) := by
    let eV_bwd : ∀ W : Over U, W.left.V ≅ (eqv.symm.functor.obj W).left.V := fun W =>
      { hom := EtaleSiteHom.φ (eqv.counitIso.inv.app W).left
        inv := EtaleSiteHom.φ (eqv.counitIso.hom.app W).left
        hom_inv_id := congrArg (fun k : W ⟶ W => EtaleSiteHom.φ k.left) (eqv.counitIso.inv_hom_id_app W)
        inv_hom_id := congrArg (fun k : G.obj (eqv.inverse.obj W) ⟶ _ => EtaleSiteHom.φ k.left)
          (eqv.counitIso.hom_inv_id_app W) }
    have heV_bwd : ∀ {W₁ W₂ : Over U} (f : W₁ ⟶ W₂),
        EtaleSiteHom.φ f.left ≫ (eV_bwd W₂).hom =
          (eV_bwd W₁).hom ≫ EtaleSiteHom.φ (eqv.symm.functor.map f).left := by
      intro W₁ W₂ f
      exact congrArg (fun k => EtaleSiteHom.φ k.left) (eqv.counitIso.inv.naturality f)
    intro W S hS
    exact overEtale_coverPreserving eqv.symm eV_bwd heV_bwd hS
  have : eqv.functor.IsContinuous ((etaleTopology Y.toSchPseudofunctor).over U₀)
      ((etaleTopology X).over U) :=
    isContinuous_of_equiv_coverPreserving eqv hcov_fwd
  have : eqv.inverse.IsContinuous ((etaleTopology X).over U)
      ((etaleTopology Y.toSchPseudofunctor).over U₀) :=
    isContinuous_of_equiv_coverPreserving eqv.symm hcov_bwd
  let isoX := (CategoryTheory.isoSheafify (etaleTopology X)
    (structurePresheaf_isSheaf_gen X)).symm
  let isoY := (CategoryTheory.isoSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf_isSheaf_gen Y.toSchPseudofunctor)).symm
  let OX : (AlgebraicSpaceEtaleObject X)ᵒᵖ ⥤ RingCat.{u + 1} := (structureSheaf X).obj
  let OY : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ RingCat.{u + 1} :=
    (structureSheaf Y.toSchPseudofunctor).obj
  let PX : (AlgebraicSpaceEtaleObject X)ᵒᵖ ⥤ RingCat.{u + 1} :=
    structurePresheaf X ⋙ forget₂ CommRingCat RingCat
  let PY : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ RingCat.{u + 1} :=
    structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
  let αObj : ((structureSheaf Y.toSchPseudofunctor).over U₀).obj ≅
      ((eqv.functor.sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology Y.toSchPseudofunctor).over U₀) ((etaleTopology X).over U)).obj
        ((structureSheaf X).over U)).obj :=
    NatIso.ofComponents
      (fun Z =>
        let eY : OY.obj (op Z.unop.left) ≅ PY.obj (op Z.unop.left) := isoY.app (op Z.unop.left)
        let eX : OX.obj (op (eqv.functor.obj Z.unop).left) ≅ PY.obj (op Z.unop.left) :=
          isoX.app (op (eqv.functor.obj Z.unop).left)
        eY ≪≫ eX.symm)
      (fun {Z₁ Z₂} f => by
        let iY₁ : OY.obj (op Z₁.unop.left) ⟶ PY.obj (op Z₁.unop.left) := isoY.hom.app (op Z₁.unop.left)
        let iY₂ : OY.obj (op Z₂.unop.left) ⟶ PY.obj (op Z₂.unop.left) := isoY.hom.app (op Z₂.unop.left)
        let iX₁ : PY.obj (op Z₁.unop.left) ⟶ OX.obj (op (eqv.functor.obj Z₁.unop).left) :=
          isoX.inv.app (op (eqv.functor.obj Z₁.unop).left)
        let iX₂ : PY.obj (op Z₂.unop.left) ⟶ OX.obj (op (eqv.functor.obj Z₂.unop).left) :=
          isoX.inv.app (op (eqv.functor.obj Z₂.unop).left)
        have hY_nat : OY.map f.unop.left.op ≫ iY₂ = iY₁ ≫ PY.map f.unop.left.op :=
          isoY.hom.naturality f.unop.left.op
        have hX_nat : PY.map f.unop.left.op ≫ iX₂ =
            iX₁ ≫ OX.map (eqv.functor.map f.unop).left.op :=
          isoX.inv.naturality (eqv.functor.map f.unop).left.op
        change OY.map f.unop.left.op ≫ iY₂ ≫ iX₂ =
          (iY₁ ≫ iX₁) ≫ OX.map (eqv.functor.map f.unop).left.op
        rw [← Category.assoc, hY_nat, Category.assoc, hX_nat, Category.assoc])
  let α : (structureSheaf Y.toSchPseudofunctor).over U₀ ≅
      (eqv.functor.sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology Y.toSchPseudofunctor).over U₀) ((etaleTopology X).over U)).obj
        ((structureSheaf X).over U) :=
    { hom := ⟨αObj.hom⟩
      inv := ⟨αObj.inv⟩
      hom_inv_id := Sheaf.hom_ext αObj.hom_inv_id
      inv_hom_id := Sheaf.hom_ext αObj.inv_hom_id }
  let V₀ : Over U₀ := eqv.inverse.obj V
  let eV : eqv.functor.obj V₀ ≅ V := eqv.counitIso.app V
  have hV₀aff : IsAffineEtaleObject V₀.left := by
    obtain ⟨AV, hAV, ⟨eAV⟩⟩ := _hVaff
    let eV_sp : V₀.left.V ≅ V.left.V :=
      { hom := EtaleSiteHom.φ eV.hom.left
        inv := EtaleSiteHom.φ eV.inv.left
        hom_inv_id := congrArg (fun k => EtaleSiteHom.φ k.left) eV.hom_inv_id
        inv_hom_id := congrArg (fun k => EtaleSiteHom.φ k.left) eV.inv_hom_id }
    exact ⟨AV, hAV, ⟨eV_sp ≪≫ eAV⟩⟩
  have hV₀cov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V₀)) ∈
      ((etaleTopology Y.toSchPseudofunctor).over U₀) (Over.mk (𝟙 U₀)) := by
    have hcov1 := hcov_bwd _hVcov
    let eT₀ : Over.mk (𝟙 U₀) ⟶ eqv.inverse.obj (Over.mk (𝟙 U)) :=
      eqv.unit.app (Over.mk (𝟙 U₀)) ≫
        eqv.inverse.map (Over.mkIdTerminal.{u + 1, u + 1}.from (eqv.functor.obj (Over.mk (𝟙 U₀))))
    have hcov2 := ((etaleTopology Y.toSchPseudofunctor).over U₀).pullback_stable eT₀ hcov1
    refine ((etaleTopology Y.toSchPseudofunctor).over U₀).superset_covering ?_ hcov2
    intro W f hf
    obtain ⟨W', b, a, hb, _⟩ := hf
    obtain ⟨V', p, q, hq, _⟩ := hb
    match hq with
    | .mk =>
      exact ⟨V₀, a ≫ eqv.inverse.map p, Over.mkIdTerminal.{u + 1, u + 1}.from V₀,
        Presieve.singleton_self _, Over.mkIdTerminal.hom_ext _ _⟩
  exact associatedSheaf_cechH1_transport eqv α
    Over.mkIdTerminal Over.mkIdTerminal eV
    (fun M₀ c₀ hnat₀ hcoc₀ =>
      affineSlice_associatedSheaf_cechH1_vanish Y hY U₀ hU₀ V₀ hV₀aff hV₀cov M₀ c₀ hnat₀ hcoc₀)
    M c _hnat _hcoc

end HodgeAtoms.Stack
