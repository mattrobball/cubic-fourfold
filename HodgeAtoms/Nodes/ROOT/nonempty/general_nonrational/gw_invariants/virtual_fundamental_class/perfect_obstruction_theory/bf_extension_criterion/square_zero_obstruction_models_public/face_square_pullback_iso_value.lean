module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_object_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" src:arg tgt:arg f:arg =>
  inducedEtaleRingedToposMorphism (X := ofAlgSpace tgt) (X' := ofAlgSpace src) (SpaceMap f)
    (algebraicSpace_isDeligneMumford tgt) (algebraicSpace_isDeligneMumford src)
set_option quotPrecheck false in
local notation "Pairs" src:arg tgt:arg f:arg V:arg =>
  sectionPairPresheaf (X := ofAlgSpace tgt) (X' := ofAlgSpace src) (SpaceMap f) V
    (algebraicSpace_isDeligneMumford tgt) (algebraicSpace_isDeligneMumford src)
set_option quotPrecheck false in
local notation "PairPt" src:arg tgt:arg f:arg V:arg =>
  sectionPairsToEtaleInverseImage (X := ofAlgSpace tgt) (X' := ofAlgSpace src)
    (algebraicSpace_isDeligneMumford tgt) (algebraicSpace_isDeligneMumford src) (SpaceMap f) V

/-- Evaluate a comparison obtained by conjugating one natural isomorphism by two others. -/
private theorem isoThrough_app {A : Type*} [Category A] {C : Type*} [Category C]
    {J : GrothendieckTopology C} {O : Sheaf J RingCat.{u + 1}}
    {F₀ F₁ G H : A ⥤ SheafOfModules.{u + 1} O} (κ₁ : F₀ ≅ G) (t : F₀ ≅ F₁) (κ₂ : F₁ ≅ H)
    (M : A) (X : Cᵒᵖ) (z : (F₀.obj M).val.obj X) :
    (((κ₁.symm ≪≫ t ≪≫ κ₂).hom.app M).val.app X).hom (((κ₁.hom.app M).val.app X).hom z) =
      ((κ₂.hom.app M).val.app X).hom (((t.hom.app M).val.app X).hom z) := by
  have hk : ((κ₁.inv.app M).val.app X).hom (((κ₁.hom.app M).val.app X).hom z) = z :=
    congrArg (fun k => (k.val.app X).hom z) (κ₁.hom_inv_id_app M)
  exact congrArg (fun w => ((κ₂.hom.app M).val.app X).hom (((t.hom.app M).val.app X).hom w)) hk

set_option backward.isDefEq.respectTransparency false in
/-- The underlying maps of a section pair form a commuting square. -/
private theorem spaceSectionPair_comm {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0)
    (C : Chart X0) (C' : Chart X0') (s : (Pairs X0' X0 f C).obj (op C')) :
    s.1.hom ≫ homOfStrongTrans C.v = homOfStrongTrans C'.v ≫ f.hom := by
  have h := homOfStrongTrans_functorial.2.2 s.2
  change homOfStrongTrans (ofPresheafHom s.1.hom ≫ C.v) =
    homOfStrongTrans (C'.v ≫ SpaceMap f) at h
  rw [homOfStrongTrans_functorial.2.1, homOfStrongTrans_functorial.2.1] at h
  exact h

/-- The structure map of an étale chart of an algebraic space is a map of spaces. -/
private theorem exists_chartStructureMap {X0 : AlgSpace.{u}} (C : Chart X0) :
    ∃ c : C.V ⟶ X0, C.v = ofPresheafHom c.hom :=
  ⟨ObjectProperty.homMk (homOfStrongTrans C.v), strongTrans_eq_of_pt (fun _ _ => rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two composite module pullbacks around a face square of a map of semisimplicial
algebraic spaces agree, and the comparison sends iterated point values to iterated point
values over the base-changed chart. -/
theorem exists_faceSquarePullbackIso_pointValue
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    ∃ ι : (modulePullback (Ring (U.obj n)) (Ring (U'.obj n))
          (EtMap (U'.obj n) (U.obj n) (p.app n)) ⋙
        modulePullback (Ring (U'.obj n)) (Ring (U'.obj k))
          (EtMap (U'.obj k) (U'.obj n) (U'.map φ))) ≅
        (modulePullback (Ring (U.obj n)) (Ring (U.obj k))
          (EtMap (U.obj k) (U.obj n) (U.map φ)) ⋙
        modulePullback (Ring (U.obj k)) (Ring (U'.obj k))
          (EtMap (U'.obj k) (U.obj k) (p.app k))),
      ∀ (V : Chart (U.obj n)) (W : Chart (U'.obj n)) (X : Chart (U'.obj k))
        (sn : (Pairs (U'.obj n) (U.obj n) (p.app n) V).obj (op W))
        (q : (Pairs (U'.obj k) (U'.obj n) (U'.map φ) W).obj (op X)),
        ∃ (V1 : Chart (U.obj k))
          (sa : (Pairs (U.obj k) (U.obj n) (U.map φ) V).obj (op V1))
          (sk : (Pairs (U'.obj k) (U.obj k) (p.app k) V1).obj (op X)),
          sk.1.hom ≫ sa.1.hom = q.1.hom ≫ sn.1.hom ∧
          ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (Ring (U.obj n))))
            (x : M.val.obj (op V)),
            ((ι.hom.app M).val.app (op X)).hom
                (modulePullbackPointValue (EtMap (U'.obj k) (U'.obj n) (U'.map φ))
                  ((modulePullback (Ring (U.obj n)) (Ring (U'.obj n))
                    (EtMap (U'.obj n) (U.obj n) (p.app n))).obj M)
                  ((PairPt (U'.obj k) (U'.obj n) (U'.map φ) W).hom.app (op X) q)
                  (modulePullbackPointValue (EtMap (U'.obj n) (U.obj n) (p.app n)) M
                    ((PairPt (U'.obj n) (U.obj n) (p.app n) V).hom.app (op W) sn) x)) =
              modulePullbackPointValue (EtMap (U'.obj k) (U.obj k) (p.app k))
                ((modulePullback (Ring (U.obj n)) (Ring (U.obj k))
                  (EtMap (U.obj k) (U.obj n) (U.map φ))).obj M)
                ((PairPt (U'.obj k) (U.obj k) (p.app k) V1).hom.app (op X) sk)
                (modulePullbackPointValue (EtMap (U.obj k) (U.obj n) (U.map φ)) M
                  ((PairPt (U.obj k) (U.obj n) (U.map φ) V).hom.app (op V1) sa) x) := by
  let hUn := algebraicSpace_isDeligneMumford (U.obj n)
  let hUk := algebraicSpace_isDeligneMumford (U.obj k)
  let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
  let hU'k := algebraicSpace_isDeligneMumford (U'.obj k)
  let pn : StackInGroupoids.Hom (ofAlgSpace (U'.obj n)) (ofAlgSpace (U.obj n)) :=
    SpaceMap (p.app n)
  let pk : StackInGroupoids.Hom (ofAlgSpace (U'.obj k)) (ofAlgSpace (U.obj k)) :=
    SpaceMap (p.app k)
  let bm : StackInGroupoids.Hom (ofAlgSpace (U'.obj k)) (ofAlgSpace (U'.obj n)) :=
    SpaceMap (U'.map φ)
  let am : StackInGroupoids.Hom (ofAlgSpace (U.obj k)) (ofAlgSpace (U.obj n)) :=
    SpaceMap (U.map φ)
  let γ : @Iso ((ofAlgSpace (U'.obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace (U'.obj k)).toSchPseudofunctor)
        (G := (ofAlgSpace (U.obj n)).toSchPseudofunctor))
      (bm.vcomp pn) (pk.vcomp am) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun x : U'.obj k ⟶ U.obj n => x.hom) (p.naturality φ))
  let κ₁ := Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso pn bm hUn hU'n hU'k) ≪≫
    Sheaf.modulePullbackCompIso.{u + 1}
      (inducedEtaleRingedToposMorphism pn hUn hU'n)
      (inducedEtaleRingedToposMorphism bm hU'n hU'k)
  let κ₂ := Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso am pk hUn hUk hU'k) ≪≫
    Sheaf.modulePullbackCompIso.{u + 1}
      (inducedEtaleRingedToposMorphism am hUn hUk)
      (inducedEtaleRingedToposMorphism pk hUk hU'k)
  let tw := Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hUn hU'k γ)
  refine ⟨κ₁.symm ≪≫ tw ≪≫ κ₂, fun V W X sn q => ?_⟩
  obtain ⟨cV, hcV⟩ := exists_chartStructureMap V
  obtain ⟨cW, hcW⟩ := exists_chartStructureMap W
  obtain ⟨cX, hcX⟩ := exists_chartStructureMap X
  obtain ⟨V1, c1, s1, hc1, hpb⟩ := exists_etaleObject_pullback (U.map φ) V cV hcV
  obtain ⟨sa, hsa⟩ := exists_spaceSectionPair (U.map φ) hUn hUk V cV hcV V1 c1 hc1 s1 hpb.w
  have hsn : sn.1.hom ≫ cV.hom = cW.hom ≫ (p.app n).hom := by
    rw [show cV.hom = homOfStrongTrans V.v by rw [hcV]; rfl,
      show cW.hom = homOfStrongTrans W.v by rw [hcW]; rfl]
    exact spaceSectionPair_comm (p.app n) V W sn
  have hq : q.1.hom ≫ cW.hom = cX.hom ≫ (U'.map φ).hom := by
    rw [show cW.hom = homOfStrongTrans W.v by rw [hcW]; rfl,
      show cX.hom = homOfStrongTrans X.v by rw [hcX]; rfl]
    exact spaceSectionPair_comm (U'.map φ) W X q
  have hnat : (U'.map φ).hom ≫ (p.app n).hom = (p.app k).hom ≫ (U.map φ).hom :=
    congrArg (fun x : U'.obj k ⟶ U.obj n => x.hom) (p.naturality φ)
  have hcond : (q.1.hom ≫ sn.1.hom) ≫ cV.hom = (cX.hom ≫ (p.app k).hom) ≫ (U.map φ).hom := by
    rw [Category.assoc, hsn, ← Category.assoc, hq, Category.assoc, hnat, Category.assoc]
  let tk : X.V ⟶ V1.V := ObjectProperty.homMk
    (hpb.lift (q.1.hom ≫ sn.1.hom) (cX.hom ≫ (p.app k).hom) hcond)
  obtain ⟨sk, hsk⟩ := exists_spaceSectionPair (p.app k) hUk hU'k V1 c1 hc1 X cX hcX tk
    (hpb.lift_snd _ _ _)
  have hcomp : sk.1.hom ≫ sa.1.hom = q.1.hom ≫ sn.1.hom := by
    rw [hsk, hsa]
    exact hpb.lift_fst _ _ _
  refine ⟨V1, sa, sk, hcomp, fun M x => ?_⟩
  let comp₁ := etaleCompositeSectionPair pn bm hUn hU'n hU'k V W X sn q
  let comp₂ := etaleCompositeSectionPair am pk hUn hUk hU'k V V1 X sa sk
  have h1 := etaleSectionPullbackPub_comp_pub pn bm hUn hU'n hU'k M V W X sn q x
  have h2 := etaleSectionPullbackPub_comp_pub am pk hUn hUk hU'k M V V1 X sa sk x
  have h3 : ((tw.hom.app M).val.app (op X)).hom
        (etaleSectionPullbackPub (bm.vcomp pn) hUn hU'k M V X comp₁ x) =
      etaleSectionPullbackPub (pk.vcomp am) hUn hU'k M V X comp₂ x := by
    have h := etaleSectionPullbackPub_twoIso_pub hUn hU'k γ M V X comp₂ x
    refine (congrArg (fun z => ((tw.hom.app M).val.app (op X)).hom
      (etaleSectionPullbackPub (bm.vcomp pn) hUn hU'k M V X z x)) ?_).trans h
    apply spSectionPair_ext
    change comp₁.1 = comp₂.1
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst]
    apply ObjectProperty.hom_ext
    exact hcomp.symm
  have h4 := fun z => isoThrough_app κ₁ tw κ₂ M (op X) z
  have h5 := h4 (etaleSectionPullbackPub (bm.vcomp pn) hUn hU'k M V X comp₁ x)
  have e1 : ((κ₁.hom.app M).val.app (op X)).hom
        (etaleSectionPullbackPub (bm.vcomp pn) hUn hU'k M V X comp₁ x) =
      etaleSectionPullbackPub bm hU'n hU'k _ W X q
        (etaleSectionPullbackPub pn hUn hU'n M V W sn x) := h1
  have e2 : ((κ₂.hom.app M).val.app (op X)).hom
        (etaleSectionPullbackPub (pk.vcomp am) hUn hU'k M V X comp₂ x) =
      etaleSectionPullbackPub pk hUk hU'k _ V1 X sk
        (etaleSectionPullbackPub am hUn hUk M V V1 sa x) := h2
  rw [e1, h3, e2] at h5
  simp only [etaleSectionPullbackPub_eq_pointValue] at h5
  exact h5

end HodgeAtoms.Stack
