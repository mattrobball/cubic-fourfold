module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.direct_image_adjoint_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

set_option synthInstance.maxSize 512

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- The composite 2-cell of the pasted square: the chart of the fibre product lies over the
chart of the base through the chart of the source of the étale morphism. -/
noncomputable def etaleSquarePairCell
    {X S W P Z T : SchPseudofunctor.{u}} {f : X ⟶ S} {a : W ⟶ S}
    {p : P ⟶ X} {q : P ⟶ W} (γ : p ≫ f ≅ q ≫ a)
    {t : T ⟶ W} {v : Z ⟶ P} {π : Z ⟶ T}
    (c : π ≫ t ≅ v ≫ q) :
    π ≫ (t ≫ a) ≅ (v ≫ p) ≫ f :=
  (α_ π t a).symm ≪≫ Bicategory.whiskerRightIso c a ≪≫ α_ v q a ≪≫
    Bicategory.whiskerLeftIso v γ.symm ≪≫ (α_ v p f).symm

/-- The components of the pasted 2-cell. -/
theorem etaleSquarePairCell_app
    {X S W P Z T : SchPseudofunctor.{u}} {f : X ⟶ S} {a : W ⟶ S}
    {p : P ⟶ X} {q : P ⟶ W} (γ : p ≫ f ≅ q ≫ a)
    {t : T ⟶ W} {v : Z ⟶ P} {π : Z ⟶ T}
    (c : π ≫ t ≅ v ≫ q) (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.obj Q) :
    ((etaleSquarePairCell γ c).hom.as.app Q).toNatTrans.app x =
      (a.app Q).toFunctor.map ((c.hom.as.app Q).toNatTrans.app x) ≫
        (γ.inv.as.app Q).toNatTrans.app ((v.app Q).toFunctor.obj x) := by
  change 𝟙 _ ≫ (a.app Q).toFunctor.map ((c.hom.as.app Q).toNatTrans.app x) ≫
    𝟙 _ ≫ (γ.inv.as.app Q).toNatTrans.app ((v.app Q).toFunctor.obj x) ≫ 𝟙 _ = _
  simp

/-- The two ways of pasting section pairs around the square agree. -/
theorem etaleSquare_composite_sectionPair
    {X S W P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P W)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (hP : IsDeligneMumford P)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (p.vcomp f) (q.vcomp a))
    {V0 Z0 : AlgSpace.{u}}
    (t : (ofAlgSpace V0).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hta : IsRepresentableWith (HoldsViaSome @Etale) (t.vcomp a))
    (v : (ofAlgSpace Z0).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) (v.vcomp p))
    (φ : Z0 ⟶ V0)
    (c : @Iso ((ofAlgSpace Z0).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace Z0).toSchPseudofunctor) (G := W.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) t)
        (Pseudofunctor.StrongTrans.vcomp v q)) :
    etaleCompositeSectionPair f p hS hX hP ⟨V0, t.vcomp a, hta⟩ ⟨Z0, v.vcomp p, hu⟩
        ⟨Z0, v, hv⟩ ⟨φ, etaleSquarePairCell γ c⟩ ⟨𝟙 Z0, identityPairCell Z0 (v.vcomp p)⟩ =
      ⟨(etaleCompositeSectionPair a q hS hW hP ⟨V0, t.vcomp a, hta⟩ ⟨V0, t, ht⟩ ⟨Z0, v, hv⟩
          ⟨𝟙 V0, identityPairCell V0 (t.vcomp a)⟩ ⟨φ, c⟩).1,
        (etaleCompositeSectionPair a q hS hW hP ⟨V0, t.vcomp a, hta⟩ ⟨V0, t, ht⟩ ⟨Z0, v, hv⟩
          ⟨𝟙 V0, identityPairCell V0 (t.vcomp a)⟩ ⟨φ, c⟩).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v γ.symm⟩ := by
  have h11 : 𝟙 Z0 ≫ φ = φ ≫ 𝟙 V0 := (Category.id_comp _).trans (Category.comp_id _).symm
  refine sectionPair_ext_app _ _ _ _ _ h11 fun Q x => heq_of_eq ?_
  have hid : ∀ (V1 : AlgSpace.{u}) {X1 : SchPseudofunctor.{u}}
      (w : (ofAlgSpace V1).toSchPseudofunctor.StrongTrans X1) (x1 : V1.obj.obj Q.as),
      ((identityPairCell V1 w).hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x1)) =
        𝟙 _ := fun V1 X1 w x1 => eq_of_heq (identityPairCell_app V1 w Q x1)
  have htp : (f.app Q).toFunctor.map (((identityPairCell Z0 (v.vcomp p)).hom.as.app
      Q).toNatTrans.app (ULift.up (Discrete.mk x))) = 𝟙 _ := by
    erw [hid]
    exact (f.app Q).toFunctor.map_id _
  have hsa : ((identityPairCell V0 (t.vcomp a)).hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk (φ.hom.app Q.as x))) = 𝟙 _ := hid _ _ _
  have hL := etaleCompositeSectionPair_snd_app f p hS hX hP ⟨V0, t.vcomp a, hta⟩
    ⟨Z0, v.vcomp p, hu⟩ ⟨Z0, v, hv⟩ ⟨φ, etaleSquarePairCell γ c⟩
    ⟨𝟙 Z0, identityPairCell Z0 (v.vcomp p)⟩ Q (ULift.up (Discrete.mk x))
  have hR := etaleCompositeSectionPair_snd_app a q hS hW hP ⟨V0, t.vcomp a, hta⟩ ⟨V0, t, ht⟩
    ⟨Z0, v, hv⟩ ⟨𝟙 V0, identityPairCell V0 (t.vcomp a)⟩ ⟨φ, c⟩ Q
    (ULift.up (Discrete.mk x))
  have hL' := hL.trans ((congrArg _ htp).trans (Category.comp_id _))
  have hR' := hR.trans ((congrArg (fun m => m ≫ (a.app Q).toFunctor.map
    ((c.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) hsa).trans
    (Category.id_comp _))
  refine hL'.trans ?_
  refine (etaleSquarePairCell_app γ c Q (ULift.up (Discrete.mk x))).trans ?_
  exact congrArg (fun m => m ≫ (γ.inv.as.app Q).toNatTrans.app
    ((v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) hR'.symm

end HodgeAtoms.Stack
