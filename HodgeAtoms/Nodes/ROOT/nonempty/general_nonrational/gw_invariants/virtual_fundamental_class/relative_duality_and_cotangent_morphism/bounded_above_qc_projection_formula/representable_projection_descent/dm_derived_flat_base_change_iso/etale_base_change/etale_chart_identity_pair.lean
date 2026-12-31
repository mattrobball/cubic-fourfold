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

/-- Two section pairs with the same space map and the same 2-cells at every point are equal. -/
theorem sectionPair_ext_app {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {s₁ s₂ : (sectionPairPresheaf g V hX hY).obj (op T)} (h1 : s₁.1 = s₂.1)
    (h2 : ∀ (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : T.V.obj.obj Q.as),
      HEq ((s₁.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
        ((s₂.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) : s₁ = s₂ := by
  obtain ⟨a, α⟩ := s₁
  obtain ⟨b, β⟩ := s₂
  change a = b at h1
  subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Q
  apply Cat.Hom₂.ext
  ext x
  rcases x with ⟨⟨x⟩⟩
  exact eq_of_heq (h2 Q x)

/-- The forward map of an isomorphism of sheaves of modules is bijective on sections. -/
private theorem bijective_isoHom_app {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} {M N : SheafOfModules.{u + 1} R} (e : M ≅ N) (U : Cᵒᵖ) :
    Function.Bijective (fun x : ↥(M.val.obj U) => e.hom.val.app U x) :=
  ((SheafOfModules.evaluation R U).mapIso e).toLinearEquiv.bijective

/-- If pullback along a composite section pair and along its second factor are bijective, then
so is pullback along its first factor. -/
private theorem bijective_sectionPullback_of_composite
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : SheafOfModules.{u + 1} (O(X)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W))
    (h1 : Function.Bijective (fun x : ↥(M.val.obj (op V)) =>
      etaleSectionPullbackPub (g.vcomp f) hX hZ M V W
        (etaleCompositeSectionPair f g hX hY hZ V U W s t) x))
    (h2 : Function.Bijective (fun y : ↥(((modulePullback _ _ Φ(f, hX, hY)).obj M).val.obj
        (op U)) =>
      etaleSectionPullbackPub g hY hZ ((modulePullback _ _ Φ(f, hX, hY)).obj M) U W t y)) :
    Function.Bijective (fun x : ↥(M.val.obj (op V)) =>
      etaleSectionPullbackPub f hX hY M V U s x) := by
  refine (Function.Bijective.of_comp_iff' h2 _).mp ?_
  have e : (fun x : ↥(M.val.obj (op V)) =>
        etaleSectionPullbackPub g hY hZ ((modulePullback _ _ Φ(f, hX, hY)).obj M) U W t
          (etaleSectionPullbackPub f hX hY M V U s x)) = _ := funext fun x =>
    (etaleSectionPullbackPub_comp_pub f g hX hY hZ M V U W s t x).symm
  change Function.Bijective (fun x : ↥(M.val.obj (op V)) =>
    etaleSectionPullbackPub g hY hZ ((modulePullback _ _ Φ(f, hX, hY)).obj M) U W t
      (etaleSectionPullbackPub f hX hY M V U s x))
  rw [e]
  exact (bijective_isoHom_app ((Sheaf.modulePullbackCompIso.{u + 1} Φ(f, hX, hY)
      Φ(g, hY, hZ)).app M) (op W)).comp
    ((bijective_isoHom_app ((Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso f g hX hY hZ)).app M) (op W)).comp h1)

/-- Bijectivity of pullback along a section pair may be checked after transporting the pair
along an isomorphism of morphisms of stacks. -/
private theorem bijective_sectionPullback_of_twoIso
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {φ₁ φ₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : φ₁ ≅ φ₂)
    (M : SheafOfModules.{u + 1} (O(X)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ₂ V hX hY).obj (op W))
    (h : Function.Bijective (fun x : ↥(M.val.obj (op V)) =>
      etaleSectionPullbackPub φ₁ hX hY M V W
        ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ.symm⟩ x)) :
    Function.Bijective (fun x : ↥(M.val.obj (op V)) =>
      etaleSectionPullbackPub φ₂ hX hY M V W s x) := by
  have e : (fun x : ↥(M.val.obj (op V)) =>
        etaleSectionPullbackPub φ₂ hX hY M V W s x) = _ := funext fun x =>
    (etaleSectionPullbackPub_twoIso_pub hX hY γ M V W s x).symm
  rw [e]
  exact (bijective_isoHom_app ((Sheaf.modulePullbackTwoIso.{u + 1}
    (etaleRingedToposTwoCellIso hX hY γ)).app M) (op W)).comp h

/-- Images of two arrows of a discrete category with the same endpoints agree. -/
private theorem heq_map_discrete {A : Type*} {C : Type*} [Category* C]
    (F : ULift.{u + 1} (Discrete A) ⥤ C) {a a' b : ULift.{u + 1} (Discrete A)}
    (θ : a ⟶ b) (θ' : a' ⟶ b) (h : a = a') : HEq (F.map θ) (F.map θ') := by
  subst h
  rw [Subsingleton.elim θ θ']

/-- The 2-cell of the identity section pair of a chart. -/
noncomputable def identityPairCell {X : SchPseudofunctor.{u}}
    (V : AlgSpace.{u}) (w : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X) :
    @Iso ((ofAlgSpace V).toSchPseudofunctor ⟶ X)
      (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace V).toSchPseudofunctor) (G := X))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (𝟙 V : V ⟶ V).hom) w) w :=
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.ofPresheafMapId _) w).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) w)

/-- The components of the 2-cell of the identity section pair. -/
theorem identityPairCell_app {X : SchPseudofunctor.{u}}
    (V : AlgSpace.{u}) (w : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X)
    (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : V.obj.obj Q.as) :
    HEq (((identityPairCell V w).hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
      (𝟙 ((w.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
  refine heq_of_eq ?_
  change (w.app Q).toFunctor.map (((Pseudofunctor.ofPresheafMapId V.obj).hom.as.app Q).toNatTrans.app
    (ULift.up (Discrete.mk x))) ≫ 𝟙 _ = 𝟙 _
  rw [show (((Pseudofunctor.ofPresheafMapId V.obj).hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk x))) = 𝟙 _ from Subsingleton.elim _ _]
  erw [(w.app Q).toFunctor.map_id, Category.comp_id]

/-- Pulling back along the identity pair of a chart, followed by the identity pair of a
morphism, is the identity pair of the composite chart. -/
private theorem etaleCompositeSectionPair_identity
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (w : (ofAlgSpace Z.V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (δ : (show (ofAlgSpace Z.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor from w) ≅
      (show (ofAlgSpace Z.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from Z.v) ≫
        (show Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor from g))
    (e2 : (sectionPairPresheaf g ⟨Z.V, w, hw⟩ hX hY).obj (op Z))
    (he1 : e2.1 = 𝟙 Z.V)
    (he2 : ∀ (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.V.obj.obj Q.as),
      HEq ((e2.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
        ((δ.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) :
    (⟨(etaleCompositeSectionPair g Z.v hX hY (algebraicSpace_isDeligneMumford Z.V)
          ⟨Z.V, w, hw⟩ Z (identityChart Z.V) e2 (chartIdentityPair hY Z)).1,
      (etaleCompositeSectionPair g Z.v hX hY (algebraicSpace_isDeligneMumford Z.V)
          ⟨Z.V, w, hw⟩ Z (identityChart Z.V) e2 (chartIdentityPair hY Z)).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (identityChart Z.V).v δ.symm⟩ :
      (sectionPairPresheaf (X' := ofAlgSpace Z.V) w ⟨Z.V, w, hw⟩ hX
        (algebraicSpace_isDeligneMumford Z.V)).obj (op (identityChart Z.V))) =
      chartIdentityPair hX ⟨Z.V, w, hw⟩ := by
  obtain ⟨e1, e2⟩ := e2
  change e1 = 𝟙 Z.V at he1
  subst he1
  have h1 : (chartIdentityPair hY Z).1 ≫ 𝟙 Z.V =
      (chartIdentityPair hX ⟨Z.V, w, hw⟩).1 :=
    (Category.comp_id _).trans
      ((chartIdentityPair_fst hY Z).trans (chartIdentityPair_fst hX ⟨Z.V, w, hw⟩).symm)
  refine sectionPair_ext_app _ _ _ _ _ h1 fun Q x => ?_
  obtain ⟨θi, hi⟩ := chartIdentityPair_snd_app hY Z Q x
  obtain ⟨θj, hj⟩ := chartIdentityPair_snd_app hX ⟨Z.V, w, hw⟩ Q x
  have hij : (chartIdentityPair hY Z).1 = (chartIdentityPair hX ⟨Z.V, w, hw⟩).1 :=
    (chartIdentityPair_fst hY Z).trans (chartIdentityPair_fst hX ⟨Z.V, w, hw⟩).symm
  refine HEq.trans (heq_of_eq ?_)
    ((heq_map_discrete (w.app Q).toFunctor θi θj ?_).trans (heq_of_eq hj.symm))
  swap
  · exact congrArg (fun m : (identityChart Z.V).V ⟶ Z.V =>
      ULift.up (Discrete.mk (m.hom.app Q.as x))) hij
  change ((etaleCompositeSectionPair g Z.v hX hY (algebraicSpace_isDeligneMumford Z.V)
        ⟨Z.V, w, hw⟩ Z (identityChart Z.V) ⟨𝟙 Z.V, e2⟩
        (chartIdentityPair hY Z)).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
    (δ.inv.as.app Q).toNatTrans.app
      (((identityChart Z.V).v.app Q).toFunctor.obj (ULift.up (Discrete.mk x))) =
    (w.app Q).toFunctor.map θi
  refine (congrArg (fun m => m ≫ (δ.inv.as.app Q).toNatTrans.app
    (((identityChart Z.V).v.app Q).toFunctor.obj (ULift.up (Discrete.mk x))))
    (etaleCompositeSectionPair_snd_app g Z.v hX hY (algebraicSpace_isDeligneMumford Z.V)
      ⟨Z.V, w, hw⟩ Z (identityChart Z.V) ⟨𝟙 Z.V, e2⟩ (chartIdentityPair hY Z) Q
      (ULift.up (Discrete.mk x)))).trans ?_
  have he : (e2.hom.as.app Q).toNatTrans.app
        (ULift.up (Discrete.mk ((chartIdentityPair hY Z).1.hom.app Q.as x))) =
      (δ.hom.as.app Q).toNatTrans.app
        (ULift.up (Discrete.mk ((chartIdentityPair hY Z).1.hom.app Q.as x))) :=
    eq_of_heq (he2 Q _)
  erw [he, hi]
  have nat := (δ.hom.as.app Q).toNatTrans.naturality θi
  have cancel : ∀ z, (δ.hom.as.app Q).toNatTrans.app z ≫
      (δ.inv.as.app Q).toNatTrans.app z = 𝟙 _ := fun z =>
    congrArg (fun m => (m.as.app Q).toNatTrans.app z) δ.hom_inv_id
  erw [← nat, Category.assoc, cancel, Category.comp_id]

/-- Pullback of sections along a section pair whose map of spaces is the identity is
bijective. -/
theorem bijective_sectionPullback_of_id
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (w : (ofAlgSpace Z.V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (δ : (show (ofAlgSpace Z.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor from w) ≅
      (show (ofAlgSpace Z.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from Z.v) ≫
        (show Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor from g))
    (M : SheafOfModules.{u + 1} (O(X)))
    (e : (sectionPairPresheaf g ⟨Z.V, w, hw⟩ hX hY).obj (op Z))
    (he1 : e.1 = 𝟙 Z.V)
    (he2 : ∀ (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.V.obj.obj Q.as),
      HEq ((e.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
        ((δ.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) :
    Function.Bijective (fun y : ↥(M.val.obj (op
        (⟨Z.V, w, hw⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor))) =>
      etaleSectionPullbackPub g hX hY M ⟨Z.V, w, hw⟩ Z e y) := by
  refine bijective_sectionPullback_of_composite g Z.v hX hY
    (algebraicSpace_isDeligneMumford Z.V) M ⟨Z.V, w, hw⟩ Z (identityChart Z.V) e
    (chartIdentityPair hY Z) ?_
    (chartIdentityPair_pullback_bijective hY Z ((modulePullback _ _ Φ(g, hX, hY)).obj M))
  refine bijective_sectionPullback_of_twoIso hX (algebraicSpace_isDeligneMumford Z.V) δ M
    ⟨Z.V, w, hw⟩ (identityChart Z.V) _ ?_
  have h := chartIdentityPair_pullback_bijective hX ⟨Z.V, w, hw⟩ M
  rw [← etaleCompositeSectionPair_identity g hX hY Z w hw δ e he1 he2] at h
  exact h

end HodgeAtoms.Stack
