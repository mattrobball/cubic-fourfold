module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category

import Mathlib.AlgebraicGeometry.Normalization
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.scheme_normalization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components
import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.NagataInputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.normalization_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma subDisc {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
    (p q : x ⟶ y) : p = q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl

/-- The scheme-domain universal property of a supplied normalization datum: a morphism from an
integral normal scheme `T` over `B` to `W` whose point at some `t : T` lies in the range of the
birational-open point map of `ν` lifts through `ν.nu`, up to a 2-isomorphism. The lift is built
from the finite base change of `ν` along the map, which is an isomorphism over the nonempty open
pullback of the birational open, hence admits a section over the normal integral `T`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_scheme"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_scheme
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W)
    (T : Scheme.{u}) [AlgebraicGeometry.IsIntegral T] [IsNormalScheme T] (fT : T ⟶ B)
    (qM : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
    (hqstr : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      (W.W.toStackOver X).str ((qM.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) = h ≫ fT)
    (hne : ∃ t : T, StackPoints.ofScheme qM t ∈
      Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
        ν.birationalOpenMap.left))) :
    ∃ (pLeft : (schemeStack T).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor),
      (pLeft ≫ ν.source.toBase = (schemeOverStack (Over.mk fT)).toBase) ∧
        Nonempty (pLeft ≫ ν.nu.left ≅ qM) := by
  classical
  let XT : StackOver B := schemeOverStack (Over.mk fT)
  obtain ⟨RM, hRM_fin⟩ := ν.finite.2.2 T qM
  obtain ⟨PM, ePM, hπM_fin⟩ := (finite_presheaf_iff RM.toBase).mp hRM_fin
  let πM : PM ⟶ T := yoneda.preimage (ePM.hom ≫ RM.toBase)
  have hπM : IsFinite πM := hπM_fin
  obtain ⟨VM₀, ιM, hιM_open, hkeyM, hIsoOM⟩ :=
    normalization_base_change_birational_open ν qM RM ePM πM (yoneda.map_preimage _)
  have hιM : IsOpenImmersion ιM := hιM_open
  let OM : T.Opens := ιM.opensRange
  have hIsoOM' : IsIso (πM ∣_ OM) := hIsoOM
  obtain ⟨t, ht⟩ := hne
  have htOM : t ∈ OM := by
    change t ∈ Set.range ιM
    rw [← hkeyM]
    exact ht
  have hOM_ne : (OM : Set T).Nonempty := ⟨t, htOM⟩
  obtain ⟨σ, hσ⟩ := exists_section_of_normal_finite_birational πM OM hOM_ne
  let nM : ν.source.toOver ⟶ X.toOver :=
    ν.nu ≫ ClosedSubstack.inclusionOver X W.W
  let qPM : (schemeStack PM).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫ RM.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left qM
  let σM : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack PM).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap σ
  let πMap : (schemeStack PM).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap πM
  let p₀Left : (schemeStack T).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    σM ≫ qPM
  let commM := spaceRep_commIso ν.nu.left qM RM ePM
  have hσπ : σM ≫ πMap ≅ 𝟙 ((schemeStack T).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun ⟨b⟩ => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))))
          (by change (x.down.as ≫ σ) ≫ πM = x.down.as; rw [Category.assoc, hσ, Category.comp_id])))
        (fun _ => subDisc _ _)))
      (fun _ => by apply Cat.Hom₂.ext; apply NatTrans.ext; funext _; exact subDisc _ _)
  have hp₀_nu : p₀Left ≫ ν.nu.left ≅ qM :=
    (α_ σM qPM ν.nu.left) ≪≫
      Bicategory.whiskerLeftIso σM commM ≪≫
      (α_ σM πMap qM).symm ≪≫
      Bicategory.whiskerRightIso hσπ qM ≪≫
      (λ_ qM)
  let hp₀_nM : p₀Left ≫ nM.left ≅ qM ≫ (ClosedSubstack.inclusionOver X W.W).left :=
    (α_ p₀Left ν.nu.left (ClosedSubstack.inclusionOver X W.W).left).symm ≪≫
      Bicategory.whiskerRightIso hp₀_nu (ClosedSubstack.inclusionOver X W.W).left
  have hp₀_toBase : p₀Left ≫ ν.source.toBase = XT.toBase := by
    apply strongTrans_eq_of_pt; intro S x
    obtain ⟨⟨h⟩⟩ := x
    have h1 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hp₀_nM ⟨op S⟩)).app ⟨⟨h⟩⟩).hom
    have h2 := (X.toBase.app ⟨op S⟩).toFunctor.map h1
    have hL : (ν.source.toBase.app ⟨op S⟩).toFunctor.obj
          ((p₀Left.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) =
        (X.toBase.app ⟨op S⟩).toFunctor.obj
          ((nM.left.app ⟨op S⟩).toFunctor.obj ((p₀Left.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) := by
      have hnM_base : nM.left ≫ X.toBase = ν.source.toBase := Over.w nM
      rw [← hnM_base]; rfl
    have hR : (X.toBase.app ⟨op S⟩).toFunctor.obj
          (((qM ≫ (ClosedSubstack.inclusionOver X W.W).left).app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) =
        (XT.toBase.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩ := by
      have hincl : X.str (((ClosedSubstack.inclusionOver X W.W).left.app ⟨op S⟩).toFunctor.obj
            ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) =
          (W.W.toStackOver X).str ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) :=
        StackOver.Hom.str_app (ClosedSubstack.inclusionOver X W.W) S
          ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)
      have hstr : X.str (((qM ≫ (ClosedSubstack.inclusionOver X W.W).left).app ⟨op S⟩).toFunctor.obj
            ⟨⟨h⟩⟩) = XT.str ⟨⟨h⟩⟩ := by
        change X.str (((ClosedSubstack.inclusionOver X W.W).left.app ⟨op S⟩).toFunctor.obj
            ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) = XT.str ⟨⟨h⟩⟩
        rw [hincl, hqstr S h]
        rfl
      exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ B)))) hstr
    exact hom_eq (yoneda.obj B) (eqToHom hL ≫ h2 ≫ eqToHom hR)
  exact ⟨p₀Left, hp₀_toBase, ⟨hp₀_nu⟩⟩

/-- A finite morphism to a normal scheme which is an isomorphism over a dense open admits a
global section: glue the sections over the integral normal components of the base, which form
its coproduct decomposition. -/
private lemma exists_section_of_normal_finite {S P : Scheme.{u}} [IsNormalScheme S]
    [IsLocallyNoetherian S] (π : P ⟶ S) [IsFinite π] (O : S.Opens)
    (hdense : Dense (O : Set S)) [IsIso (π ∣_ O)] :
    ∃ σ : S ⟶ P, σ ≫ π = 𝟙 S := by
  classical
  obtain ⟨ι, Y, f, hY, _hpair, _hunion, ⟨hcolim⟩⟩ :=
    normal_components S (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mp inferInstance)
  have key : ∀ i, ∃ σi : Y i ⟶ P, σi ≫ π = f i := by
    intro i
    haveI : IsOpenImmersion (f i) := (hY i).2.2.1
    haveI : AlgebraicGeometry.IsIntegral (Y i) := (hY i).1
    haveI : IsNormalScheme (Y i) := IsNormalScheme.of_isOpenImmersion (f i)
    obtain ⟨y0⟩ : Nonempty (Y i) := inferInstance
    have hOne : (((f i) ⁻¹ᵁ O : (Y i).Opens) : Set (Y i)).Nonempty := by
      have hopen : IsOpen (Set.range (f i)) := by
        simpa only [Set.image_univ] using
          (f i).isOpenEmbedding.isOpenMap Set.univ isOpen_univ
      obtain ⟨y, hy_range, hyO⟩ := hdense.inter_open_nonempty (Set.range (f i))
        hopen ⟨f i y0, y0, rfl⟩
      obtain ⟨x, rfl⟩ := hy_range
      exact ⟨x, hyO⟩
    haveI : IsIso (pullback.snd π (f i) ∣_ ((f i) ⁻¹ᵁ O)) :=
      Stacks.AlgebraicGeometry.isIso_morphismRestrict_pullback_snd_preimage π (f i) O
    obtain ⟨σi, hσi⟩ := exists_section_of_normal_finite_birational
      (pullback.snd π (f i)) ((f i) ⁻¹ᵁ O) hOne
    exact ⟨σi ≫ pullback.fst π (f i), by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hσi, Category.id_comp]⟩
  choose σ' hσ' using key
  refine ⟨hcolim.desc (Cofan.mk P σ'), ?_⟩
  apply hcolim.hom_ext
  intro ⟨j⟩
  show f j ≫ (hcolim.desc (Cofan.mk P σ') ≫ π) = f j ≫ 𝟙 S
  have hfac : f j ≫ hcolim.desc (Cofan.mk P σ') = σ' j :=
    hcolim.fac (Cofan.mk P σ') (Discrete.mk j)
  rw [← Category.assoc, hfac, hσ' j, Category.comp_id]

/-- The scheme-domain universal property of a supplied normalization datum for a normal
(not necessarily integral) scheme: see
`flat_pullback_normalized_divisor_local_orders_lift_g_scheme`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_scheme_normal"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_scheme_normal
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W)
    (T : Scheme.{u}) [IsNormalScheme T] [IsLocallyNoetherian T] (fT : T ⟶ B)
    (qM : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
    (hqstr : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      (W.W.toStackOver X).str ((qM.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) = h ≫ fT)
    (hne : ∀ η : genericPoints T, StackPoints.ofScheme qM η.val ∈
      Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
        ν.birationalOpenMap.left))) :
    ∃ (pLeft : (schemeStack T).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor),
      (pLeft ≫ ν.source.toBase = (schemeOverStack (Over.mk fT)).toBase) ∧
        Nonempty (pLeft ≫ ν.nu.left ≅ qM) := by
  classical
  let XT : StackOver B := schemeOverStack (Over.mk fT)
  obtain ⟨RM, hRM_fin⟩ := ν.finite.2.2 T qM
  obtain ⟨PM, ePM, hπM_fin⟩ := (finite_presheaf_iff RM.toBase).mp hRM_fin
  let πM : PM ⟶ T := yoneda.preimage (ePM.hom ≫ RM.toBase)
  have : IsFinite πM := hπM_fin
  obtain ⟨VM₀, ιM, hιM_open, hkeyM, hIsoOM⟩ :=
    normalization_base_change_birational_open ν qM RM ePM πM (yoneda.map_preimage _)
  have : IsOpenImmersion ιM := hιM_open
  let OM : T.Opens := ιM.opensRange
  have : IsIso (πM ∣_ OM) := hIsoOM
  have hOMdense : Dense (OM : Set T) := by
    intro x
    obtain ⟨C, hC, hxC⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
    let η : genericPoints T := genericPoints.ofComponent ⟨C, hC⟩
    have hηOM : η.val ∈ OM := by
      change η.val ∈ Set.range ιM
      rw [← hkeyM]
      exact hne η
    have hxclos : x ∈ closure {η.val} := by
      have hclos : closure {η.val} = C :=
        (genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩).def
      rw [hclos]
      exact hxC (Set.mem_singleton x)
    exact closure_mono (Set.singleton_subset_iff.mpr hηOM) hxclos
  obtain ⟨σ, hσ⟩ := exists_section_of_normal_finite πM OM hOMdense
  let nM : ν.source.toOver ⟶ X.toOver :=
    ν.nu ≫ ClosedSubstack.inclusionOver X W.W
  let qPM : (schemeStack PM).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫ RM.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left qM
  let σM : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack PM).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap σ
  let πMap : (schemeStack PM).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap πM
  let p₀Left : (schemeStack T).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    σM ≫ qPM
  let commM := spaceRep_commIso ν.nu.left qM RM ePM
  have hσπ : σM ≫ πMap ≅ 𝟙 ((schemeStack T).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun ⟨b⟩ => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))))
          (by change (x.down.as ≫ σ) ≫ πM = x.down.as; rw [Category.assoc, hσ, Category.comp_id])))
        (fun _ => subDisc _ _)))
      (fun _ => by apply Cat.Hom₂.ext; apply NatTrans.ext; funext _; exact subDisc _ _)
  have hp₀_nu : p₀Left ≫ ν.nu.left ≅ qM :=
    (α_ σM qPM ν.nu.left) ≪≫
      Bicategory.whiskerLeftIso σM commM ≪≫
      (α_ σM πMap qM).symm ≪≫
      Bicategory.whiskerRightIso hσπ qM ≪≫
      (λ_ qM)
  let hp₀_nM : p₀Left ≫ nM.left ≅ qM ≫ (ClosedSubstack.inclusionOver X W.W).left :=
    (α_ p₀Left ν.nu.left (ClosedSubstack.inclusionOver X W.W).left).symm ≪≫
      Bicategory.whiskerRightIso hp₀_nu (ClosedSubstack.inclusionOver X W.W).left
  have hp₀_toBase : p₀Left ≫ ν.source.toBase = XT.toBase := by
    apply strongTrans_eq_of_pt; intro S x
    obtain ⟨⟨h⟩⟩ := x
    have h1 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hp₀_nM ⟨op S⟩)).app ⟨⟨h⟩⟩).hom
    have h2 := (X.toBase.app ⟨op S⟩).toFunctor.map h1
    have hL : (ν.source.toBase.app ⟨op S⟩).toFunctor.obj
          ((p₀Left.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) =
        (X.toBase.app ⟨op S⟩).toFunctor.obj
          ((nM.left.app ⟨op S⟩).toFunctor.obj ((p₀Left.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) := by
      have hnM_base : nM.left ≫ X.toBase = ν.source.toBase := Over.w nM
      rw [← hnM_base]; rfl
    have hR : (X.toBase.app ⟨op S⟩).toFunctor.obj
          (((qM ≫ (ClosedSubstack.inclusionOver X W.W).left).app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) =
        (XT.toBase.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩ := by
      have hincl : X.str (((ClosedSubstack.inclusionOver X W.W).left.app ⟨op S⟩).toFunctor.obj
            ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) =
          (W.W.toStackOver X).str ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) :=
        StackOver.Hom.str_app (ClosedSubstack.inclusionOver X W.W) S
          ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)
      have hstr : X.str (((qM ≫ (ClosedSubstack.inclusionOver X W.W).left).app ⟨op S⟩).toFunctor.obj
            ⟨⟨h⟩⟩) = XT.str ⟨⟨h⟩⟩ := by
        change X.str (((ClosedSubstack.inclusionOver X W.W).left.app ⟨op S⟩).toFunctor.obj
            ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩)) = XT.str ⟨⟨h⟩⟩
        rw [hincl, hqstr S h]
        rfl
      exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ B)))) hstr
    exact hom_eq (yoneda.obj B) (eqToHom hL ≫ h2 ≫ eqToHom hR)
  exact ⟨p₀Left, hp₀_toBase, ⟨hp₀_nu⟩⟩

end HodgeAtoms.Stack
