module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SmoothIrreducibleStratification

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- Restrict a reduced locally Noetherian atlas to the interior of one component. -/
theorem exists_integral_frame_chart (Y : StackOver (Spec (CommRingCat.of ℂ)))
    (V : IntegralClosedSubstack Y) :
    ∃ (U : Scheme.{0}) (_ : IsIntegral U)
      (u : StackInGroupoids.Hom (schemeStack U) V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) u := by
  obtain ⟨A,p,hp,hs⟩ := V.etaleAtlas_exists
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    ⟨hp.1,hp.2.1,fun T a => by
      obtain ⟨R,π,h⟩ := hp.2.2 T a
      exact ⟨R,π,inferInstance⟩⟩
  let P : SmoothAtlas V.W.toStack.toSchPseudofunctor := ⟨A,p,hsm,hs⟩
  have : IsLocallyNoetherian A := isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack
    (wholeIntegralClosedSubstack Y V).isFiniteType P
  have : IsReduced A := V.etaleAtlases_reduced A p hp hs
  let _ := dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
  obtain ⟨x⟩ := (inferInstance : Nonempty (dmFiniteTypeProperStacks.points V.W.toStack))
  obtain ⟨a,_⟩ := (points_atlas_and_space_agreement.2 P).2.2 x
  let C := irreducibleComponent (show A from a)
  have hc : C ∈ irreducibleComponents A := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨b,hb⟩ := TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents hc
  let U : A.Opens := ⟨interior C,isOpen_interior⟩
  have hi : IsIrreducible (interior C ∩ C) :=
    Stacks.IsIrreducible.open_inter hc.1 isOpen_interior ⟨b,hb,interior_subset hb⟩
  rw [Set.inter_eq_left.mpr interior_subset] at hi
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hi
  have hu : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom (yoneda.map U.ι)) :=
    (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map U.ι)).1
      ((schemeYoneda_morphism_isEtale_iff A U.toScheme U.ι).1 inferInstance)
  exact ⟨U.toScheme,isIntegral_of_irreducibleSpace_of_isReduced _,_,
    compositionRepresentableEtale _ p hu hp⟩

/-- Every dominant field object of a nonempty étale chart lies over the dense open. -/
theorem generic_frame_mem {X : StackInGroupoids.{0}}
    (B : Set (dmFiniteTypeProperStacks.points X))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) B)
    (T : ClosedSubstack X)
    (hT : ∀ a : StackFieldPoint X.toSchPseudofunctor,
      T.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points X from Quot.mk _ ⟨a.S,a.isSpecOfField,a.x⟩) ∉ B)
    {U : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack U) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    {K : Type} [Field K] (g : Spec (CommRingCat.of K) ⟶ U) (hg : IsDominant g) :
    let y := (u.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩
    (T.openComplementObjects X).prop ⟨op (Spec (CommRingCat.of K))⟩
      ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) := by
  intro y
  let _ := dmFiniteTypeProperStacks.pointsTopology X
  have ho := etaleChart_isOpenMap u hu Set.univ isOpen_univ
  obtain ⟨b⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  obtain ⟨_,hc,⟨c,_,rfl⟩⟩ := hd.exists_mem_open ho ⟨_,g b,Set.mem_univ _,rfl⟩
  rw [StackPoints.ofScheme_eq_ofObj] at hc
  obtain ⟨a,ha⟩ := g.denseRange.exists_mem_open (hB.preimage (ofObj_continuous y)) ⟨c,hc⟩
  intro F _ f hf
  let S := Spec (CommRingCat.of F)
  obtain ⟨v⟩ := (inferInstance : Nonempty S)
  let z := (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
  have hz : StackPoints.ofObj ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) v ∈ B := by
    rw [ofObj_map,Subsingleton.elim (f v) a]
    dsimp only [z]
    rw [ofObj_map]
    exact ha
  rw [StackPoints.ofObj_eq_quot_mk] at hz
  have := T.isClosedUnderMapObj
  exact (hT ⟨Spec (S.residueField v),⟨S.residueField v,Field.toIsField _,⟨Iso.refl _⟩⟩,_⟩).mp
    (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj
      T.objects hf (S.fromSpecResidueField v).op.toLoc) hz

end HodgeAtoms.Stack
