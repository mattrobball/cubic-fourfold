module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_regular
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.field_case
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Every maximal integral closed substack of a closed substack of a deformation space that is
flat over the affine line avoids being contained in the zero fibre. -/
theorem flat_closedSubstack_maximal_not_le_zero
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hD : IsSeparatedDMFiniteType D.total)
    (L : ClosedSubstack D.total.X)
    (hflat : IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter))
    (A : IntegralClosedSubstack D.total) (hAL : A.W ≤ L)
    (hAmax : ∀ B : IntegralClosedSubstack D.total, B.W ≤ L → A.W ≤ B.W → B.W ≤ A.W) :
    ¬ A.W ≤ D.zero := by
  classical
  let hD' : IsDeligneMumford D.total.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack D.total ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack D.total := ⟨hD.1, hD.2.1, hD.2.2⟩
  obtain ⟨U_L, p_L, pUL, hpUL_lft, hpE, hpS⟩ :=
    ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType D.total hD' L
  have : LocallyOfFiniteType pUL := hpUL_lft
  have : IsLocallyNoetherian U_L := LocallyOfFiniteType.isLocallyNoetherian pUL
  obtain ⟨τ, hτ, -⟩ :=
    schemeStackHom_representation (p_L.vcomp ((L.inclusionOver D.total).left.vcomp D.parameter))
  have hτFlat : Flat τ :=
    flat_of_isFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) hflat
      p_L hpE hpS τ hτ
  obtain ⟨J_A, i_A, q_A, hi_A, hJ_A, hqE, hqS, -, hpt_A, -, -, j_A, hj_A⟩ :=
    exists_component_atlas L p_L pUL hpE hpS A hAL
  obtain ⟨η, hη, hη_mem⟩ :=
    Stacks.AlgebraicGeometry.exists_mem_genericPoints_mem_closure (i_A.base j_A)
  obtain ⟨B, hBL, -, hBcl⟩ :=
    exists_component_of_genericPoint hD' L p_L pUL hpE hpS η hη
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.total.X) :=
    dmFiniteTypeProperStacks.pointsTopology D.total.X
  let fL : U_L → StackPoints D.total.X :=
    StackPoints.ofScheme (p_L.vcomp (L.inclusionOver D.total).left)
  have hfL_cont : Continuous fL := by
    rw [continuous_def]
    intro s hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) U_L (p_L.vcomp (L.inclusionOver D.total).left)
  have hclA : closure {fL (i_A.base j_A)} = Set.range (ClosedSubstack.pointsMap A.W) := by
    exact (congrArg (fun p => closure {p}) (hpt_A j_A).symm).trans
      (closure_ofScheme_eq_range_of_genericPoint A q_A hqE hqS j_A hj_A)
  have hAB : A.W ≤ B.W := by
    refine integralClosedSubstack_le_of_range_points_subset A B.W ?_
    rw [← hclA]
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (ClosedSubstack.pointsMap_isClosed_range B.W)
    rw [← hBcl]
    have hcl_img : fL '' closure ({η} : Set U_L) ⊆ closure (fL '' {η}) :=
      image_closure_subset_closure_image hfL_cont
    rw [Set.image_singleton] at hcl_img
    exact hcl_img ⟨i_A.base j_A, hη_mem, rfl⟩
  have hBA : B.W ≤ A.W := hAmax B hBL hAB
  intro hAZ
  have hη_in_zero : fL η ∈ Set.range (ClosedSubstack.pointsMap D.zero) :=
    range_pointsMap_subset_of_le' (hBA.trans hAZ) (hBcl ▸ subset_closure rfl)
  -- Lift `U_L.fromSpecResidueField η` into `D.zero`, hence factor its parameter through `0`.
  let kη := U_L.residueField η
  let Sη : Scheme.{u} := Spec (CommRingCat.of kη)
  let ιη : Sη ⟶ U_L := U_L.fromSpecResidueField η
  let hSη : IsSpecOfField Sη := IsSpecOfField.ofSpec (CommRingCat.of kη) (Field.toIsField kη)
  let sη : Sη := IsLocalRing.closedPoint kη
  have hsη : ιη.base sη = η := U_L.fromSpecResidueField_apply η sη
  let bη : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op Sη⟩
  let Pη : StackInGroupoids.Hom (schemeStack U_L) D.total.X :=
    p_L.vcomp (L.inclusionOver D.total).left
  let w₀ : (schemeStack U_L).toSchPseudofunctor.obj bη :=
    (⟨⟨ιη⟩⟩ : ULift.{u + 1} (Discrete (Sη ⟶ U_L)))
  let xη : D.total.X.toSchPseudofunctor.obj bη := (Pη.app bη).toFunctor.obj w₀
  have hxη_zero : D.zero.objects.prop bη xη := by
    refine ClosedSubstack.mem_of_isSpecOfField_of_points D.zero hSη xη sη ?_
    have h₁ : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιη).vcomp Pη) sη =
        StackPoints.ofScheme Pη η :=
      (StackPoints.ofScheme_precomp Pη ιη sη).trans (congrArg (StackPoints.ofScheme Pη) hsη)
    have h₂ : ((HodgeAtoms.schemeStackMap ιη).app bη).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Sη ⟶ Sη)) from ⟨⟨𝟙 Sη⟩⟩) = w₀ :=
      congrArg (fun m : Sη ⟶ U_L => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (Sη ⟶ U_L))))
        (Category.id_comp ιη)
    have h₃ : StackPoints.ofObj xη sη = StackPoints.ofScheme Pη η :=
      (congrArg (fun z => StackPoints.ofObj ((Pη.app bη).toFunctor.obj z) sη) h₂.symm).trans
        ((StackPoints.ofScheme_eq_ofObj ((HodgeAtoms.schemeStackMap ιη).vcomp Pη) sη).symm.trans h₁)
    rw [h₃]
    exact hη_in_zero
  obtain ⟨cell, -⟩ := D.zero_isFibre.exists_lift_isEquivalence
  let zη : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj bη := ⟨xη, hxη_zero⟩
  let vη : Sη ⟶ Spec (CommRingCat.of K) :=
    (((D.zero.toStackOver D.total).toBase.app bη).toFunctor.obj zη).down.as
  let zs : Spec (CommRingCat.of K) ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) :=
    AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K))) fun _ => 0
  have hzero_fac : ιη ≫ τ = vη ≫ zs := by
    have h1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell bη)).app zη
    have hL1 : ((D.parameter.app bη).toFunctor.obj xη).down.as = ιη ≫ τ := by
      have h := congrArg (fun η' : (schemeStack U_L).toSchPseudofunctor ⟶
          (schemeStack (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)))).toSchPseudofunctor =>
          ((η'.app bη).toFunctor.obj w₀).down.as) hτ
      exact h
    have hR1 : (((schemeStackMap zs).app bη).toFunctor.obj
        (((D.zero.toStackOver D.total).toBase.app bη).toFunctor.obj zη)).down.as =
        vη ≫ zs := rfl
    exact hL1.symm.trans ((Discrete.eq_of_hom h1.inv).trans hR1)
  have hnotMem : η ∉ Set.range ιη.base :=
    notMem_range_zeroFibre_of_flat ιη τ vη hzero_fac η hη
  exact hnotMem ⟨sη, hsη⟩

end HodgeAtoms.Stack
