module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.strict_transform_open_eq
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.strict_transform_meets_open
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure.pure_closed_substack_maximal_dim
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_closed_substack_flat_pullback_dimension
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral.open_closure_eq
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.chart_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_dense
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_flat_closed_substack
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.Rigidity
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierIntegralComponents
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SmoothIrreducibleStratification

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

/-- Every flat extension of the given pure substack has the expected
dimension on all maximal components, including those meeting the zero fibre. -/
theorem regularSpecialization_flatDimension {K : Type} [Field K]
    {T' T V : StackOver (Spec (CommRingCat.of K))} {i : StackOver.Hom T' T}
    {testV : StackOver.Hom V T} {c : ℕ}
    {hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct testV i)}
    (G : RefinedGysinGeometry i testV c hP) (hV : IsSeparatedDMFiniteType V)
    (CE : ClosedSubstack V.X) (d : ℤ) (hd : 0 ≤ d)
    (hpure : ∀ x : GeometricPoint (CE.toStackOver V).X, HasDimensionAt (CE.toStackOver V) x d) :
    let D := G.deformation
    ∀ L : ClosedSubstack D.total.X,
      L.inverseImage (D.zero.openComplement D.total).2.left =
        CE.inverseImage D.openProjection.left →
      IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) →
      ∀ A : IntegralClosedSubstack D.total, A.W ≤ L →
        (∀ B : IntegralClosedSubstack D.total, B.W ≤ L → A.W ≤ B.W → B.W ≤ A.W) →
        A.dimension = WithBot.some (Int.toNat (d + 1) : ℕ∞) := by
  classical
  intro D L hopen hflat
  obtain ⟨_, hU, -, hj, hjdim, -⟩ :=
    stackDeformationSpecialization_spec D hV G.deformationFinite G.parameterFlat
      G.openFlat G.openDim d
  let Uopen := (D.zero.openComplement D.total).1
  let jopen := (D.zero.openComplement D.total).2
  let jleft : StackInGroupoids.Hom Uopen.X D.total.X := jopen.left
  let Lopen : ClosedSubstack Uopen.X := CE.inverseImage D.openProjection.left
  have hLopen_dim : ∀ x : GeometricPoint (Lopen.toStackOver Uopen).X,
      HasDimensionAt (Lopen.toStackOver Uopen) x ((Int.toNat (d + 1) : ℕ) : ℤ) := by
    intro x
    have h := dmClosedSubstackFlatPullbackDimension hU hV D.openProjection
      G.openFlat G.openDim CE hpure x
    have hcast : ((Int.toNat (d + 1) : ℕ) : ℤ) = d + (1 : ℕ) := by
      have : 0 ≤ d + 1 := by omega
      exact Int.toNat_of_nonneg this
    rw [hcast]
    exact h
  have hdim_of_W_eq : ∀ (X₁ X₂ : IntegralClosedSubstack D.total),
      X₁.W = X₂.W → X₁.dimension = X₂.dimension := by
    rintro ⟨_, _, _, W₁, _, hat₁, _, d₁, hdim₁⟩ ⟨_, _, _, W₂, _, _, _, d₂, hdim₂⟩ hW
    dsimp only at hW ⊢
    subst hW
    obtain ⟨U₁, p₁, hE₁, hS₁⟩ := hat₁
    exact (hdim₁ U₁ p₁ hE₁ hS₁).symm.trans (hdim₂ U₁ p₁ hE₁ hS₁)
  have hinv_mono : ∀ {F₁ F₂ : ClosedSubstack D.total.X},
      F₁ ≤ F₂ → F₁.inverseImage jleft ≤ F₂.inverseImage jleft := by
    intro F₁ F₂ hF
    refine ClosedSubstack.le_iff.mpr fun S x hx => ?_
    rw [ClosedSubstack.mem_inverseImage_iff F₁ jleft S x] at hx
    rw [ClosedSubstack.mem_inverseImage_iff F₂ jleft S x]
    exact ClosedSubstack.le_iff.mp hF S _ hx
  intro A hAL hAmax
  have hnotZ : ¬ A.W ≤ D.zero :=
    flat_closedSubstack_maximal_not_le_zero D G.deformationFinite L hflat A hAL hAmax
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.total.X) :=
    dmFiniteTypeProperStacks.pointsTopology D.total.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Uopen.X) :=
    dmFiniteTypeProperStacks.pointsTopology Uopen.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points A.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology A.W.toStack
  let φ : dmFiniteTypeProperStacks.points Uopen.X → dmFiniteTypeProperStacks.points D.total.X :=
    stackPointsMap jleft
  have hφ_openEmb : Topology.IsOpenEmbedding φ :=
    openComplementPointsMap_isOpenEmbedding D.total D.zero
  let S₀ : Set (dmFiniteTypeProperStacks.points Uopen.X) :=
    φ ⁻¹' Set.range (ClosedSubstack.pointsMap A.W)
  have hA_irr : IsIrreducible (Set.range (ClosedSubstack.pointsMap A.W)) := by
    have := A.irreducible
    have h := (IrreducibleSpace.isIrreducible_univ _).image A.W.pointsMap
      A.W.pointsMap_embedding.continuous.continuousOn
    rwa [Set.image_univ] at h
  have hS₀_closed : IsClosed S₀ :=
    A.W.pointsMap_isClosed_range.preimage hφ_openEmb.continuous
  have hS₀_nonempty : S₀.Nonempty := by
    by_contra hemp
    apply hnotZ
    refine integralClosedSubstack_le_of_range_points_subset A D.zero ?_
    rintro p ⟨q, rfl⟩
    induction q using Quot.ind with
    | _ a =>
      by_contra hnot
      have hnot_prop : ¬ D.zero.objects.prop ⟨op a.S⟩ a.x.1 := by
        intro hmem
        exact hnot ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x.1, hmem⟩⟩, rfl⟩
      obtain ⟨y, hy⟩ := ClosedSubstack.openComplement_fieldPoint D.total D.zero
        ⟨a.S, a.isSpecOfField, a.x.1⟩ hnot_prop
      have hmemS₀ : (Quot.mk _ ⟨a.S, a.isSpecOfField, y⟩ :
          dmFiniteTypeProperStacks.points Uopen.X) ∈ S₀ := by
        show φ (Quot.mk _ ⟨a.S, a.isSpecOfField, y⟩) ∈ Set.range (ClosedSubstack.pointsMap A.W)
        dsimp only [φ]
        rw [stackPointsMap_mk]
        exact ⟨Quot.mk _ a, by
          change (show dmFiniteTypeProperStacks.points D.total.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.1⟩) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, (jopen.left.app ⟨op a.S⟩).toFunctor.obj y⟩
          rw [hy]⟩
      exact hemp ⟨_, hmemS₀⟩
  have hImg_eq : φ '' S₀ = Set.range φ ∩ Set.range (ClosedSubstack.pointsMap A.W) :=
    Set.image_preimage_eq_inter_range.trans (Set.inter_comm _ _)
  have hImg_irr : IsIrreducible (φ '' S₀) := by
    rw [hImg_eq]
    exact Stacks.IsIrreducible.open_inter hA_irr hφ_openEmb.isOpen_range
      (hImg_eq ▸ hS₀_nonempty.image φ)
  have hS₀_irr : IsIrreducible S₀ := by
    refine ⟨hS₀_nonempty, fun U₁ U₂ hU₁ hU₂ hne₁ hne₂ => ?_⟩
    have hV₁ : IsOpen (φ '' U₁) := hφ_openEmb.isOpenMap U₁ hU₁
    have hV₂ : IsOpen (φ '' U₂) := hφ_openEmb.isOpenMap U₂ hU₂
    have hne₁' : (φ '' S₀ ∩ φ '' U₁).Nonempty := by
      obtain ⟨x, hxS, hxU⟩ := hne₁
      exact ⟨φ x, ⟨x, hxS, rfl⟩, ⟨x, hxU, rfl⟩⟩
    have hne₂' : (φ '' S₀ ∩ φ '' U₂).Nonempty := by
      obtain ⟨x, hxS, hxU⟩ := hne₂
      exact ⟨φ x, ⟨x, hxS, rfl⟩, ⟨x, hxU, rfl⟩⟩
    obtain ⟨_, ⟨x, hxS, rfl⟩, ⟨y₁, hy₁, hxy₁⟩, ⟨y₂, hy₂, hxy₂⟩⟩ :=
      hImg_irr.2 (φ '' U₁) (φ '' U₂) hV₁ hV₂ hne₁' hne₂'
    have hx₁ : y₁ = x := hφ_openEmb.injective hxy₁
    have hx₂ : y₂ = x := hφ_openEmb.injective hxy₂
    exact ⟨x, hxS, hx₁ ▸ hy₁, hx₂ ▸ hy₂⟩
  obtain ⟨A₀, hA₀⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Uopen
    ⟨hU.1, hU.2.1, hU.2.2⟩ S₀ hS₀_closed hS₀_irr
  obtain ⟨Abar, hAbar_dim, hAbar_notZ, hAbar_inv⟩ :=
    openComplement_integralClosure_strict D.total D.zero G.deformationFinite hU hj hjdim A₀
  have hA₀_le_invA : A₀.W ≤ A.W.inverseImage jleft := by
    refine integralClosedSubstack_le_of_range_points_subset A₀ (A.W.inverseImage jleft) ?_
    rintro p ⟨q, rfl⟩
    induction q using Quot.ind with
    | _ b =>
      have hbS₀ : (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.1⟩ :
          dmFiniteTypeProperStacks.points Uopen.X) ∈ S₀ := (hA₀ ⟨b.S, b.isSpecOfField, b.x.1⟩).mp b.x.2
      have hmemA : φ (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.1⟩) ∈
          Set.range (ClosedSubstack.pointsMap A.W) := hbS₀
      dsimp only [φ] at hmemA
      rw [stackPointsMap_mk] at hmemA
      obtain ⟨r, hr⟩ := hmemA
      induction r using Quot.ind with
      | _ c =>
        have hc : A.W.objects.prop ⟨op b.S⟩ ((jleft.app ⟨op b.S⟩).toFunctor.obj b.x.1) :=
          ClosedSubstack.mem_of_points_eq A.W
            ⟨b.S, b.isSpecOfField, (jleft.app ⟨op b.S⟩).toFunctor.obj b.x.1⟩
            ⟨c.S, c.isSpecOfField, c.x.1⟩ hr.symm c.x.2
        exact ⟨Quot.mk _ ⟨b.S, b.isSpecOfField,
          ⟨b.x.1, (ClosedSubstack.mem_inverseImage_iff A.W jleft _ b.x.1).mpr hc⟩⟩, rfl⟩
  have hAbar_le_A : Abar.W ≤ A.W :=
    IntegralClosedSubstack.le_of_openComplement Abar D.zero A.W hAbar_notZ
      (hAbar_inv.trans_le hA₀_le_invA)
  have hA_le_Abar : A.W ≤ Abar.W := by
    refine integralClosedSubstack_le_of_range_points_subset A Abar.W ?_
    have hsub_cl : Set.range (ClosedSubstack.pointsMap A.W) ⊆
        closure (Set.range (ClosedSubstack.pointsMap A.W) ∩ Set.range φ) :=
      Stacks.Divisors.subset_closure_inter_of_isIrreducible hA_irr hφ_openEmb.isOpen_range
        (by rw [Set.inter_comm, ← hImg_eq]; exact hS₀_nonempty.image φ)
    refine hsub_cl.trans (closure_minimal ?_ (ClosedSubstack.pointsMap_isClosed_range Abar.W))
    rw [Set.inter_comm, ← hImg_eq]
    rintro _ ⟨p, hpS₀, rfl⟩
    induction p using Quot.ind with
    | _ b =>
      rcases b with ⟨bS, hbS, bx⟩
      have hbA₀ : A₀.W.objects.prop ⟨op bS⟩ bx := (hA₀ ⟨bS, hbS, bx⟩).mpr hpS₀
      have hbInv : (Abar.W.inverseImage jleft).objects.prop ⟨op bS⟩ bx :=
        hAbar_inv.symm ▸ hbA₀
      have hbAbar : Abar.W.objects.prop ⟨op bS⟩ ((jleft.app ⟨op bS⟩).toFunctor.obj bx) :=
        (ClosedSubstack.mem_inverseImage_iff Abar.W jleft _ bx).mp hbInv
      dsimp only [φ]
      rw [stackPointsMap_mk]
      exact ⟨Quot.mk _ ⟨bS, hbS, ⟨_, hbAbar⟩⟩, rfl⟩
  have hA_eq_Abar : A.W = Abar.W := le_antisymm hA_le_Abar hAbar_le_A
  have hA₀_le_Lopen : A₀.W ≤ Lopen := by
    have h1 : Abar.W.inverseImage jleft ≤ L.inverseImage jleft :=
      hinv_mono (hA_eq_Abar ▸ hAL)
    change Abar.W.inverseImage (D.zero.openComplement D.total).2.left ≤
      L.inverseImage (D.zero.openComplement D.total).2.left at h1
    rw [hAbar_inv, hopen] at h1
    exact h1
  have hA₀_max : ∀ B₀ : IntegralClosedSubstack Uopen, B₀.W ≤ Lopen →
      A₀.W ≤ B₀.W → B₀.W ≤ A₀.W := by
    intro B₀ hB₀L hA₀B₀
    obtain ⟨Bbar, -, hBbar_notZ, hBbar_inv⟩ :=
      openComplement_integralClosure_strict D.total D.zero G.deformationFinite hU hj hjdim B₀
    have hBbar_le_L : Bbar.W ≤ L :=
      IntegralClosedSubstack.le_of_openComplement Bbar D.zero L hBbar_notZ
        (by rw [hBbar_inv, hopen]; exact hB₀L)
    have hA_le_Bbar : A.W ≤ Bbar.W := by
      rw [hA_eq_Abar]
      exact IntegralClosedSubstack.le_of_openComplement Abar D.zero Bbar.W hAbar_notZ
        (by rw [hAbar_inv, hBbar_inv]; exact hA₀B₀)
    have hBbar_le_A : Bbar.W ≤ A.W := hAmax Bbar hBbar_le_L hA_le_Bbar
    rw [← hBbar_inv, ← hAbar_inv, ← hA_eq_Abar]
    exact hinv_mono hBbar_le_A
  have hA₀_dim : A₀.dimension = WithBot.some (Int.toNat (d + 1) : ℕ∞) :=
    maximal_integralClosedSubstack_dimension_of_hasDimensionAt Uopen hU Lopen (Int.toNat (d + 1))
      hLopen_dim A₀ hA₀_le_Lopen hA₀_max
  exact (hdim_of_W_eq A Abar hA_eq_Abar).trans (hAbar_dim.trans hA₀_dim)

end HodgeAtoms.Stack
