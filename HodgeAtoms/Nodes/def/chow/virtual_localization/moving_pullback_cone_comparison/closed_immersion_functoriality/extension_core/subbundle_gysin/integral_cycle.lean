module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_cycle
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_dense
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin.zero_fibre_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin.zero_fibre_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_gysin.inverse_image_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Let the zero fibre `C` of the deformation space of `w : W ⟶ Z` be closed in `E` over `W`, with
`q : E ⟶ W`. If the preimage in `E` of an integral closed substack `V` of `Z` is integral of the
dimension of `V`, then specializing the class of `V` and pushing forward to `E` gives the class of
that preimage. -/
theorem push_stackDeformationSpecialization_integral {k : Type} [Field k]
    {W Z E : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total)) (hE : IsSeparatedDMFiniteType E)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (embed : StackOver.Hom (D.zero.toStackOver D.total) E)
    (embedClosed : IsClosedImmersion embed.left)
    (embedProper : IsProperMorphismDMStacks hC hE embed)
    (q : StackOver.Hom E W)
    (overCentre : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (D.zero.toStackOver D.total).X.toSchPseudofunctor) (G := W.X.toSchPseudofunctor))
      (embed.left.vcomp q.left) D.zeroProjection.left))
    (a : ℤ) (ha : 0 ≤ a) (V : IntegralClosedSubstack Z)
    (hV : V.dimension = WithBot.some (Int.toNat a : ℕ∞))
    (M : IntegralClosedSubstack E)
    (hM : M.W = (V.W.inverseImage w.left).inverseImage q.left)
    (hMd : M.dimension = WithBot.some (Int.toNat a : ℕ∞)) :
    chowProperPushforward k a hC hE embed embedProper
        (stackDeformationSpecialization D hZ hD ht hp hpdim a
          (closedSubstackFundamentalChowClass Z hZ V.W a)) =
      closedSubstackFundamentalChowClass E hE M.W a := by
  obtain ⟨L, hLd, hLn, ⟨V₀, u, v, hu, hv⟩, F, f, hf, hspec⟩ :=
    stackDeformationSpecialization_integral D hZ hD hC ht hp hpdim a ha V hV
  have ho : L.W.inverseImage (D.zero.openComplement D.total).2.left =
      V.W.inverseImage D.openProjection.left :=
    (closedSubstack_eq_inverseImage_of_isTwoCartesian _ L.W V₀ v hv).symm.trans
      (closedSubstack_eq_inverseImage_of_isTwoCartesian _ V.W V₀ u hu)
  have hF := closedSubstack_eq_inverseImage_of_isTwoCartesian _ L.W F f hf
  -- the closure lies over `V`
  have hLV : L.W ≤ V.W.inverseImage D.projection.left := by
    apply IntegralClosedSubstack.le_of_openComplement L D.zero _ hLn
    rw [ho, D.openProjection_left]
    refine ClosedSubstack.le_iff.mpr fun R x hx => ?_
    refine (ClosedSubstack.mem_inverseImage_iff _ _ R x).mpr ?_
    refine (ClosedSubstack.mem_inverseImage_iff V.W D.projection.left R _).mpr ?_
    exact (ClosedSubstack.mem_inverseImage_iff V.W _ R x).mp hx
  -- so the image of the zero fibre of the closure lies in the preimage of `V`
  have hFM : ∀ T x, F.objects.prop T x → M.W.objects.prop T ((embed.left.app T).toFunctor.obj x) := by
    intro T x hx
    rw [hF] at hx
    have h1 := (ClosedSubstack.mem_inverseImage_iff _ _ T _).mp (ClosedSubstack.le_iff.mp hLV T _
      ((ClosedSubstack.mem_inverseImage_iff L.W _ T x).mp hx))
    obtain ⟨e1⟩ := nonempty_obj_iso_of_stackHom_iso D.zeroProjection_comm T x
    obtain ⟨e2⟩ := nonempty_obj_iso_of_stackHom_iso overCentre T x
    have := V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    rw [hM]
    refine (ClosedSubstack.mem_inverseImage_iff _ q.left T _).mpr ?_
    refine (ClosedSubstack.mem_inverseImage_iff V.W w.left T _).mpr ?_
    exact (V.W.objects.prop T).prop_of_iso
      (e1.symm ≪≫ (w.left.app T).toFunctor.mapIso e2.symm) h1
  -- the zero fibre of the closure is not empty
  have hmeet : (Set.range (ClosedSubstack.pointsMap L.W) ∩
      Set.range (ClosedSubstack.pointsMap D.zero)).Nonempty := by
    obtain ⟨m⟩ : Nonempty (dmFiniteTypeProperStacks.points M.W.toStack) := by
      let := dmFiniteTypeProperStacks.pointsTopology M.W.toStack
      exact M.irreducible.toNonempty
    induction m using Quot.ind with
    | _ b =>
      have hb := ClosedSubstack.le_iff.mp hM.le _ _ b.x.property
      exact D.meets_zero_of_centre_point hZ V.W L.W ho
        ⟨b.S, b.isSpecOfField, ⟨(q.left.app _).toFunctor.obj b.x.obj,
          (ClosedSubstack.mem_inverseImage_iff _ q.left _ _).mp hb⟩⟩
  obtain ⟨R, hRF, hRd⟩ := exists_integralClosedSubstack_zeroFibre hD D.zero hC D.parameter _
    D.zero_isFibre L (Int.toNat a) (by
      rw [hLd]
      have h : (a + 1).toNat = a.toNat + 1 := by omega
      rw [h]
      rfl) hLn hmeet
  rw [← hF] at hRF
  obtain ⟨R', hR'd, hR', -⟩ := closedPushforward_integral_image hC hE embed embedClosed embedProper
    R a ⟨hRd, ha⟩
  have hle : R'.W ≤ M.W := by
    refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
    obtain ⟨x, hx, ⟨e⟩⟩ := (hR' T.as.unop y).mp hy
    have := M.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (M.W.objects.prop T).prop_of_iso e (hFM T x (ClosedSubstack.le_iff.mp hRF T x hx))
  have heq : R' = M := closedSubstack_eq_of_le_of_dimension_le R' M hle
    (by rw [hMd]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)) (by rw [hMd, hR'd])
  subst heq
  rw [hspec]
  refine (chowProperPushforward_fundamentalClass_of_image hC hE embed embedClosed embedProper F R'.W
    (le_antisymm ?_ ?_) ?_ a).symm
  · refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    obtain ⟨x', hx', ⟨e⟩⟩ :=
      (hR' T.as.unop _).mp ((ClosedSubstack.mem_inverseImage_iff _ embed.left T x).mp hx)
    have hff := isClosedImmersion_fibrewise_fullyFaithful embed.left embedClosed T.as.unop
    have := hff.1
    have := hff.2
    have := F.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (F.objects.prop T).prop_of_iso ((embed.left.app T).toFunctor.preimageIso e)
      (ClosedSubstack.le_iff.mp hRF T x' hx')
  · exact ClosedSubstack.le_iff.mpr fun T x hx =>
      (ClosedSubstack.mem_inverseImage_iff _ embed.left T x).mpr (hFM T x hx)
  · intro T y hy
    obtain ⟨x, -, e⟩ := (hR' T.as.unop y).mp hy
    exact ⟨x, e⟩

end HodgeAtoms.Stack
