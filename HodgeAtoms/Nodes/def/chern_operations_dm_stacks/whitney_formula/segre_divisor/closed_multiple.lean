module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.pushforward_into_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the pushforward of `[w]` is a nonzero multiple of `[V]`, then the morphism sends `w`
into `V`. -/
theorem mapsInto_of_cyclePushforward_single {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (c : ℚ) (hc : c ≠ 0)
    (h : cyclePushforward hX hY p hp k (Finsupp.single w 1) = Finsupp.single V c)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T)
    (hx : w.1.W.objects.prop T x) :
    V.1.W.objects.prop T ((p.left.app T).toFunctor.obj x) := by
  obtain ⟨V', r, d, -, ⟨α⟩, -, -, hEq, hZero⟩ := cyclePushforward_single_spec hX hY p hp k w
  by_cases hV' : V'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · have hs := (hEq hV').symm.trans h
    rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hs with ⟨hVV, -⟩ | ⟨-, h0⟩
    · obtain ⟨i⟩ := strongTrans_iso_app_obj α (L := T.as.unop) ⟨x, hx⟩
      have hmem : V'.W.objects.prop T
          (((V'.W.inclusionOver Y).left.app T).toFunctor.obj
            ((r.left.app T).toFunctor.obj ⟨x, hx⟩)) :=
        ((r.left.app T).toFunctor.obj ⟨x, hx⟩).2
      have : (V'.W.objects.prop T).IsClosedUnderIsomorphisms :=
        V'.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      have hres := (V'.W.objects.prop T).prop_of_iso i hmem
      rw [← hVV]
      exact hres
    · exact absurd h0 hc
  · exact absurd ((Finsupp.single_eq_zero).mp (h.symm.trans (hZero hV'))) hc

/-- Let `ι : X' ⟶ X` be proper and induce an equivalence of `X'` with a closed substack `T`.
If `V ≤ T` is integral of dimension `k` and the preimage of `V` lies in an integral `Z'` of
dimension `k`, then `[V]` is the pushforward of a multiple of `[Z']`. -/
theorem single_eq_cyclePushforward_of_le {K : Type u} [Field K]
    {X' X : StackOver (Spec (CommRingCat.of K))}
    (hX' : IsDeligneMumford X'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X')
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (ι : StackOver.Hom X' X) (hι : IsProperMorphismDMStacks hX' hX ι)
    (T : ClosedSubstack X.X) (e : StackOver.Hom X' (T.toStackOver X))
    (he : e.left.IsFiberwiseEquiv) (heι : e.left ≫ (T.inclusionOver X).left = ι.left) (k : ℤ)
    (V : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (hle : V.1.W ≤ T)
    (Z' : {W : IntegralClosedSubstack X' //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hZ' : ∀ (A : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X'.X.toSchPseudofunctor.obj A),
      V.1.W.objects.prop A ((ι.left.app A).toFunctor.obj x) → Z'.1.W.objects.prop A x) :
    ∃ c : ℚ, Finsupp.single V 1 = cyclePushforward hX' hX ι hι k (Finsupp.single Z' c) := by
  obtain ⟨hT, hU, hi, hj, hjdim, -, -⟩ := chowLocalizationSequence X T hX
  obtain ⟨w, hw⟩ := chowLocalizationKernelClosedPreimageOfContained X T hX hT hU hi hj hjdim k V hle
  obtain ⟨g, hg, ⟨α⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hgp : IsProperMorphismDMStacks hT hX' g :=
    (equiv_isProper_flat_pureDimensionZero hT hX' g hg).1
  have hmem : ∀ (A : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (T.toStackOver X).X.toSchPseudofunctor.obj A),
      w.1.W.objects.prop A x → Z'.1.W.objects.prop A ((g.left.app A).toFunctor.obj x) := by
    intro A x hx
    apply hZ'
    have h1 := mapsInto_of_cyclePushforward_single hT hX (T.inclusionOver X) hi k w V 1 one_ne_zero
      hw A x hx
    obtain ⟨i⟩ := strongTrans_iso_app_obj α (L := A.as.unop) x
    have : (V.1.W.objects.prop A).IsClosedUnderIsomorphisms :=
      V.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms A
    have h2 := (V.1.W.objects.prop A).prop_of_iso
      ((((T.inclusionOver X).left.app A).toFunctor.mapIso i).symm) h1
    rw [← heι]
    exact h2
  obtain ⟨c, hc⟩ := cyclePushforward_single_of_mapsInto hT hX' g hgp k w Z' hmem
  have hid : IsProperMorphismDMStacks hT hT (𝟙 (T.toStackOver X).toOver) :=
    dmStackProperIdentity (T.toStackOver X) hT
  have hiso : Nonempty (((show (T.toStackOver X).X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor
        from g.left) ≫ (show X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ι.left)) ≅
      ((show (T.toStackOver X).X.toSchPseudofunctor ⟶ (T.toStackOver X).X.toSchPseudofunctor from
          (𝟙 (T.toStackOver X).toOver : StackOver.Hom _ _).left) ≫
        (show (T.toStackOver X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (T.inclusionOver X).left))) := by
    rw [← heι]
    exact ⟨(Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso α (show (T.toStackOver X).X.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from (T.inclusionOver X).left)⟩
  have hcomp := LinearMap.congr_fun (cyclePushforward_comp_eq_of_iso hT hX' hT hX g ι
    (𝟙 (T.toStackOver X).toOver) (T.inclusionOver X) hgp hι hid hi hiso k) (Finsupp.single w 1)
  have hidpush : cyclePushforward hT hT (𝟙 (T.toStackOver X).toOver) hid k = LinearMap.id :=
    (properCyclePushforwardFunctoriality (T.toStackOver X) hT k).1 hid
  refine ⟨c, ?_⟩
  simp only [LinearMap.comp_apply, hidpush, LinearMap.id_apply] at hcomp
  rw [← hw, ← hcomp, hc]

end HodgeAtoms.Stack
