module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fiber_cancel
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.off_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order Opposite
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The coefficient of a fundamental cycle after a closed embedding
is the length read at any generic chart lift, and zero off its image. -/
theorem regularSpecialization_imageLength {K : Type} [Field K]
    {X N : StackOver (Spec (.of K))} (hX : IsSeparatedDMFiniteType X) (hN : IsSeparatedDMFiniteType N)
    (p : StackOver.Hom X N) (hp : IsClosedImmersion p.left) (hpr : IsProperMorphismDMStacks hX hN p)
    (F : ClosedSubstack X.X) (d : ℤ) (η : StackPoints N.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d)
    (l : ℤ) (hl : ((η ∉ stackPointsMap p.left '' Set.range F.pointsMap ∧ l = 0) ∨
      ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
        (u : StackInGroupoids.Hom (schemeStack A) F.toStack)
        (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
        (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
        (a : A) (_ : a ∈ genericPoints A),
        letI := hA
        let ξ := StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left) a
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = d) ∧
        stackPointsMap p.left ξ = η ∧
        l = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ))) :
    rationalCyclePointCoefficient η ((rationalCycleBasisComparison N hN d).choose
      (cyclePushforward hX hN p hpr d
        (closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose)) = (l : ℚ) := by
  rcases hl with ⟨ho, rfl⟩ | h
  · rw [regularSpecialization_offSupport hX hN p hpr F d η hη ho]
    simp
  · obtain ⟨A, hA, u, aK, hft, he, hs, a, ha, hξ, hmap, rfl⟩ := h
    letI := hA
    letI := hft
    have hgen := regularSpecialization_genericLength hX F u aK he hs a ha d hξ
    have htξ : StackPoints.ofScheme
        ((Pseudofunctor.ofPresheafMap (yoneda.map (A.fromSpecResidueField a))).vcomp
          (u.vcomp (F.inclusionOver X).left)) (IsLocalRing.closedPoint (A.residueField a)) =
        StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left) a := by
      have h1 := StackPoints.ofScheme_precomp (u.vcomp (F.inclusionOver X).left)
        (A.fromSpecResidueField a) (IsLocalRing.closedPoint (A.residueField a))
      exact h1.trans (congrArg (StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left))
        (Scheme.fromSpecResidueField_apply a (IsLocalRing.closedPoint (A.residueField a))))
    have htη : StackPoints.ofScheme
        (((Pseudofunctor.ofPresheafMap (yoneda.map (A.fromSpecResidueField a))).vcomp
          (u.vcomp (F.inclusionOver X).left)).vcomp p.left)
        (IsLocalRing.closedPoint (A.residueField a)) = η :=
      (stackPointsMap_ofScheme_comp _ p.left _).symm.trans
        ((congrArg (stackPointsMap p.left) htξ).trans hmap)
    obtain ⟨m, hm, hd⟩ := hξ
    obtain ⟨n, hn, hnd⟩ := hη
    have hξt : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
        (StackPoints.ofScheme
          ((Pseudofunctor.ofPresheafMap (yoneda.map (A.fromSpecResidueField a))).vcomp
            (u.vcomp (F.inclusionOver X).left)) (IsLocalRing.closedPoint (A.residueField a))) = m ∧
        (m : ℤ) = d :=
      ⟨m, (congrArg (fun q => @height _ (specializationPreorder (StackPoints X.X)) q) htξ).trans hm,
        hd⟩
    have hηt : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X))
        (StackPoints.ofScheme
          (((Pseudofunctor.ofPresheafMap (yoneda.map (A.fromSpecResidueField a))).vcomp
            (u.vcomp (F.inclusionOver X).left)).vcomp p.left)
          (IsLocalRing.closedPoint (A.residueField a))) = m ∧ (m : ℤ) = d :=
      ⟨n, (congrArg (fun q => @height _ (specializationPreorder (StackPoints N.X)) q) htη).trans hn,
        hnd⟩
    have hemb := regularSpecialization_embeddedCoefficient hX hN p hp hpr d
      (closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose
      ((Pseudofunctor.ofPresheafMap (yoneda.map (A.fromSpecResidueField a))).vcomp
        (u.vcomp (F.inclusionOver X).left)) hξt hηt
    rw [← htη]
    refine hemb.trans ?_
    refine (congrArg (fun q => rationalCyclePointCoefficient q _) htξ).trans ?_
    exact hgen

end HodgeAtoms.Stack
