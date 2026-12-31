module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import StacksFrontier.AlgebraicGeometry.Curves.StableLocus.NodalConnectedLocus
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (AtWorstNodalOfRelativeDimensionOne)

namespace HodgeAtoms.HilbertGraph

/-- The nodal locus of a proper flat family of finite presentation, in Tau Ceti's sense:
an open of the base through which a test morphism factors exactly when the pulled-back
family is at worst nodal of relative dimension one. -/
theorem exists_opens_atWorstNodal_pullback_iff {X S : Scheme.{0}} (π : X ⟶ S)
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π] :
    ∃ U : S.Opens, ∀ {T : Scheme.{0}} (a : T ⟶ S),
      (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔
        AtWorstNodalOfRelativeDimensionOne (pullback.snd π a) := by
  obtain ⟨U, hUstacks, hUmem⟩ :=
    Stacks.AlgebraicGeometry.exists_opens_isAtWorstNodal_restrict_and_forall_mem_iff π
  refine ⟨U, fun {T} a => ?_⟩
  have hUtau : AtWorstNodalOfRelativeDimensionOne (π ∣_ U) := by
    rw [AlgebraicGeometry.HasAffineProperty.eq_targetAffineLocally
      (AtWorstNodalOfRelativeDimensionOne)]
    intro W
    have : IsAffineOpen W.1 := W.2
    rw [TauCeti.AlgebraicGeometry.affineAtWorstNodalOfRelativeDimensionOne_iff_isoSpec]
    have hstacks : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
        ((π ∣_ U) ∣_ W ≫ W.1.toScheme.isoSpec.hom) := by
      have hsq : IsPullback (𝟙 _) ((π ∣_ U) ∣_ W ≫ W.1.toScheme.isoSpec.hom)
          ((π ∣_ U) ∣_ W) W.1.toScheme.isoSpec.inv :=
        IsPullback.of_horiz_isIso (CommSq.mk (by simp))
      exact Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
        hsq
        (Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
          (isPullback_morphismRestrict (π ∣_ U) W.1).flip hUstacks)
    have htau : AtWorstNodalOfRelativeDimensionOne
        ((π ∣_ U) ∣_ W ≫ W.1.toScheme.isoSpec.hom) :=
      (HodgeAtoms.Stack.atWorstNodal_spec_iff _).mpr hstacks
    exact (TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec
      _ (Iso.refl (Spec (.of Γ(W.1.toScheme, ⊤))))).mp (by simpa using htau)
  constructor
  · rintro ⟨b, hb⟩
    have hcomp : IsPullback (pullback.fst (π ∣_ U) b ≫ (π ⁻¹ᵁ U).ι)
        (pullback.snd (π ∣_ U) b) π (b ≫ U.ι) :=
      (IsPullback.of_hasPullback (π ∣_ U) b).paste_horiz
        (isPullback_morphismRestrict π U).flip
    rw [hb] at hcomp
    have hbase : AtWorstNodalOfRelativeDimensionOne (pullback.snd (π ∣_ U) b) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (π ∣_ U) b) hUtau
    have hcom : hcomp.isoPullback.inv ≫ pullback.snd (π ∣_ U) b =
        pullback.snd π a := by
      calc hcomp.isoPullback.inv ≫ pullback.snd (π ∣_ U) b
          = hcomp.isoPullback.inv ≫
              (hcomp.isoPullback.hom ≫ pullback.snd π a) := by
            rw [hcomp.isoPullback_hom_snd]
        _ = pullback.snd π a := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← hcom]
    exact (MorphismProperty.cancel_left_of_respectsIso _
      hcomp.isoPullback.inv _).mpr hbase
  · intro htauT
    have hrange : Set.range ⇑a ⊆ Set.range ⇑U.ι := by
      rw [Scheme.Opens.range_ι]
      intro t ht
      obtain ⟨t', rfl⟩ := ht
      have hy : (T.fromSpecResidueField t' ≫ a)
          (IsLocalRing.closedPoint (T.residueField t')) = a t' :=
        (Scheme.Hom.comp_apply _ _ _).trans
          (congrArg a (Scheme.fromSpecResidueField_apply t' _))
      have hfibTau : AtWorstNodalOfRelativeDimensionOne
          (pullback.snd (pullback.snd π a) (T.fromSpecResidueField t')) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback _ _) htauT
      have hcomp : IsPullback
          (pullback.fst (pullback.snd π a) (T.fromSpecResidueField t') ≫
            pullback.fst π a)
          (pullback.snd (pullback.snd π a) (T.fromSpecResidueField t')) π
          (T.fromSpecResidueField t' ≫ a) :=
        (IsPullback.of_hasPullback (pullback.snd π a) (T.fromSpecResidueField t')).paste_horiz
          (IsPullback.of_hasPullback π a)
      have hcom : hcomp.isoPullback.inv ≫
            pullback.snd (pullback.snd π a) (T.fromSpecResidueField t') =
          pullback.snd π (T.fromSpecResidueField t' ≫ a) := by
        calc hcomp.isoPullback.inv ≫
              pullback.snd (pullback.snd π a) (T.fromSpecResidueField t')
            = hcomp.isoPullback.inv ≫
                (hcomp.isoPullback.hom ≫
                  pullback.snd π (T.fromSpecResidueField t' ≫ a)) := by
              rw [hcomp.isoPullback_hom_snd]
          _ = pullback.snd π (T.fromSpecResidueField t' ≫ a) := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have htauFib : AtWorstNodalOfRelativeDimensionOne
          (pullback.snd π (T.fromSpecResidueField t' ≫ a)) := by
        rw [← hcom]
        exact (MorphismProperty.cancel_left_of_respectsIso _
          hcomp.isoPullback.inv _).mpr hfibTau
      have hstacksFib : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
          (pullback.snd π (T.fromSpecResidueField t' ≫ a)) :=
        (HodgeAtoms.Stack.atWorstNodal_spec_iff _).mp htauFib
      have hmem := (hUmem (T.residueField t')
        (pullback π (T.fromSpecResidueField t' ≫ a)) (T.fromSpecResidueField t' ≫ a)
        (pullback.fst π (T.fromSpecResidueField t' ≫ a))
        (pullback.snd π (T.fromSpecResidueField t' ≫ a))
        (IsPullback.of_hasPullback π (T.fromSpecResidueField t' ≫ a))).mpr hstacksFib
      rwa [hy] at hmem
    exact ⟨IsOpenImmersion.lift U.ι a hrange, IsOpenImmersion.lift_fac U.ι a hrange⟩

end HodgeAtoms.HilbertGraph
