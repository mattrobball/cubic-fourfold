module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
namespace HodgeAtoms.Stack
universe u
/-- A flat inverse-image basis cycle of positive relative dimension has zero proper pushforward. -/
@[blueprint "flat_positive_basis_push_zero"]
theorem flatPositiveBasisPushZero {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY f)
    (hf : IsFlatMorphismDMStacks f.left) (r : ℕ) (hr : 0 < r)
    (pure : IsPureRelativeDimensionDMStacks f.left r) (k : ℤ)
    (V : IntegralClosedSubstack Y) (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hk : 0 ≤ k) :
    cyclePushforward hX hY f hp (k + (r : ℤ))
      (flatPullbackCycleMap hX hY f hf r pure
        (flat_pullback_dimension_over_field K hX hY f hf r pure) k
        (Finsupp.single ⟨V, hV, hk⟩ 1)) = 0 := by
  classical
  have hpull :
      flatPullbackCycleMap hX hY f hf r pure
          (flat_pullback_dimension_over_field K hX hY f hf r pure) k
          (Finsupp.single ⟨V, hV, hk⟩ 1) =
        flatPullbackBasisCycle hX hY f hf r pure k V hV hk
          (flat_pullback_dimension_over_field K hX hY f hf r pure k V hV hk) := by
    simp [flatPullbackCycleMap]
  rw [hpull]
  unfold flatPullbackBasisCycle
  simp only [map_sum]
  refine Finset.sum_eq_zero fun Z _ => ?_
  have hterm :
      cyclePushforward hX hY f hp (k + (r : ℤ))
        (Finsupp.single
          ⟨Z.1, flat_pullback_dimension_over_field K hX hY f hf r pure k V hV hk Z.1 Z.2,
            add_nonneg hk (Int.natCast_nonneg r)⟩
          (Classical.choose (inverse_image_length_exists hX hY f V Z.1 Z.2))) = 0 := by
    rw [cyclePushforward_eq]
    rw [Finsupp.linearCombination_single]
    have hdim_le : (Classical.choose (reducedImageFactorization hX hY f hp Z.1)).dimension ≤ V.dimension := by
      let V' := Classical.choose (reducedImageFactorization hX hY f hp Z.1)
      let : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
      let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
        dmFiniteTypeProperStacks.pointsTopology Y.X
      change V'.dimension ≤ V.dimension
      rw [← integralClosedSubstack_points_dimension Y V',
        ← integralClosedSubstack_points_dimension Y V]
      obtain ⟨ιV', hιV'_emb, hιV'_eq⟩ := V'.W.exists_isClosedEmbedding_points
      obtain ⟨ιV, hιV_emb, hιV_eq⟩ := V.W.exists_isClosedEmbedding_points
      obtain ⟨hZ', hV', factor, _, he, hdense⟩ :=
        Classical.choose_spec (reducedImageFactorization hX hY f hp Z.1)
      have hsub_pre : ∀ y : dmFiniteTypeProperStacks.points V'.W.toStack,
          ιV' y ∈ Set.range ιV := by
        have hclosed_pre : IsClosed (ιV' ⁻¹' Set.range ιV) :=
          hιV_emb.isClosed_range.preimage hιV'_emb.continuous
        have hdense_sub :
            {y : dmFiniteTypeProperStacks.points V'.W.toStack |
              ∃ a : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
                y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                  Quot.mk _ ⟨a.S, a.isSpecOfField,
                    (factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} ⊆
              ιV' ⁻¹' Set.range ιV := by
          rintro y ⟨a, rfl⟩
          rw [Set.mem_preimage, hιV'_eq ⟨a.S, a.isSpecOfField, (factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩]
          have hmem : V.W.objects.prop ⟨Opposite.op a.S⟩ ((f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj) :=
            isContainedInInverseImage_apply Z.2.1 ⟨Opposite.op a.S⟩ a.x.obj a.x.property
          refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨(f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj, hmem⟩⟩, ?_⟩
          rw [hιV_eq ⟨a.S, a.isSpecOfField, ⟨(f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj, hmem⟩⟩]
          obtain ⟨α⟩ := he
          refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨?_⟩⟩
          let YF := Y.X.toSchPseudofunctor
          have hcomp1 : ((YF.map (𝟙 a.S).op.toLoc).toFunctor.obj
              ((f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj)) ≅
              (f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj :=
            (Cat.Hom.toNatIso (YF.mapId ⟨Opposite.op a.S⟩)).app _
          have hcomp2 : ((YF.map (𝟙 a.S).op.toLoc).toFunctor.obj
              (((factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj)) ≅
              ((factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj :=
            (Cat.Hom.toNatIso (YF.mapId ⟨Opposite.op a.S⟩)).app _
          have hα_iso : (((factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x).obj) ≅
              (f.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x.obj := by
            open scoped Bicategory Pseudofunctor.StrongTrans in
            exact
              { hom := (α.hom.as.app ⟨Opposite.op a.S⟩).toNatTrans.app a.x
                inv := (α.inv.as.app ⟨Opposite.op a.S⟩).toNatTrans.app a.x
                hom_inv_id :=
                  congrArg (fun m => (m.as.app ⟨Opposite.op a.S⟩).toNatTrans.app a.x)
                    α.hom_inv_id
                inv_hom_id :=
                  congrArg (fun m => (m.as.app ⟨Opposite.op a.S⟩).toNatTrans.app a.x)
                    α.inv_hom_id }
          exact hcomp1 ≪≫ hα_iso.symm ≪≫ hcomp2.symm
        have huniv : ιV' ⁻¹' Set.range ιV = Set.univ :=
          Set.eq_univ_of_subset (closure_minimal hdense_sub hclosed_pre) hdense.closure_eq
        intro y
        have : y ∈ ιV' ⁻¹' Set.range ιV := by rw [huniv]; trivial
        exact this
      choose g hg using hsub_pre
      have hg_ind : Topology.IsInducing g := by
        have hcomp : ιV ∘ g = ιV' := funext hg
        exact hιV_emb.isEmbedding.isInducing.of_comp_iff.mp (hcomp ▸ hιV'_emb.isEmbedding.isInducing)
      exact hg_ind.topologicalKrullDim_le
    have hnot_eq : ¬ ((Classical.choose (reducedImageFactorization hX hY f hp Z.1)).dimension =
        WithBot.some (Int.toNat (k + (r : ℤ)) : ℕ∞) ∧ 0 ≤ k + (r : ℤ)) := by
      rintro ⟨hdim_eq, -⟩
      rw [hdim_eq, hV] at hdim_le
      have hnat : Int.toNat (k + (r : ℤ)) ≤ Int.toNat k := by
        exact_mod_cast hdim_le
      omega
    refine smul_eq_zero_of_right _ ?_
    exact dite_eq_right fun hd => absurd hd hnot_eq
  exact hterm
end HodgeAtoms.Stack
