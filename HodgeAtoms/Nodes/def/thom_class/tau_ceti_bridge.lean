module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator_map
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator_neg
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator_span

@[expose] public section

noncomputable section

open Bundle CategoryTheory Module TauCeti

namespace HodgeAtoms

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

set_option maxHeartbeats 1000000 in
/-- Bridge to the fiberwise form: a class `u ∈ Hⁿ(E, E ∖ 0; ℤ)` is the oriented Thom class of `o`
(`IsOrientedThomClass`, stated on Tau Ceti's `thomClassOfModel`) exactly when it is a Thom class in
the sense of `TauCeti.IsThomClass` and its restriction to each fiber pair `(E_b, E_b ∖ {0})` is the
positive generator of `Hⁿ(E_b, E_b ∖ {0}; ℤ)` selected by the orientation of `E_b`, read through the
chart `E_b ≃ F ≃ EuclideanSpace ℝ (Fin n)` of the preferred trivialization at `b`. -/
@[blueprint "thom_class_tau_ceti_bridge"]
theorem isOrientedThomClass_iff_fiberwise {n : ℕ}
    (o : OrientedRealVectorBundle B F E (Fin n))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F)) :
    IsOrientedThomClass o u ↔
      IsThomClass (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ) F E u ∧
        ∀ b : B,
          letI : T2Space (E b) := FiberBundle.t2Space F E b
          TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
            orientedLocalGenerator (E b) (finrank ℝ F)
              ((o.toVectorBundleOrientation b).reindex ℝ (E b)
                (finCongr (by
                  rw [← Fintype.card_fin n, ← o.fiberRank b]
                  exact ((trivializationAt F E b).continuousLinearEquivAt ℝ b
                    (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv.finrank_eq)))
              (((trivializationAt F E b).continuousLinearEquivAt ℝ b
                  (FiberBundle.mem_baseSet_trivializationAt' b)).trans
                (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)) := by
  classical
  have hn (b : B) : Fintype.card (Fin n) = finrank ℝ F :=
    (o.fiberRank b).symm.trans ((trivializationAt F E b).linearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).finrank_eq
  have hnF (b : B) : n = finrank ℝ F := by simpa using hn b
  -- The generator of a fiber, read through the preferred trivialization, is the pull-back of the
  -- generator of `F` selected by the orientation the trivialization reads.
  have key (b : B) :
      letI : T2Space (E b) := FiberBundle.t2Space F E b
      orientedLocalGenerator (E b) (finrank ℝ F)
          ((o.toVectorBundleOrientation b).reindex ℝ (E b) (finCongr (hnF b)))
          (((trivializationAt F E b).continuousLinearEquivAt ℝ b
              (FiberBundle.mem_baseSet_trivializationAt' b)).trans
              (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)) =
        TopPair.singularCohomologyMap ((trivializationAt F E b).continuousLinearEquivAt ℝ b
            (FiberBundle.mem_baseSet_trivializationAt' b)).complZeroPairIso.hom _
          (orientedLocalGenerator F (finrank ℝ F)
            (((trivializationAt F E b).mapOrientation (Fin n)
              (FiberBundle.mem_baseSet_trivializationAt' b)
              (o.toVectorBundleOrientation b)).reindex ℝ F (finCongr (hnF b)))
              (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)) := by
    letI : T2Space (E b) := FiberBundle.t2Space F E b
    have hφ : ((trivializationAt F E b).continuousLinearEquivAt ℝ b
        (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv =
        (trivializationAt F E b).linearEquivAt ℝ b
          (FiberBundle.mem_baseSet_trivializationAt' b) :=
      LinearEquiv.ext fun y ↦ by
        simp [Trivialization.linearEquivAt_apply]
    rw [orientedLocalGenerator_map, Orientation.map_reindex, Trivialization.mapOrientation_apply,
      hφ]
  constructor
  · intro h
    have hfib (b : B) :
        letI : T2Space (E b) := FiberBundle.t2Space F E b
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          orientedLocalGenerator (E b) (finrank ℝ F)
            ((o.toVectorBundleOrientation b).reindex ℝ (E b) (finCongr (hnF b)))
            (((trivializationAt F E b).continuousLinearEquivAt ℝ b
                (FiberBundle.mem_baseSet_trivializationAt' b)).trans
              (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)) := by
      letI : T2Space (E b) := FiberBundle.t2Space F E b
      rw [key b, h b ((trivializationAt F E b).mapOrientation (Fin n)
        (FiberBundle.mem_baseSet_trivializationAt' b) (o.toVectorBundleOrientation b))]
      exact o.toVectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        (trivializationAt F E b) (FiberBundle.mem_baseSet_trivializationAt' b) rfl
    refine ⟨isThomClass_iff.2 ⟨inferInstance, fun b ↦ ?_⟩, hfib⟩
    letI : T2Space (E b) := FiberBundle.t2Space F E b
    rw [hfib b]
    exact span_orientedLocalGenerator _ _ _ _
  · rintro ⟨-, h⟩ b₀ ω
    refine o.toVectorBundleOrientation.eq_thomClassOfModel_of_forall_exists _ ω _ fun b ↦ ?_
    refine ⟨trivializationAt F E b, inferInstance, FiberBundle.mem_baseSet_trivializationAt' b, _,
      ?_, (h b).trans (key b)⟩
    rcases Orientation.eq_or_eq_neg ((trivializationAt F E b).mapOrientation (Fin n)
      (FiberBundle.mem_baseSet_trivializationAt' b) (o.toVectorBundleOrientation b)) ω
      (by simpa only [Nat.card_eq_fintype_card] using hn b)
      with hω | hω
    · exact Or.inl ⟨hω, by rw [hω]⟩
    · refine Or.inr ⟨hω, ?_⟩
      rw [hω, Orientation.reindex_neg, orientedLocalGenerator_neg]
      rfl

end HodgeAtoms
