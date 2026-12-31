module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.Core.ScalarCocycle
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

public section

open Bundle CategoryTheory SymplecticGeometry
open scoped TensorProduct TauCeti.ModuleTopology

namespace HodgeAtoms

/-- If the `m`-th power of the pullback of a line bundle has a nowhere zero section, then `m`
kills the pulled back first Chern class. The section is given by its coordinates `σ i` in the
charts of the line bundle. -/
theorem nsmul_firstChernClass_pullback_eq_zero {B P ι : Type} [TopologicalSpace B]
    [TopologicalSpace P] (W : VectorBundleCore ℂ P ℂ ι) (q : C(B, P)) (m : ℕ)
    (σ : ι → B → ℂ) (hσ : ∀ i, ContinuousOn (σ i) (q ⁻¹' W.baseSet i))
    (h0 : ∀ i b, q b ∈ W.baseSet i → σ i b ≠ 0)
    (htrans : ∀ i j b, q b ∈ W.baseSet i → q b ∈ W.baseSet j →
      σ j b = W.coordChange i j (q b) 1 ^ m * σ i b) :
    m • TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom q) 2
        (TauCeti.firstChernClass ℂ W.Fiber) = 0 := by
  have hlin : ∀ (i j : ι) (p : P) (v : ℂ), W.coordChange i j p v = v * W.coordChange i j p 1 := by
    intro i j p v
    have h := (W.coordChange i j p).map_smul v 1
    simpa only [smul_eq_mul, mul_one] using h
  have hmul : ∀ (i j k : ι) (p : P), p ∈ W.baseSet i → p ∈ W.baseSet j → p ∈ W.baseSet k →
      W.coordChange j i p 1 * W.coordChange k j p 1 = W.coordChange k i p 1 := by
    intro i j k p hi hj hk
    have h := W.coordChange_comp k j i p ⟨⟨hk, hj⟩, hi⟩ 1
    rw [hlin j i] at h
    rw [mul_comm]
    exact h
  let c : ScalarCocycle ℂ B ι :=
    { U := fun i => q ⁻¹' W.baseSet i
      isOpen_U := fun i => (W.isOpen_baseSet i).preimage q.continuous
      indexAt := fun b => W.indexAt (q b)
      mem_U_indexAt := fun b => W.mem_baseSet_at (q b)
      g := fun i j b => W.coordChange j i (q b) 1
      continuousOn_g := fun i j => by
        have hmaps : Set.MapsTo q (q ⁻¹' W.baseSet i ∩ q ⁻¹' W.baseSet j)
            (W.baseSet j ∩ W.baseSet i) := fun _ hb => ⟨hb.2, hb.1⟩
        exact ((W.continuousOn_coordChange j i).comp q.continuous.continuousOn
          hmaps).clm_apply continuousOn_const
      g_ne_zero := fun {i j b} hi hj h => by
        have h1 := hmul i j i (q b) hi hj hi
        rw [h, zero_mul, W.coordChange_self i (q b) hi 1] at h1
        exact zero_ne_one h1
      g_mul_g := fun {i j k b} hi hj hk => hmul i j k (q b) hi hj hk }
  have hadd : ∀ k l : ℤ,
      TauCeti.firstChernClass ℂ (c.lineBundleCore (k + l)).Fiber =
        TauCeti.firstChernClass ℂ (c.lineBundleCore k).Fiber +
          TauCeti.firstChernClass ℂ (c.lineBundleCore l).Fiber := by
    intro k l
    rw [← TauCeti.firstChernClass_tensorProduct_eq_add (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := (c.lineBundleCore k).Fiber) (E₂ := (c.lineBundleCore l).Fiber)
      (Module.finrank_self ℂ) (Module.finrank_self ℂ)]
    exact TauCeti.firstChernClass_eq_of_fiberwise
      (φ := c.lineBundleCoreTensorEquiv k l) (c.continuous_lineBundleCoreTensorEquiv k l)
  have hnat : ∀ n : ℕ, TauCeti.firstChernClass ℂ (c.lineBundleCore (n : ℤ)).Fiber =
      n • TauCeti.firstChernClass ℂ (c.lineBundleCore 1).Fiber := by
    intro n
    induction n with
    | zero =>
      have h := hadd 0 0
      rw [add_zero] at h
      rw [zero_nsmul, Nat.cast_zero]
      exact add_eq_left.mp h.symm
    | succ n ih => rw [Nat.cast_succ, hadd, ih, succ_nsmul]
  have hone : TauCeti.firstChernClass ℂ (c.lineBundleCore 1).Fiber =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom q) 2
        (TauCeti.firstChernClass ℂ W.Fiber) := by
    refine TauCeti.firstChernClass_eq_singularCohomologyMap_of_fiberwise (g := q)
      (φ := fun _ => ContinuousLinearEquiv.refl ℂ ℂ) ?_
    rw [continuous_iff_continuousAt]
    intro v0
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(q.continuous.comp (FiberBundle.continuous_proj ℂ
      (c.lineBundleCore 1).Fiber)).continuousAt, ?_⟩
    have h := ((FiberBundle.continuousAt_totalSpace ℂ
      (id : TotalSpace ℂ (c.lineBundleCore 1).Fiber → _) (x₀ := v0)).mp continuousAt_id).2
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    change (trivializationAt ℂ (c.lineBundleCore 1).Fiber v0.proj v).2 =
      W.coordChange (W.indexAt (q v.proj)) (W.indexAt (q v0.proj)) (q v.proj) (v.snd : ℂ)
    rw [c.lineBundleCore_trivializationAt, VectorBundleCore.localTriv_apply]
    refine (c.lineBundleCore_coordChange_apply 1 _ _ _ _).trans ?_
    rw [zpow_one, c.lineBundleCore_indexAt]
    have key : ∀ w : ℂ,
        W.coordChange (W.indexAt (q v.proj)) (W.indexAt (q v0.proj)) (q v.proj) 1 * w =
          W.coordChange (W.indexAt (q v.proj)) (W.indexAt (q v0.proj)) (q v.proj) w :=
      fun w => by rw [mul_comm]; exact (hlin _ _ _ _).symm
    exact key v.snd
  have hzero : TauCeti.firstChernClass ℂ (c.lineBundleCore (m : ℤ)).Fiber = 0 := by
    let s : ∀ b, (c.lineBundleCore (m : ℤ)).Fiber b := fun b => σ (W.indexAt (q b)) b
    have hs : Continuous fun b => TotalSpace.mk' ℂ (E := (c.lineBundleCore (m : ℤ)).Fiber)
        b (s b) := by
      rw [continuous_iff_continuousAt]
      intro b0
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuousAt_id, ?_⟩
      have hopen : IsOpen (q ⁻¹' W.baseSet (W.indexAt (q b0))) :=
        (W.isOpen_baseSet _).preimage q.continuous
      have hmem : b0 ∈ q ⁻¹' W.baseSet (W.indexAt (q b0)) := W.mem_baseSet_at (q b0)
      refine ((hσ (W.indexAt (q b0))).continuousAt (hopen.mem_nhds hmem)).congr ?_
      filter_upwards [hopen.mem_nhds hmem] with b hb
      change σ (W.indexAt (q b0)) b =
        (trivializationAt ℂ (c.lineBundleCore (m : ℤ)).Fiber b0 ⟨b, s b⟩).2
      rw [c.lineBundleCore_trivializationAt, VectorBundleCore.localTriv_apply]
      refine Eq.trans ?_ (c.lineBundleCore_coordChange_apply (m : ℤ) _ _ _ _).symm
      rw [zpow_natCast, c.lineBundleCore_indexAt]
      exact htrans _ _ b (W.mem_baseSet_at (q b)) hb
    have hfr : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    have : Unique (Fin (Module.finrank ℂ ℂ)) := by
      rw [hfr]
      infer_instance
    refine TauCeti.firstChernClass_eq_zero_of_linearIndependent (s := fun _ => s)
      (fun _ => hs) fun b => ?_
    exact linearIndependent_unique_iff.2 (h0 _ b (W.mem_baseSet_at (q b)))
  rw [← hone, ← hnat]
  exact hzero

end HodgeAtoms
