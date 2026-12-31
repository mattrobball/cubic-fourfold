module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Maps of line bundles given by compatible transition functions
-/

public section

open Bundle Set Filter Topology

namespace HodgeAtoms

/-- **A bundle map from compatible frames.** Let `Z` and `Z'` be systems of transition functions of
line bundles over `B` and `B'`, let `g : B → B'` be continuous, and let `φ` send frames of `Z` to
frames of `Z'` so that `g` maps the domain of a frame into the domain of its image and the
transition functions agree. Then `g` is covered by a continuous map of the line bundles which is an
isomorphism on every fibre. -/
theorem exists_fibrewise_equiv_of_frames {B B' ι ι' : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] (Z : VectorBundleCore ℂ B ℂ ι) (Z' : VectorBundleCore ℂ B' ℂ ι')
    (g : C(B, B')) (φ : ι → ι') (hb : ∀ i, ∀ b ∈ Z.baseSet i, g b ∈ Z'.baseSet (φ i))
    (hc : ∀ i j, ∀ b ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v,
      Z'.coordChange (φ i) (φ j) (g b) v = Z.coordChange i j b v) :
    ∃ e : ∀ b, Z.Fiber b ≃L[ℂ] Z'.Fiber (g b),
      Continuous fun v : TotalSpace ℂ Z.Fiber ↦
        (TotalSpace.mk' ℂ (g v.proj) (e v.proj v.snd) : TotalSpace ℂ Z'.Fiber) := by
  have hφ (b : B) : g b ∈ Z'.baseSet (φ (Z.indexAt b)) := hb _ b (Z.mem_baseSet_at b)
  have hcomp (i j k : ι') (x : B') (hi : x ∈ Z'.baseSet i) (hj : x ∈ Z'.baseSet j)
      (hk : x ∈ Z'.baseSet k) (v : ℂ) :
      Z'.coordChange j k x (Z'.coordChange i j x v) = Z'.coordChange i k x v :=
    Z'.coordChange_comp i j k x ⟨⟨hi, hj⟩, hk⟩ v
  let e : ∀ b, Z.Fiber b ≃L[ℂ] Z'.Fiber (g b) := fun b ↦
    ContinuousLinearEquiv.ofContinuousLinearMap
      (Z'.coordChange (φ (Z.indexAt b)) (Z'.indexAt (g b)) (g b))
      (Z'.coordChange (Z'.indexAt (g b)) (φ (Z.indexAt b)) (g b))
      (ContinuousLinearMap.ext fun v ↦
        (hcomp _ _ _ _ (Z'.mem_baseSet_at _) (hφ b) (Z'.mem_baseSet_at _) v).trans
          (Z'.coordChange_self _ _ (Z'.mem_baseSet_at _) v))
      (ContinuousLinearMap.ext fun v ↦
        (hcomp _ _ _ _ (hφ b) (Z'.mem_baseSet_at _) (hφ b) v).trans
          (Z'.coordChange_self _ _ (hφ b) v))
  refine ⟨e, continuous_iff_continuousAt.2 fun p ↦ ?_⟩
  refine (FiberBundle.continuousAt_totalSpace ℂ _).2
    ⟨(g.continuous.comp (FiberBundle.continuous_proj ℂ Z.Fiber)).continuousAt, ?_⟩
  let i := Z.indexAt p.proj
  let j := Z'.indexAt (g p.proj)
  have hp : p ∈ (Z.localTriv i).source :=
    (Z.localTriv i).mem_source.2 (Z.mem_baseSet_at p.proj)
  have hcont : ContinuousAt (fun q : TotalSpace ℂ Z.Fiber ↦
      Z'.coordChange (φ i) j (g q.proj) ((Z.localTriv i) q).2) p := by
    have h1 : ContinuousAt (fun q : TotalSpace ℂ Z.Fiber ↦ Z'.coordChange (φ i) j (g q.proj)) p :=
      ((Z'.continuousOn_coordChange (φ i) j).continuousAt
        (((Z'.isOpen_baseSet _).inter (Z'.isOpen_baseSet _)).mem_nhds
          ⟨hφ p.proj, Z'.mem_baseSet_at _⟩)).comp
        (f := fun q : TotalSpace ℂ Z.Fiber ↦ g q.proj)
        (g.continuous.comp (FiberBundle.continuous_proj ℂ Z.Fiber)).continuousAt
    exact h1.clm_apply (continuous_snd.continuousAt.comp ((Z.localTriv i).continuousOn.continuousAt
      ((Z.localTriv i).open_source.mem_nhds hp)))
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [(Z.localTriv i).open_source.mem_nhds hp,
    (g.continuous.comp (FiberBundle.continuous_proj ℂ Z.Fiber)).continuousAt.preimage_mem_nhds
      ((Z'.isOpen_baseSet j).mem_nhds (Z'.mem_baseSet_at (g p.proj)))] with q hq hq'
  have hqi : q.proj ∈ Z.baseSet i := (Z.localTriv i).mem_source.1 hq
  have h1 := hcomp (φ (Z.indexAt q.proj)) (Z'.indexAt (g q.proj)) j (g q.proj) (hφ _)
    (Z'.mem_baseSet_at _) hq' q.snd
  have h2 := hcomp (φ (Z.indexAt q.proj)) (φ i) j (g q.proj) (hφ _) (hb i _ hqi) hq' q.snd
  have h3 := hc (Z.indexAt q.proj) i q.proj ⟨Z.mem_baseSet_at _, hqi⟩ q.snd
  exact h1.trans (h2.symm.trans (congrArg (Z'.coordChange (φ i) j (g q.proj)) h3))

end HodgeAtoms
