module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.VectorBundle.Basic

public section

open Bundle

namespace HodgeAtoms

/-- If a vector bundle `L` has charts indexed like those of a vector bundle core `Z`, over the same
open sets and with the same changes of chart, then the bundle of `Z` is isomorphic to `L`, by a
fibrewise linear isomorphism that is continuous on total spaces. -/
@[blueprint "vector_bundle_core.fiber_equiv_of_coord_change"]
theorem exists_fiberEquiv_of_coordChangeL_eq
    {K B F ι : Type*} [NontriviallyNormedField K] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace K F] (Z : VectorBundleCore K B F ι)
    (L : B → Type*) [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module K (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle K F L]
    (e : ι → Trivialization F (π F L)) [∀ i, MemTrivializationAtlas (e i)]
    (hb : ∀ i, (e i).baseSet = Z.baseSet i)
    (hc : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      (e i).coordChangeL K (e j) x v = Z.coordChange i j x v) :
    ∃ φ : ∀ x, Z.Fiber x ≃L[K] L x,
      Continuous fun v : TotalSpace F Z.Fiber => TotalSpace.mk' F v.proj (φ v.proj v.snd) := by
  have hm : ∀ x, x ∈ (e (Z.indexAt x)).baseSet := fun x => by
    rw [hb]; exact Z.mem_baseSet_at x
  let φ : ∀ x, Z.Fiber x ≃L[K] L x := fun x =>
    ((e (Z.indexAt x)).continuousLinearEquivAt K x (hm x)).symm
  have hφ : ∀ x (c : F), ((e (Z.indexAt x)) ⟨x, φ x c⟩).2 = c := fun x c =>
    ((e (Z.indexAt x)).continuousLinearEquivAt K x (hm x)).apply_symm_apply c
  have key : ∀ i, ∀ w : TotalSpace F Z.Fiber, w.proj ∈ Z.baseSet i →
      (e i) ⟨w.proj, φ w.proj w.snd⟩ = (Z.localTriv i) w := by
    intro i w hw
    have hx := Z.mem_baseSet_at w.proj
    refine Prod.ext ((e i).coe_fst' (by rw [hb]; exact hw)) ?_
    have h1 := (e (Z.indexAt w.proj)).coordChangeL_apply (R := K) (e i)
      (b := w.proj) ⟨hm w.proj, by rw [hb]; exact hw⟩ (w.snd : F)
    have h2 : (e (Z.indexAt w.proj)).symm w.proj (w.snd : F) = φ w.proj w.snd := by
      have h3 := (e (Z.indexAt w.proj)).symm_apply_apply_mk (hm w.proj) (φ w.proj w.snd)
      exact (congrArg (fun c => (e (Z.indexAt w.proj)).symm w.proj c)
        (hφ w.proj w.snd)).symm.trans h3
    rw [h2] at h1
    exact h1.symm.trans (hc _ _ _ ⟨hx, hw⟩ w.snd)
  refine ⟨φ, continuous_iff_continuousAt.mpr fun v => ?_⟩
  let i := Z.indexAt v.proj
  have hv : v.proj ∈ Z.baseSet i := Z.mem_baseSet_at v.proj
  have hproj : Continuous fun w : TotalSpace F Z.Fiber => w.proj :=
    FiberBundle.continuous_proj F Z.Fiber
  refine (e i).continuousAt_of_comp_left hproj.continuousAt (by rw [hb]; exact hv) ?_
  have h4 : ContinuousAt (Z.localTriv i) v :=
    (Z.localTriv i).continuousAt ((Z.mem_localTriv_source i v).mpr hv)
  refine h4.congr ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds ((Z.isOpen_baseSet i).mem_nhds hv)] with w hw
  exact (key i w hw).symm

end HodgeAtoms
