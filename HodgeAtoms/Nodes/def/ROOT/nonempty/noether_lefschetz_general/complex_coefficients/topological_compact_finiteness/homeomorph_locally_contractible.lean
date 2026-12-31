module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homotopy.LocallyContractible

public section

/-- Local contractibility is preserved by homeomorphism. -/
@[blueprint "homeomorph_locally_contractible"]
theorem HodgeAtoms.Homeomorph.locallyContractibleSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : LocallyContractibleSpace X) : LocallyContractibleSpace Y := by
  intro y U hU
  let x : X := e.symm y
  let U' : Set X := e ⁻¹' U
  have hU' : U' ∈ nhds x := by
    have hUy : U ∈ nhds (e x) := by simpa [x] using hU
    simpa [U'] using (e.continuous.continuousAt).preimage_mem_nhds hUy
  obtain ⟨V', hV'U', hV', hnull⟩ := hX x U' hU'
  let V : Set Y := e.symm ⁻¹' V'
  have hV : V ∈ nhds y := by
    have hVx : V' ∈ nhds (e.symm y) := by simpa [x] using hV'
    simpa [V] using (e.symm.continuous.continuousAt).preimage_mem_nhds hVx
  have hVU : V ⊆ U := by
    intro z hz
    have hz' : e.symm z ∈ e ⁻¹' U := hV'U' hz
    simpa using hz'
  have hnullY : (ContinuousMap.inclusion hVU).Nullhomotopic := by
    let hUhomeo : U' ≃ₜ U := e.sets rfl
    let hVhomeo : V' ≃ₜ V := (e.symm.sets rfl).symm
    let hUmap : ContinuousMap U' U := ⟨hUhomeo, hUhomeo.continuous⟩
    let hVmap : ContinuousMap V V' := ⟨hVhomeo.symm, hVhomeo.symm.continuous⟩
    have hcomp : (hUmap.comp
        ((ContinuousMap.inclusion hV'U').comp hVmap)).Nullhomotopic :=
      (hnull.comp_left hVmap).comp_right hUmap
    have hmaps : hUmap.comp
        ((ContinuousMap.inclusion hV'U').comp hVmap) = ContinuousMap.inclusion hVU := by
      ext z
      change e (e.symm z) = z
      exact e.apply_symm_apply z
    rw [← hmaps]
    exact hcomp
  exact ⟨V, hVU, hV, hnullY⟩
