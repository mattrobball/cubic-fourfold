module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_arm
public section
namespace HodgeAtoms

/-- Ordered products of paired units retain both the forward and inverse pairing. -/
theorem bigJFixed_cap_paired {R ι : Type*} [Ring R] (U : Subring (R × R))
    (f g : ι → R) (L : List ι)
    (h : ∀ i ∈ L, ∃ x y : Rˣ, ↑x = f i ∧ ↑y = g i ∧
      (↑x, ↑y) ∈ U ∧ (↑x⁻¹, ↑y⁻¹) ∈ U) :
    ∃ x y : Rˣ, ↑x = (L.map f).prod ∧ ↑y = (L.map g).prod ∧
      (↑x, ↑y) ∈ U ∧ (↑x⁻¹, ↑y⁻¹) ∈ U := by
  induction L with
  | nil => exact ⟨1,1,rfl,rfl,U.one_mem,U.one_mem⟩
  | cons i l ih =>
    obtain ⟨x,y,hx,hy,hxy,hi⟩ := h i List.mem_cons_self
    obtain ⟨a,b,ha,hb,hab,hj⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact ⟨x*a,y*b,congrArg₂ (· * ·) hx ha,congrArg₂ (· * ·) hy hb,
      U.mul_mem hxy hab,U.mul_mem hj hi⟩

end HodgeAtoms
