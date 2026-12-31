module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign

public section

namespace HodgeAtoms

/-- The graded sign endomorphism negates any homogeneous element of degree `w` when the negation
predicate holds at `w`. -/
theorem gradedSign_of_pos {W : Type*} [DecidableEq W] {F : W → Type*}
    {inst : ∀ w, AddCommGroup (F w)}
    (P : W → Prop) [DecidablePred P] {w : W} (hP : P w) (u : F w) :
    @gradedSign W _ F inst P _ (@DirectSum.of W F (fun w => (inst w).toAddCommMonoid) _ w u) =
      -@DirectSum.of W F (fun w => (inst w).toAddCommMonoid) _ w u := by
  let : ∀ w, AddCommGroup (F w) := inst
  unfold gradedSign
  rw [DirectSum.map_of]
  simp [hP]

end HodgeAtoms
