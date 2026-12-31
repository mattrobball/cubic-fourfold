module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The morphism `Y^n → Y^{n+1}` over `B` duplicating the `i`-th coordinate into the new
first coordinate and shifting the remaining coordinates. -/
def schemePowerDup {B : Scheme.{u}} (Y : Over B) (n : ℕ) (i : Fin n) :
    schemePower Y n ⟶ schemePower Y (n + 1) :=
  let proj (j : Fin n) : schemePower Y n ⟶ Y :=
    Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.hom) j)
      (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.hom) j)
  schemePowerLift Y (n + 1) (Fin.cons (proj i) proj)

/-- Composing the duplicating morphism with the zeroth projection gives the `i`-th
projection of `Y^n`. -/
theorem schemePowerDup_proj_zero {B : Scheme.{u}} (Y : Over B) (n : ℕ) (i : Fin n) :
    schemePowerDup Y n i ≫
        Over.homMk (Limits.WidePullback.π (fun _ : Fin (n + 1) => Y.hom) 0)
          (Limits.WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.hom) 0) =
      Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.hom) i)
        (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.hom) i) := by
  apply Over.OverMorphism.ext
  exact Limits.WidePullback.lift_π (fun _ : Fin (n + 1) => Y.hom) _ _ _ 0

/-- Composing the duplicating morphism with a positive projection gives the corresponding
projection of `Y^n`. -/
theorem schemePowerDup_proj_succ {B : Scheme.{u}} (Y : Over B) (n : ℕ) (i j : Fin n) :
    schemePowerDup Y n i ≫
        Over.homMk (Limits.WidePullback.π (fun _ : Fin (n + 1) => Y.hom) j.succ)
          (Limits.WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.hom) j.succ) =
      Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.hom) j)
        (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.hom) j) := by
  apply Over.OverMorphism.ext
  exact Limits.WidePullback.lift_π (fun _ : Fin (n + 1) => Y.hom) _ _ _ j.succ

/-- Precomposing a lift with the duplicating morphism is the lift of the tuple with the
`i`-th entry duplicated at the new first position. -/
theorem schemePowerLift_comp_dup {B : Scheme.{u}} (Y : Over B) (n : ℕ) {T : Over B}
    (i : Fin n) (f : Fin n → (T ⟶ Y)) :
    schemePowerLift Y n f ≫ schemePowerDup Y n i =
      schemePowerLift Y (n + 1) (Fin.cons (f i) f) := by
  rw [schemePowerDup, schemePowerLift_comp]
  congr 1
  funext m
  refine Fin.cases ?_ ?_ m
  · apply Over.OverMorphism.ext
    exact Limits.WidePullback.lift_π (fun _ : Fin n => Y.hom) _ _ _ i
  · intro j
    apply Over.OverMorphism.ext
    exact Limits.WidePullback.lift_π (fun _ : Fin n => Y.hom) _ _ _ j

end HodgeAtoms
