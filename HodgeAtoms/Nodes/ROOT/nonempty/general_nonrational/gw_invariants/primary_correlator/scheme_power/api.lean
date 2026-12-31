module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.SectionTupleScheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/- The over-category presentation of TauCeti's finite-index fibre power, using `Fin n`.
This is only a packaging of the provider's base map, not a second construction. -/


/-- Precomposing the lift of `f` with `h : U ⟶ T` gives the lift of `i ↦ h ≫ f i`,
the family of composites that apply `h` first and then `f i`. -/
theorem schemePowerLift_comp {S : Scheme.{u}} (Y : Over S) :
    ∀ (n : ℕ) {U T : Over S} (h : U ⟶ T) (f : Fin n → (T ⟶ Y)),
      h ≫ schemePowerLift Y n f = schemePowerLift Y n (fun i => h ≫ f i) := by
  intro n U T h f
  apply Over.OverMorphism.ext
  apply WidePullback.hom_ext
  · intro i
    change h.left ≫ WidePullback.lift T.hom (fun j => (f j).left) _ ≫
        WidePullback.π (fun _ : Fin n => Y.hom) i =
      WidePullback.lift U.hom (fun j => (h ≫ f j).left) _ ≫
        WidePullback.π (fun _ : Fin n => Y.hom) i
    rw [WidePullback.lift_π, WidePullback.lift_π]
    rfl
  · change h.left ≫ WidePullback.lift T.hom (fun j => (f j).left) _ ≫
        WidePullback.base (fun _ : Fin n => Y.hom) =
      WidePullback.lift U.hom (fun j => (h ≫ f j).left) _ ≫
        WidePullback.base (fun _ : Fin n => Y.hom)
    rw [WidePullback.lift_base, WidePullback.lift_base]
    exact Over.w h

end HodgeAtoms
