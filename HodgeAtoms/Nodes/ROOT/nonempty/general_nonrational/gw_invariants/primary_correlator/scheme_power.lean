module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.SectionTupleScheme

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/- The over-category presentation of TauCeti's finite-index fibre power, using `Fin n`.
This is only a packaging of the provider's base map, not a second construction. -/
def schemePower {S : Scheme.{u}} (Y : Over S) (n : ℕ) : Over S :=
  Over.mk (WidePullback.base (fun _ : Fin n => Y.hom))

/-- Universal lifting into the `n`-fold fiber product `Y^n` over `S`: a family of `n` morphisms
`T ⟶ Y` over `S` induces a morphism `T ⟶ Y^n` over `S` (and for `n = 0`, the structure map of `T`). -/
def schemePowerLift {S : Scheme.{u}} (Y : Over S) :
    ∀ (n : ℕ) {T : Over S}, (Fin n → (T ⟶ Y)) → (T ⟶ schemePower Y n)
  | n, T, f =>
      Over.homMk
        (WidePullback.lift T.hom (fun i => (f i).left) (fun i => Over.w (f i)))
        (by simpa [schemePower] using
          (WidePullback.lift_base (fun _ : Fin n => Y.hom) T.hom
            (fun i => (f i).left) (fun i => Over.w (f i))))


end HodgeAtoms
