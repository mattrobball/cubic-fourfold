module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The geometric description of an extra-mark contraction, with an additional condition
on the same exceptional component, its inclusion and its attachment set. -/
@[blueprint "extra_mark_geometric_fiber_description"]
structure ExtraMarkGeometricFiberDescription {K : Type u} [Field K] {m n : ℕ}
    (C' : PointedPrestableFamily (Spec (.of K)) m)
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (r : C'.total ⟶ C.total) (δ : Spec (.of K) ⟶ C.total)
    (forgotten : Fin m) (remaining : Fin n → Fin m)
    (extra : Set C'.total → {Z : Scheme.{u}} → (Z ⟶ C'.total) → Set C'.total → Prop) :
    Prop where
  /-- Over a smooth unmarked section point the contraction is an isomorphism. -/
  isIso_of_smooth_unmarked :
    let k := IsLocalRing.closedPoint K
    let p := δ k
    p ∈ C.toBase.smoothLocus ∧ (¬ ∃ i : Fin n, C.marking i k = p) → IsIso r
  /-- At a node or a marking, the inverse image of the section point is the exceptional
  projective line. The attachment set counts the intersections with the other components. -/
  exceptional :
    let k := IsLocalRing.closedPoint K
    let p := δ k
    p ∉ C.toBase.smoothLocus ∨ (∃ i : Fin n, C.marking i k = p) →
      ∃ (E : Set C'.total) (hE : E ∈ irreducibleComponents C'.total)
        (hp : IsClosed ({p} : Set C.total)),
        letI : IsNoetherian C'.total := by
          let : IsLocallyNoetherian (Spec (.of K)) := inferInstance
          let : IsLocallyNoetherian C'.total :=
            LocallyOfFiniteType.isLocallyNoetherian C'.toBase
          let : CompactSpace C'.total :=
            QuasiCompact.compactSpace_of_compactSpace C'.toBase
          exact {}
        let e := C'.total.irreducibleComponentι E hE
        let U : C.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
        let attachments := E ∩ ⋃ Z : {Z : Set C'.total //
          Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1
        (∃ u : C'.total.irreducibleComponent E hE ≅ projectiveLine K,
          u.hom ≫ (projectiveLine K ↘ Spec (.of K)) = e ≫ C'.toBase) ∧
        C'.marking forgotten k ∈ E ∧
        r ⁻¹' ({p} : Set C.total) = E ∧
        IsIso (pullback.snd r U.ι) ∧
        (∀ i : Fin n, C.marking i k = p →
          C'.marking (remaining i) k ∈ E ∧ attachments.ncard = 1) ∧
        (p ∉ C.toBase.smoothLocus → attachments.ncard = 2) ∧
        extra E e attachments

end HodgeAtoms.Stack
