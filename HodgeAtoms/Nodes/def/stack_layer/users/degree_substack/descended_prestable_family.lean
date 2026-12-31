module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic

/-! # The descended prestable family -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Package the descended prestable data into a pointed prestable family: given a prestable
morphism `pullback (π₀) (φ₀₁)`, the base-changed sections, pairwise disjointness and the
smooth-locus condition, there is an `n`-pointed prestable family over `T1` whose total space is
isomorphic to `pullback (π₀) (φ₀₁)` compatibly with the structure morphism and the markings. -/
@[blueprint "def.stack_layer.users.degree_substack.descended_prestable_family"]
theorem descended_prestable_family
    (T0 T1 : Scheme.{u}) (C0 : Scheme.{u})
    (π0 : C0 ⟶ T0) (φ01 : T1 ⟶ T0)
    (x1p : Fin n → (T1 ⟶ Limits.pullback π0 φ01))
    (h1snd : ∀ i, x1p i ≫ Limits.pullback.snd π0 φ01 = 𝟙 _)
    (hPrestable : TauCeti.AlgebraicGeometry.PrestableFamily (Limits.pullback.snd π0 φ01))
    (hDisj : Pairwise fun i j ↦ Disjoint (Set.range (x1p i)) (Set.range (x1p j)))
    (hSmooth : ∀ i, Set.range (x1p i) ⊆ (Limits.pullback.snd π0 φ01).smoothLocus) :
    ∃ P : TauCeti.AlgebraicGeometry.PointedPrestableFamily T1 n,
        ∃ i : P.total ≅ Limits.pullback π0 φ01,
          i.hom ≫ Limits.pullback.snd π0 φ01 = P.toBase ∧
          ∀ i', x1p i' ≫ i.inv = P.marking i' := by
  haveI := hPrestable
  let P : TauCeti.AlgebraicGeometry.PointedPrestableFamily T1 n :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.mk (Limits.pullback π0 φ01)
      (Limits.pullback.snd π0 φ01) x1p h1snd hDisj hSmooth
  exact ⟨P, Iso.refl _, rfl, fun _ => rfl⟩

end HodgeAtoms.Stack
