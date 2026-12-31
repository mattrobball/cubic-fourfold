module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Stability of the base change along a composite is stability of the iterated base change. -/
theorem isStableMap_pullback_comp_iff {V S T U : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (g : T ⟶ S) (h : U ⟶ T) :
    (F.pullback (h ≫ g)).IsStableMap ↔ ((F.pullback g).pullback h).IsStableMap := by
  rw [← PrestableMap.isStableMap_postcomp_iff ((F.pullback g).pullback h)
    (pullbackLeftPullbackSndIso q g h).hom (pullbackLeftPullbackSndIso_hom_snd q g h)]
  exact (PrestableMap.isStableMap_iff_of_iso (F.pullbackCompIso g h)).symm

/-- A prestable map over an algebraically closed field that is a stable fibre is stable. -/
theorem isStableMap_of_isStableFiber {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {V : Scheme.{u}}
    {q : V ⟶ Spec (.of Ω)} [LocallyOfFiniteType q] {n : ℕ} (F : PrestableMap q n)
    (h : F.IsStableFiber) : F.IsStableMap := by
  rw [PrestableMap.isStableMap_iff]
  intro Ω' _ _ x
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective x
  let : Algebra Ω Ω' := ψ.hom.toAlgebra
  exact (PrestableMap.isStableFiber_pullback_iff Ω' F).2 h

/-- **Stability may be checked point by point.** A prestable map to a target locally of finite
type is stable if every point of the base is in the image of a morphism along which the base
change of the map is stable. -/
theorem isStableMap_of_forall_exists_pullback {V S : Scheme.{u}} {q : V ⟶ S}
    [LocallyOfFiniteType q] {n : ℕ} (F : PrestableMap q n)
    (h : ∀ x : S, ∃ (T : Scheme.{u}) (g : T ⟶ S),
      x ∈ Set.range g ∧ (F.pullback g).IsStableMap) : F.IsStableMap := by
  rw [PrestableMap.isStableMap_iff]
  intro Ω _ _ x
  obtain ⟨T, g, ⟨t, ht⟩, hg⟩ := h (x (IsLocalRing.closedPoint Ω))
  have hsurj : Surjective (pullback.snd g x) := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := x) t
      (IsLocalRing.closedPoint Ω) ht
    exact ⟨fun y => ⟨z, Subsingleton.elim _ _⟩⟩
  have key : ∀ m : pullback g x ⟶ S, m = pullback.fst g x ≫ g → (F.pullback m).IsStableMap := by
    rintro _ rfl
    exact (isStableMap_pullback_comp_iff F g _).2 (hg.pullback _)
  have h1 : (F.pullback x).IsStableMap :=
    PrestableMap.IsStableMap.of_pullback (pullback.snd g x)
      ((isStableMap_pullback_comp_iff F x _).1 (key _ pullback.condition.symm))
  exact (PrestableMap.isStableFiber_pullback_iff Ω (F.pullback x)).1
    ((PrestableMap.isStableMap_iff _).1 h1 Ω _)

end HodgeAtoms.Stack
