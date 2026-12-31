module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.Concepts.localized_equivariant_chow_isogeny_restriction.coefficient_ring

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti

namespace HodgeAtoms

variable {K : Type} [Field K]

local notation "T" => SplitTorus.groupScheme K (ULift (Fin 1))
local notation "Lat" => ULift (Fin 1) →₀ ℤ
local notation "Λ" => SplitTorus.characterGroup (ULift (Fin 1))

/-- Endomorphisms of the rank-one torus commute, so a change of sign in a
power map may be moved from its target to its source. -/
theorem bigJFixed_isogeny_comm (a b : T ⟶ T) : a ≫ b = b ≫ a := by
  have lift (u : T ⟶ T) : ∃ f : Λ ⟶ Λ, DiagonalizableGroup.groupSchemeMap K f = u := by
    let h₁ := DiagonalizableGroup.schemeFunctor_obj K (op (Λ))
    let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor K
    let arrow := eqToHom h₁ ≫ u ≫ eqToHom h₁.symm
    let f : Λ ⟶ Λ := (full.preimage arrow).unop
    refine ⟨f, ?_⟩
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom h₁)).mp
      ((cancel_mono (eqToHom h₁.symm)).mp (by simpa only [Category.assoc, arrow, f] using h))
  obtain ⟨f, rfl⟩ := lift a
  obtain ⟨g, rfl⟩ := lift b
  rw [← DiagonalizableGroup.groupSchemeMap_comp, ← DiagonalizableGroup.groupSchemeMap_comp]
  apply congrArg (DiagonalizableGroup.groupSchemeMap K)
  apply FGCommGrpCat.hom_ext
  apply MonoidHom.ext
  intro x
  let e : Multiplicative (Lat) := Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)
  have gen (y : Multiplicative (Lat)) : ∃ m : ℤ, y = e ^ m := by
    refine ⟨y.toAdd ⟨0⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow]
    apply Finsupp.ext
    rintro ⟨i⟩
    obtain rfl := Fin.eq_zero i
    simp [e]
  let f' : Multiplicative (Lat) →* Multiplicative (Lat) := f.hom.hom
  let g' : Multiplicative (Lat) →* Multiplicative (Lat) := g.hom.hom
  change f' (g' x) = g' (f' x)
  obtain ⟨m, hm⟩ := gen (f' e)
  obtain ⟨n, hn⟩ := gen (g' e)
  obtain ⟨k, hk⟩ := gen x
  rw [hk, map_zpow, map_zpow, map_zpow, map_zpow]
  apply congrArg (· ^ k)
  rw [hn, hm, map_zpow, map_zpow, hn, hm, ← zpow_mul, ← zpow_mul, mul_comm m n]

end HodgeAtoms
