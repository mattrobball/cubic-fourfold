module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.nilpotent_twist
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid
import Mathlib.RingTheory.Nilpotent.Lemmas

public section

open CategoryTheory LaurentPolynomial

namespace HodgeAtoms

/-- Solve for the inverse rescaling parameter without choosing a common
constant value for the unit on distinct orbits. -/
theorem existsUnique_fixedUnit_of_nilpotent_variation {R : Type*} [CommRing R]
    (f : Rˣ → Rˣ)
    (h : ∀ v : Rˣ, ∃ p : LaurentPolynomial R, IsNilpotent p ∧
      ∀ u : Rˣ, (f (u * v) : R) - f v = eval₂ (RingHom.id R) u p) :
    ∃! u : Rˣ, f u = u := by
  let a := f 1
  let g : Rˣ → Rˣ := fun v => f v * a⁻¹
  have hg : ∀ v, ∃ p : LaurentPolynomial R, IsNilpotent p ∧
      ∀ u : Rˣ, (g (u • v) : R) - 1 = eval₂ (RingHom.id R) u p := by
    intro v
    obtain ⟨p, hp, ep⟩ := h v
    obtain ⟨q, hq, eq⟩ := h 1
    have hn : IsNilpotent ((f v : R) - a) := by
      simpa only [← eq v, mul_one, a] using hq.map (eval₂ (RingHom.id R) v)
    refine ⟨(p + C ((f v : R) - a)) * C (↑a⁻¹ : R), ?_, ?_⟩
    · apply (Commute.all _ _).isNilpotent_mul_right
      exact mem_nilradical.mp (Ideal.add_mem _ (mem_nilradical.mpr hp)
        (mem_nilradical.mpr (hn.map C)))
    · intro u
      change (↑(f (u * v) * a⁻¹) : R) - 1 = _
      rw [Units.val_mul, map_mul, map_add, ← ep, eval₂_C, eval₂_C,
        RingHom.id_apply, RingHom.id_apply, sub_add_sub_cancel, sub_mul, Units.mul_inv]
  obtain ⟨hinj, hsurj⟩ := bijective_smul_inv_of_nilpotent_orbit g hg
  have iff_fixed (u : Rˣ) : (g u)⁻¹ • u = a ↔ f u = u := by
    change (f u * a⁻¹)⁻¹ * u = a ↔ _
    rw [inv_mul_eq_iff_eq_mul, inv_mul_cancel_right, eq_comm]
  obtain ⟨u, hu⟩ := hsurj a
  exact ⟨u, (iff_fixed u).mp hu, fun v hv => hinj (((iff_fixed v).mpr hv).trans hu.symm)⟩

/-- Unique solvability of the inverse unit equation on each orbit suffices for
equivalence, even when there is no global Laurent polynomial for the orbit. -/
theorem isEquivalence_of_fixedUnit
    {R : Type*} [CommRing R] {X : Type*} [Groupoid X]
    (A : Rˣ → X ⥤ X)
    (one : ∀ x, Nonempty ((A 1).obj x ≅ x))
    (mul : ∀ u v x, Nonempty ((A u).obj ((A v).obj x) ≅ (A (u * v)).obj x))
    (g : X → Rˣ) (nat : ∀ {x y}, (x ⟶ y) → g x = g y)
    (fixed : ∀ x, ∃! u, g ((A u).obj x) = u)
    (F : X ⥤ X) (e : ∀ x, Nonempty (F.obj x ≅ (A (g x)⁻¹).obj x))
    (ff : ∀ x y, g x = g y → Function.Bijective (F.map (X := x) (Y := y))) :
    F.IsEquivalence := by
  have cancel (x : X) : Nonempty ((A (g x)).obj (F.obj x) ≅ x) := by
    obtain ⟨i⟩ := e x
    obtain ⟨j⟩ := mul (g x) (g x)⁻¹ x
    rw [mul_inv_cancel] at j
    obtain ⟨k⟩ := one x
    exact ⟨(A (g x)).mapIso i ≪≫ j ≪≫ k⟩
  have same {x y} (f : F.obj x ⟶ F.obj y) : g x = g y := by
    obtain ⟨i⟩ := cancel x
    obtain ⟨j⟩ := cancel y
    exact (fixed (F.obj x)).unique (nat i.hom) (nat ((A (g y)).map f ≫ j.hom))
  haveI : F.Full := ⟨fun {x y} f => (ff x y (same f)).2 f⟩
  haveI : F.Faithful := ⟨fun {x y} {f _} eq => (ff x y (nat f)).1 eq⟩
  haveI : F.EssSurj := by
    constructor
    intro x
    obtain ⟨u, hu, -⟩ := fixed x
    obtain ⟨i⟩ := e ((A u).obj x)
    rw [hu] at i
    obtain ⟨j⟩ := mul u⁻¹ u x
    rw [inv_mul_cancel] at j
    obtain ⟨k⟩ := one x
    exact ⟨(A u).obj x, ⟨i ≪≫ j ≪≫ k⟩⟩
  exact {}

/-- A rescaling on a groupoid is an equivalence if the scalar varies by
nilpotent Laurent polynomials along each orbit and, for fixed scalar,
the functor induces bijections on morphisms. -/
theorem isEquivalence_of_nilpotent_orbit
    {R : Type*} [CommRing R] {X : Type*} [Groupoid X]
    (A : Rˣ → X ⥤ X)
    (one : ∀ x, Nonempty ((A 1).obj x ≅ x))
    (mul : ∀ u v x, Nonempty ((A u).obj ((A v).obj x) ≅ (A (u * v)).obj x))
    (g : X → Rˣ) (nat : ∀ {x y}, (x ⟶ y) → g x = g y)
    (h : ∀ x, ∃ p : LaurentPolynomial R, IsNilpotent p ∧
      ∀ u : Rˣ, (g ((A u).obj x) : R) - g x = eval₂ (RingHom.id R) u p)
    (F : X ⥤ X) (e : ∀ x, Nonempty (F.obj x ≅ (A (g x)⁻¹).obj x))
    (ff : ∀ x y, g x = g y → Function.Bijective (F.map (X := x) (Y := y))) :
    F.IsEquivalence := by
  have fixed (x : X) : ∃! u, g ((A u).obj x) = u := by
    apply existsUnique_fixedUnit_of_nilpotent_variation (fun u => g ((A u).obj x))
    intro v
    obtain ⟨p, hp, ep⟩ := h ((A v).obj x)
    refine ⟨p, hp, fun u => ?_⟩
    obtain ⟨i⟩ := mul u v x
    rw [← nat i.hom, ep]
  exact isEquivalence_of_fixedUnit A one mul g nat fixed F e ff

end HodgeAtoms
