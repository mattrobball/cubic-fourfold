module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.principal_ideal

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData (ofIdealTop)

namespace HodgeAtoms

universe u

/-- A scheme `P` over `D` is the affine line over `D` with coordinate `t / g` when `t` is a multiple
of the regular function `g` of `D` on `P`, there is a map `k` from the affine line to `P` over `D`
pulling `t` back to `g` times the coordinate, and an endomorphism of `P` over `D` fixing `t` is the
identity. -/
theorem exists_iso_affineLine {D P : Scheme.{u}} (q : P ⟶ D) (g : Γ(D, ⊤)) (t : Γ(P, ⊤))
    (hP : (ofIdealTop (Ideal.span {q.appTop g})).IsInvertible)
    (hA : (ofIdealTop (Ideal.span
      {(AffineSpace PUnit D ↘ D).appTop g})).IsInvertible)
    (ht : ofIdealTop (Ideal.span {t}) ≤ ofIdealTop (Ideal.span {q.appTop g}))
    (k : AffineSpace PUnit D ⟶ P) (hkq : k ≫ q = AffineSpace PUnit D ↘ D)
    (hkt : k.appTop t =
      (AffineSpace PUnit D ↘ D).appTop g * AffineSpace.coord D PUnit.unit)
    (huniq : ∀ h : P ⟶ P, h ≫ q = q → h.appTop t = t → h = 𝟙 P) :
    ∃ e : P ≅ AffineSpace PUnit D,
      e.hom ≫ (AffineSpace PUnit D ↘ D) = q ∧
        t = q.appTop g * e.hom.appTop (AffineSpace.coord D PUnit.unit) := by
  have hc : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (f' : B ⟶ C) (a : Γ(C, ⊤)),
      (f ≫ f').appTop a = f.appTop (f'.appTop a) := fun f f' a => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  obtain ⟨c, hcu⟩ := exists_eq_mul_of_ofIdealTop_le hP ht
  let e : P ⟶ AffineSpace PUnit D := AffineSpace.homOfVector q (fun _ => c)
  have he : e ≫ (AffineSpace PUnit D ↘ D) = q := AffineSpace.homOfVector_over _ _
  have hec : e.appTop (AffineSpace.coord D PUnit.unit) = c :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have h1 : e ≫ k = 𝟙 P := by
    refine huniq _ (by rw [Category.assoc, hkq, he]) ?_
    rw [hc, hkt, map_mul, ← hc, he, hec, ← hcu]
  have h2 : k ≫ e = 𝟙 _ := by
    refine AffineSpace.hom_ext (by rw [Category.assoc, he, hkq, Category.id_comp]) fun i => ?_
    obtain rfl : i = PUnit.unit := rfl
    rw [hc, hec]
    have h3 : (AffineSpace PUnit D ↘ D).appTop g * k.appTop c =
        (AffineSpace PUnit D ↘ D).appTop g * AffineSpace.coord D PUnit.unit := by
      rw [← hkt, hcu, map_mul, ← hc, hkq]
    have hid : ∀ z : Γ(AffineSpace PUnit D, ⊤),
        (AffineSpace PUnit D).presheaf.map (homOfLE le_top).op z = z := fun z => by
      have h4 : (homOfLE (le_top : (⊤ : (AffineSpace PUnit D).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
      rw [h4, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    have h5 : k.appTop c = AffineSpace.coord D PUnit.unit :=
      eq_of_mul_eq_of_isInvertible hA ⊤ (by rw [hid]; exact h3)
    rw [h5, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  exact ⟨⟨e, k, h1, h2⟩, he, by rw [hec]; exact hcu⟩

end HodgeAtoms
