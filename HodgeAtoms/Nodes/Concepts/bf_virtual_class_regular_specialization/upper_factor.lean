module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- When chart coordinates kill the ideal of the upper ambient, the
bundle projection on every test scheme lifts to the upper chart. -/
theorem regularSpecialization_upperFactor {U C P Q Y : Scheme.{0}} [IsAffine P] [IsAffine Y]
    {i : U ⟶ P} {i' : C ⟶ Q} {j : Q ⟶ P} {h : C ⟶ U} [AlgebraicGeometry.IsClosedImmersion j]
    (sq : IsPullback i' h j i) (v : Y ⟶ U)
    {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S]
    (k : R →+* Γ(U, ⊤)) (a : Γ(P, ⊤) →+* R) (ha : ∀ x, k (a x) = i.appTop x) :
    letI := (v.appTop.hom.comp k).toAlgebra
    ∀ (g : Γ(Y, ⊤) →ₐ[R] S) (σ : S →+* S')
      (_ : ∀ x ∈ j.ker.ideal ⟨⊤, isAffineOpen_top P⟩, σ (algebraMap R S (a x)) = 0),
      let r := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.isoSpec.inv
      ∀ (Z : Scheme.{0}) (y : Z ⟶ Spec (.of S')),
        ∃ u : Z ⟶ C, u ≫ h = ((y ≫ Spec.map (CommRingCat.ofHom σ)) ≫ r) ≫ v := by
  let := (v.appTop.hom.comp k).toAlgebra
  intro g σ hs r Z y
  let w := ((y ≫ Spec.map (CommRingCat.ofHom σ)) ≫ r) ≫ v
  have hk : j.ker ≤ (w ≫ i).ker := by
    rw [Scheme.ker_of_isAffine j, Scheme.IdealSheafData.ofIdealTop_le_ker_iff,
      j.ker_appTop_eq_ideal_ker]
    intro x hx
    apply RingHom.mem_ker.mpr
    have hi : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
      rw [← cancel_mono Y.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
      change Scheme.Hom.appTop (𝟙 Y) = _ ≫ Y.toSpecΓ.appTop
      rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      rfl
    change (w ≫ i).appTop x = 0
    dsimp only [w, r]
    simp only [Scheme.Hom.comp_appTop, hi]
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc (CommRingCat.ofHom _),
      ← Category.assoc (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality]
    change y.appTop ((Scheme.ΓSpecIso (.of S')).inv (σ (g (v.appTop (i.appTop x))))) = 0
    rw [← ha]
    change y.appTop ((Scheme.ΓSpecIso (.of S')).inv (σ (g (algebraMap R Γ(Y, ⊤) (a x))))) = 0
    rw [g.commutes, hs x hx, map_zero, map_zero]
  exact ⟨sq.lift (AlgebraicGeometry.IsClosedImmersion.lift j (w ≫ i) hk) w
    (AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _), sq.lift_snd _ _ _⟩
end HodgeAtoms.Stack
