module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Finiteness.Projective

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The identity of an invertible module is a finite sum of maps that factor through the ring. -/
theorem exists_sum_comp_eq_id_of_invertible (B : Type u) [CommRing B] (N : ModuleCat.{u} B)
    (hN : Module.Invertible B N) :
    ∃ (n : ℕ) (a : Fin n → (N ⟶ ModuleCat.of B (ULift.{u} B)))
      (b : Fin n → (ModuleCat.of B (ULift.{u} B) ⟶ N)), ∑ j, a j ≫ b j = 𝟙 N := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B N
  refine ⟨n, fun j => ModuleCat.ofHom ((ULift.moduleEquiv (R := B) (M := B)).symm.toLinearMap ∘ₗ
      LinearMap.proj j ∘ₗ g), fun j => ModuleCat.ofHom (f ∘ₗ LinearMap.single B (fun _ => B) j ∘ₗ
      (ULift.moduleEquiv (R := B) (M := B)).toLinearMap), ?_⟩
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  apply LinearMap.ext
  intro y
  have h1 : f (g y) = y := LinearMap.congr_fun hfg y
  rw [LinearMap.sum_apply]
  change ∑ j, f (Pi.single j (g y j)) = y
  rw [← map_sum, Finset.univ_sum_single, h1]

/-- A decomposition of an identity into maps through a fixed object is carried along an additive
functor and an isomorphism. -/
theorem exists_sum_comp_eq_id_of_iso {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {L N : C} {N' : D} (e : F.obj N ≅ N') {n : ℕ}
    (a : Fin n → (N ⟶ L)) (b : Fin n → (L ⟶ N)) (hab : ∑ j, a j ≫ b j = 𝟙 N) :
    ∑ j, (e.inv ≫ F.map (a j)) ≫ F.map (b j) ≫ e.hom = 𝟙 N' := by
  have h : ∑ j, F.map (a j) ≫ F.map (b j) = 𝟙 (F.obj N) := by
    simp only [← F.map_comp]
    rw [← F.map_sum, hab, F.map_id]
  calc ∑ j, (e.inv ≫ F.map (a j)) ≫ F.map (b j) ≫ e.hom
      = e.inv ≫ (∑ j, F.map (a j) ≫ F.map (b j)) ≫ e.hom := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
    _ = 𝟙 N' := by rw [h, Category.id_comp, Iso.inv_hom_id]

/-- The identity of an invertible sheaf on an affine scheme is a finite sum of maps that factor
through the structure sheaf. -/
theorem exists_sum_comp_eq_id_of_isInvertible (B : CommRingCat.{u}) (N : (Spec B).Modules)
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec B) N) :
    ∃ (n : ℕ) (a : Fin n → (N ⟶ (tilde.functor B).obj (ModuleCat.of B (ULift.{u} B))))
      (b : Fin n → ((tilde.functor B).obj (ModuleCat.of B (ULift.{u} B)) ⟶ N)),
      ∑ j, a j ≫ b j = 𝟙 N := by
  obtain ⟨N', ⟨e⟩⟩ : ∃ N' : ModuleCat.{u} B, Nonempty ((tilde.functor B).obj N' ≅ N) := by
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec B) N := hN
    have hq : N.IsQuasicoherent :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
    have hi : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
    exact ⟨_, ⟨@asIso _ _ _ _ N.fromTildeΓ hi⟩⟩
  have hN' : Module.Invertible B N' :=
    (TauCeti.AlgebraicGeometry.isInvertible_tilde_iff N').mp
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec B)).prop_of_iso e.symm hN)
  obtain ⟨n, a, b, hab⟩ := exists_sum_comp_eq_id_of_invertible B N' hN'
  have : (tilde.functor B).Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  exact ⟨n, _, _, exists_sum_comp_eq_id_of_iso (tilde.functor B) e a b hab⟩

end HodgeAtoms
