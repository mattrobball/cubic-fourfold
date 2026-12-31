module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For a sheaf of modules on a scheme over an affine base whose direct image is quasi-coherent
and commutes with the base change to `Spec K`, the global sections after base change are
`K ⊗ Γ(M)`, compatibly with pullback of sections. -/
@[blueprint "HodgeAtoms.exists_linearEquiv_sections_baseChange"]
theorem exists_linearEquiv_sections_baseChange {C : Scheme.{u}} {R K : Type u} [CommRing R]
    [CommRing K] [Algebra R K] (π : C ⟶ Spec (.of R)) (M : C.Modules)
    [((Scheme.Modules.pushforward π).obj M).IsQuasicoherent]
    (h : IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk (pullback.condition (f := π)
      (g := Spec.map (CommRingCat.ofHom (algebraMap R K)))))).app M)) :
    letI : Module R Γ(M, ⊤) :=
      Module.compHom _ (((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom)
    letI : Module K Γ((Scheme.Modules.pullback
        (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj M, ⊤) :=
      Module.compHom _ (((Scheme.ΓSpecIso (.of K)).inv ≫
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap R K)))).appTop).hom)
    ∃ e : K ⊗[R] Γ(M, ⊤) ≃ₗ[K] Γ((Scheme.Modules.pullback
        (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj M, ⊤),
      ∀ (a : K) (x : Γ(M, ⊤)), e (a ⊗ₜ x) =
        a • (show Γ((Scheme.Modules.pullback
          (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj M, ⊤) from
          (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K)))).pullbackSections
            M ⊤ x) := by
  set s := Spec.map (CommRingCat.ofHom (algebraMap R K)) with hs
  set N := (Scheme.Modules.pushforward π).obj M with hN
  letI : Module R Γ(M, ⊤) :=
    Module.compHom _ (((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom)
  letI : Module K Γ((Scheme.Modules.pullback (pullback.fst π s)).obj M, ⊤) :=
    Module.compHom _ (((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom)
  letI : (Spec (.of R)).Over (Spec (.of R)) := ⟨𝟙 _⟩
  letI : (Spec (.of K)).Over (Spec (.of K)) := ⟨𝟙 _⟩
  have H : IsPullback s (Spec (.of K) ↘ Spec (.of K)) (Spec (.of R) ↘ Spec (.of R)) s := by
    change IsPullback s (𝟙 _) (𝟙 _) s
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  letI : Algebra R Γ(Spec (.of R), ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  letI : Algebra K Γ(Spec (.of K), s ⁻¹ᵁ ⊤) :=
    (((Spec (.of K)).baseRingToStructurePresheaf K).app (op (s ⁻¹ᵁ ⊤))).hom.toAlgebra
  have hself : ∀ (T : Type u) [CommRing T] [(Spec (.of T)).Over (Spec (.of T))],
      (Spec (.of T) ↘ Spec (.of T)) = 𝟙 _ → ∀ a : T,
      (((Spec (.of T)).baseRingToStructurePresheaf T).app (op ⊤)).hom a
        = (Scheme.ΓSpecIso (.of T)).inv a := by
    intro T _ _ hid a
    have e : ((Spec (.of T)).baseRingToStructurePresheaf T).app (op ⊤)
        = (Scheme.ΓSpecIso (.of T)).inv := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      simp only [hid]
      simp [Scheme.Hom.appLE]
      exact (congrArg _ ((Spec (.of T)).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
    exact ConcreteCategory.congr_hom e a
  have hR : ∀ a : R, algebraMap R Γ(Spec (.of R), ⊤) a = (Scheme.ΓSpecIso (.of R)).inv a :=
    hself R rfl
  have hK : ∀ a : K, algebraMap K Γ(Spec (.of K), s ⁻¹ᵁ ⊤) a
      = (Scheme.ΓSpecIso (.of K)).inv a :=
    hself K rfl
  letI : Module R Γ(N, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv.hom)
  letI : Module K Γ((Scheme.Modules.pullback s).obj N, s ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap K Γ(Spec (.of K), s ⁻¹ᵁ ⊤))
  letI : Module R Γ((Scheme.Modules.pullback s).obj N, s ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap R K)
  haveI : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(N, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      rw [hR]
      rfl
  haveI : IsScalarTower K Γ(Spec (.of K), s ⁻¹ᵁ ⊤)
      Γ((Scheme.Modules.pullback s).obj N, s ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R K Γ((Scheme.Modules.pullback s).obj N, s ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hbc := Scheme.Hom.isBaseChange_pullbackSections (R := R) (S := K) s N ⊤ H
    (isAffineOpen_top _)
  let β := (Scheme.Modules.pushforwardBaseChange (CommSq.mk
    (pullback.condition (f := π) (g := s)))).app M
  let βe := asIso β
  let f : Γ((Scheme.Modules.pullback s).obj N, s ⁻¹ᵁ ⊤) →ₗ[K]
      Γ((Scheme.Modules.pullback (pullback.fst π s)).obj M, ⊤) :=
    { toFun := fun y => β.app (s ⁻¹ᵁ ⊤) y
      map_add' := fun a b => map_add _ a b
      map_smul' := by
        intro a y
        change β.app (s ⁻¹ᵁ ⊤) (algebraMap K Γ(Spec (.of K), s ⁻¹ᵁ ⊤) a • y) = _
        rw [Scheme.Modules.Hom.app_smul, hK]
        with_unfolding_all rfl }
  have hf : Function.Bijective f := by
    have h1 : Function.Bijective (β.app (s ⁻¹ᵁ ⊤)) := by
      have : IsIso (β.app (s ⁻¹ᵁ ⊤)) := by
        haveI : IsIso β := h
        infer_instance
      exact ConcreteCategory.bijective_of_isIso (β.app (s ⁻¹ᵁ ⊤))
    exact h1
  refine ⟨hbc.equiv.trans (LinearEquiv.ofBijective f hf), fun a x => ?_⟩
  change (LinearEquiv.ofBijective f hf) (hbc.equiv (a ⊗ₜ[R] (show Γ(N, ⊤) from x))) = _
  rw [IsBaseChange.equiv_tmul, map_smul]
  congr 1
  have h2 := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections (CommSq.mk
    (pullback.condition (f := π) (g := s))) M ⊤ x
  rw [Scheme.Hom.pullbackSectionsBaseLinear_apply]
  change β.app (s ⁻¹ᵁ ⊤) (s.pullbackSections N ⊤ x) = _
  rw [h2]
  exact ConcreteCategory.congr_hom ((((Scheme.Modules.pullback (pullback.fst π s)).obj M).presheaf.map_id
    (op ⊤))) _

end HodgeAtoms
