module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Dual
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "μ[" A ", " y "]" =>
  ((tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)) ≫ (tildeSelf (R := CommRingCat.of A)).hom :
      𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of A)).Modules)

/-- A map between closed subschemes of an affine scheme gives an inclusion of the ideals. -/
theorem ideal_le_of_spec_hom {A : Type u} [CommRing A] (I₀ I : Ideal A)
    (e : Spec (CommRingCat.of (A ⧸ I₀)) ⟶ Spec (CommRingCat.of (A ⧸ I)))
    (h : e ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀))) : I ≤ I₀ := by
  obtain ⟨e, rfl⟩ := Spec.map_surjective e
  rw [← Spec.map_comp] at h
  have h' := Spec.map_injective h
  intro x hx
  have h2 := congr($(h').hom x)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2.symm

/-- Two quotients of `A` that both cut out the same pullback have the same ideal. -/
theorem ideal_eq_of_isPullback {C P : Scheme.{u}} {i : C ⟶ P} {A : Type u} [CommRing A]
    {a : Spec (CommRingCat.of A) ⟶ P} (I₀ I : Ideal A)
    {k₀ : Spec (CommRingCat.of (A ⧸ I₀)) ⟶ C} {k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C}
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀))) i a) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a) : I₀ = I :=
  le_antisymm (ideal_le_of_spec_hom I I₀ (sq₀.lift k _ sq.w) (sq₀.lift_snd _ _ _))
    (ideal_le_of_spec_hom I₀ I (sq.lift k₀ _ sq₀.w) (sq.lift_snd _ _ _))

/-- For equal ideals the two maps to the closed subscheme agree. -/
theorem pullbackMap_heq {C P : Scheme.{u}} {i : C ⟶ P} [Mono i] {A : Type u} [CommRing A]
    {a : Spec (CommRingCat.of A) ⟶ P} (I₀ I : Ideal A) (h : I₀ = I)
    {k₀ : Spec (CommRingCat.of (A ⧸ I₀)) ⟶ C} {k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C}
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀))) i a) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a) : HEq k₀ k := by
  subst h
  exact heq_of_eq ((cancel_mono i).1 (sq₀.w.trans sq.w.symm))

/-- A frame moves along an equality of the ideals. -/
theorem exists_frame_heq {C : Scheme.{u}} {A : Type u} [CommRing A] (I₀ I : Ideal A) (h : I₀ = I)
    {k₀ : Spec (CommRingCat.of (A ⧸ I₀)) ⟶ C} {k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C} (hk : HEq k₀ k) (N : C.Modules)
    (e₀ : (pullback k₀).obj N ≅ 𝟙_ _) : ∃ e : (pullback k).obj N ≅ 𝟙_ _, HEq e₀ e := by
  subst h
  obtain rfl := eq_of_heq hk
  exact ⟨e₀, HEq.rfl⟩

/-- A sequence in the ideal of another one is given by a square matrix. -/
theorem exists_matrix_of_mem {A : Type u} [CommRing A] {c : ℕ} (r₀ r : Fin c → A)
    (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ≤ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))) :
    ∃ (g : Matrix (Fin c) (Fin c) A) (G : (Fin c → A) →ₗ[A] (Fin c → A)),
      (∀ j, r j = ∑ l, g j l * r₀ l) ∧
      (dotProductEquiv A (Fin c) r₀) ∘ₗ G = dotProductEquiv A (Fin c) r ∧ LinearMap.det G = g.det := by
  have hr : ∀ s : Fin c → A, (Ideal.span (Set.range (dotProductEquiv A (Fin c) s))) = Ideal.span (Set.range s) := fun s => by
    rw [koszulSequenceIdeal_eq_functionalRange]
    exact congrArg Ideal.span (Set.ext fun a => List.mem_ofFn)
  rw [hr, hr] at h
  have h1 : ∀ j, ∃ g : Fin c → A, ∑ l, g l * r₀ l = r j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (h (Ideal.subset_span ⟨j, rfl⟩))
  choose g hg using h1
  refine ⟨Matrix.of g, (Matrix.of g).transpose.mulVecLin, fun j => (hg j).symm, ?_, ?_⟩
  · refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simp only [dotProductEquiv_apply_apply, LinearMap.comp_apply, LinearMap.single_apply]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, dotProduct_single_one, ← hg]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Matrix.det_mulVecLin, Matrix.det_transpose]

/-- Two frames of a module on an affine scheme differ by multiplication by a ring element. -/
theorem exists_scalar_frame {A : Type u} [CommRing A] {N : (Spec (CommRingCat.of A)).Modules}
    (t₀ t : N ≅ tilde (ModuleCat.of A A)) :
    ∃ (y : A) (ψ : ModuleCat.of A A ≅ ModuleCat.of A A), ψ.hom = y • 𝟙 _ ∧ IsUnit y ∧
      t = t₀ ≪≫ (tilde.functor (CommRingCat.of A)).mapIso ψ := by
  have hfull := (tilde.fullyFaithfulFunctor (R := CommRingCat.of A)).full
  have hfaith := (tilde.fullyFaithfulFunctor (R := CommRingCat.of A)).faithful
  let ψ : ModuleCat.of A A ≅ ModuleCat.of A A := (tilde.functor (CommRingCat.of A)).preimageIso (t₀.symm ≪≫ t)
  have hs : ∀ f : ModuleCat.of A A ⟶ ModuleCat.of A A, f = (f.hom (1 : A) : A) • 𝟙 _ := fun f => by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (mul_one (f.hom (1 : A) : A)).symm
  refine ⟨ψ.hom.hom (1 : A), ψ, hs _, ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one (ψ.inv.hom (1 : A)) ?_
    have h1 := congr($(ψ.hom_inv_id).hom (1 : A))
    have h2 := congr($(hs ψ.inv).hom (ψ.hom.hom (1 : A)))
    exact ((mul_comm _ _).trans h2.symm).trans h1
  · have h3 : (tilde.functor (CommRingCat.of A)).mapIso ψ = t₀.symm ≪≫ t :=
      Iso.ext ((tilde.functor (CommRingCat.of A)).map_preimage _)
    rw [h3]
    exact (Iso.self_symm_id_assoc t₀ t).symm

/-- If a conjugate of a map is an isomorphism, so is the map. -/
theorem isIso_of_conj {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {X : 𝒜} {U : ℬ}
    (e : F.obj X ≅ U) (p : X ⟶ X) (h : IsIso (e.inv ≫ F.map p ≫ e.hom)) : IsIso (F.map p) := by
  have h1 : F.map p = e.hom ≫ (e.inv ≫ F.map p ≫ e.hom) ≫ e.inv := by simp
  rw [h1]
  infer_instance

/-- If multiplication by `b` on the structure sheaf is an isomorphism, then `b` is a unit. -/
theorem isUnit_of_isIso_unitScalar (B : Type u) [CommRing B] (b : B) (h : IsIso μ[B, b]) : IsUnit b := by
  have h1 : IsIso ((tilde.functor (CommRingCat.of B)).map (b • 𝟙 (ModuleCat.of B B))) :=
    isIso_of_conj (tilde.functor (CommRingCat.of B)) tildeSelf _ h
  have hfull := (tilde.fullyFaithfulFunctor (R := CommRingCat.of B)).full
  have hfaith := (tilde.fullyFaithfulFunctor (R := CommRingCat.of B)).faithful
  have h2 : IsIso (b • 𝟙 (ModuleCat.of B B)) :=
    isIso_of_reflects_iso _ (tilde.functor (CommRingCat.of B))
  have h3 := congr($(IsIso.inv_hom_id (b • 𝟙 (ModuleCat.of B B))).hom (1 : B))
  exact IsUnit.of_mul_eq_one _ h3

/-- A map that relates two isomorphisms is an isomorphism. -/
theorem isIso_of_eq_comp_iso {𝒞 : Type*} [Category 𝒞] {U V : 𝒞} (e e' : U ≅ V) (d : U ⟶ U)
    (h : e.hom = d ≫ e'.hom) : IsIso d := by
  have h1 : d = e.hom ≫ e'.inv := by rw [h, Category.assoc, e'.hom_inv_id, Category.comp_id]
  rw [h1]
  infer_instance

/-- Multiplication by a unit is an isomorphism. -/
theorem exists_iso_smul {B : Type u} [CommRing B] (N : ModuleCat.{u} B) {b : B} (hb : IsUnit b) :
    ∃ θ : N ≅ N, θ.hom = b • 𝟙 _ := by
  obtain ⟨b, rfl⟩ := hb
  refine ⟨⟨(b : B) • 𝟙 _, ((b⁻¹ : Bˣ) : B) • 𝟙 _, ?_, ?_⟩, rfl⟩ <;>
    rw [Linear.smul_comp, Category.id_comp, smul_smul] <;> simp

end HodgeAtoms
