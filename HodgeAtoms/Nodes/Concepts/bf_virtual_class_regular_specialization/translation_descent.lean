module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_point

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A prescribed correction on the degree-one generators of a quotient
cone is realized if it is realized fppf locally. -/
theorem regularSpecialization_translationDescent
    {P H : Type} [CommRing P] [CommRing H] (I : Ideal P) [Algebra (P ⧸ I) H]
    (r : I.AssociatedGraded →ₐ[P ⧸ I] H) (hr : Function.Surjective r)
    {T : Scheme.{0}} [Algebra (P ⧸ I) Γ(T, ⊤)] (ν : H →ₐ[P ⧸ I] Γ(T, ⊤))
    (d : I.Cotangent →ₗ[P ⧸ I] Γ(T, ⊤))
    (S : Sieve T) (hS : S ∈ Scheme.fppfTopology T)
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ T), S f → IsAffine U →
      ∃ v : H →+* Γ(U, ⊤),
        (∀ a, v (algebraMap (P ⧸ I) H a) = f.appTop (algebraMap (P ⧸ I) Γ(T, ⊤) a)) ∧
        ∀ y, v (r (Ideal.AssociatedGraded.ofCotangent I y)) =
          f.appTop (ν (r (Ideal.AssociatedGraded.ofCotangent I y)) + d y)) :
    ∃ v : H →ₐ[P ⧸ I] Γ(T, ⊤), ∀ y, v (r (Ideal.AssociatedGraded.ofCotangent I y)) =
      ν (r (Ideal.AssociatedGraded.ofCotangent I y)) + d y := by
  let F := r.comp (Ideal.AssociatedGraded.symmetricAlgebraHom I)
  have hF : Function.Surjective F :=
    hr.comp (Ideal.AssociatedGraded.symmetricAlgebraHom_surjective (I := I))
  let m := (ν.comp r).toLinearMap.comp (Ideal.AssociatedGraded.ofCotangent I) + d
  suffices ∃ v : H →ₐ[P ⧸ I] Γ(T, ⊤), v.comp F = SymmetricAlgebra.lift m by
    obtain ⟨v, hv⟩ := this
    refine ⟨v, fun y => ?_⟩
    have hy := DFunLike.congr_fun hv (SymmetricAlgebra.ι _ _ y)
    rw [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply] at hy
    dsimp only [F, AlgHom.comp_apply] at hy
    rw [Ideal.AssociatedGraded.symmetricAlgebraHom_ι] at hy
    exact hy
  refine regularSpecialization_affineFactor F hF _ S hS ?_
  intro U f hf hu
  obtain ⟨v, hv, hval⟩ := h f hf hu
  let := @RingHom.toAlgebra (P ⧸ I) Γ(U, ⊤) _ _
    (f.appTop.hom.comp (algebraMap (P ⧸ I) Γ(T, ⊤)))
  let a : H →ₐ[P ⧸ I] Γ(U, ⊤) := { v with commutes' := hv }
  let b : Γ(T, ⊤) →ₐ[P ⧸ I] Γ(U, ⊤) := { f.appTop.hom with commutes' := fun _ => rfl }
  have e : a.comp F = b.comp (SymmetricAlgebra.lift m) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro y
    change a (r (Ideal.AssociatedGraded.symmetricAlgebraHom I (SymmetricAlgebra.ι _ _ y))) =
      b (SymmetricAlgebra.lift m (SymmetricAlgebra.ι _ _ y))
    rw [Ideal.AssociatedGraded.symmetricAlgebraHom_ι, SymmetricAlgebra.lift_ι_apply]
    exact hval y
  exact ⟨v, DFunLike.congr_fun e⟩

/-- Translate after a smooth affine refinement and restrict the resulting
point along the map of graded rings. -/
theorem regularSpecialization_translationChart
    {A Q B M : Type*} [CommRing A] [CommRing Q] [CommRing B] [CommRing M]
    [Algebra A B] [Algebra A M] [Algebra B M] [IsScalarTower A B M] [Algebra.Smooth A B]
    {J : Ideal Q} {K : Ideal B} (l : Q →+* B) (hl : J ≤ K.comap l)
    (v : K.AssociatedGraded →ₐ[B] M) (D : Derivation A B M) :
    ∃ w : J.AssociatedGraded →+* M,
      (∀ a : Q, w (algebraMap Q J.AssociatedGraded a) = algebraMap B M (l a)) ∧
      ∀ x : ↥(J ^ 1), w (Ideal.AssociatedGraded.mk J 1 x) =
        v (Ideal.AssociatedGraded.map l hl (Ideal.AssociatedGraded.mk J 1 x)) + D (l x.val) := by
  obtain ⟨z, hz, -⟩ := affineNormalConeTangentTranslation K v D
  refine ⟨z.toRingHom.comp (Ideal.AssociatedGraded.map l hl), fun a => ?_, fun x => ?_⟩
  · rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_algebraMap]
    exact z.commutes _
  · rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk]
    exact hz _

/-- A smooth affine refinement above each affine test of a covering
sieve suffices to translate the upper cone in the original coordinates. -/
theorem regularSpecialization_upperTranslation
    {P Q : Type} [CommRing P] [CommRing Q] {I : Ideal P} {J : Ideal Q}
    (k : P →+* Q) (hk : I ≤ J.comap k)
    [Algebra (P ⧸ I) J.AssociatedGraded]
    (r : I.AssociatedGraded →ₐ[P ⧸ I] J.AssociatedGraded)
    (he : r.toRingHom = Ideal.AssociatedGraded.map k hk) (hr : Function.Surjective r)
    {T : Scheme.{0}} [Algebra (P ⧸ I) Γ(T, ⊤)] (ν : J.AssociatedGraded →ₐ[P ⧸ I] Γ(T, ⊤))
    (d : I.Cotangent →ₗ[P ⧸ I] Γ(T, ⊤))
    (S : Sieve T) (hS : S ∈ Scheme.fppfTopology T)
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ T), S f → IsAffine U →
      ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B)
        (_ : Algebra A Γ(U, ⊤)) (_ : Algebra B Γ(U, ⊤))
        (_ : IsScalarTower A B Γ(U, ⊤)) (_ : Algebra.Smooth A B)
        (K : Ideal B) (l : Q →+* B) (hl : J ≤ K.comap l)
        (v : K.AssociatedGraded →ₐ[B] Γ(U, ⊤)) (D : Derivation A B Γ(U, ⊤)),
        (∀ z, v (Ideal.AssociatedGraded.map l hl z) = f.appTop (ν z)) ∧
        ∀ x : I, D (l (k x.val)) = f.appTop (d (I.toCotangent x))) :
    ∃ w : J.AssociatedGraded →ₐ[P ⧸ I] Γ(T, ⊤), ∀ y, w (r (Ideal.AssociatedGraded.ofCotangent I y)) =
      ν (r (Ideal.AssociatedGraded.ofCotangent I y)) + d y := by
  refine regularSpecialization_translationDescent (H := J.AssociatedGraded) I r hr ν d S hS ?_
  intro U f hf hu
  obtain ⟨A, B, ca, cb, ab, au, bu, tower, smooth, K, l, hl, v, D, hv, hd⟩ := h f hf hu
  obtain ⟨w, hw, hx⟩ := regularSpecialization_translationChart l hl v D
  have er (a) : r a = Ideal.AssociatedGraded.map k hk a := DFunLike.congr_fun he _
  refine ⟨w, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← r.commutes, Ideal.AssociatedGraded.algebraMap_quotient_mk, er,
      Ideal.AssociatedGraded.map_algebraMap, hw]
    have h₁ := hv (algebraMap Q J.AssociatedGraded (k x))
    rw [Ideal.AssociatedGraded.map_algebraMap, AlgHom.commutes] at h₁
    refine h₁.trans ?_
    rw [← Ideal.AssociatedGraded.map_algebraMap k hk, ← er,
      ← Ideal.AssociatedGraded.algebraMap_quotient_mk, AlgHom.commutes, AlgHom.commutes]
  · intro y
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective y
    rw [Ideal.AssociatedGraded.ofCotangent_toCotangent, er, Ideal.AssociatedGraded.map_mk,
      hx, hv, map_add, ← hd x]

end HodgeAtoms.Stack
