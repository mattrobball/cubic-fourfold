module
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Support
public section
open TensorProduct Function
namespace HodgeAtoms

/-- Tensoring the inclusion of a submodule with any module stays injective when the quotient is
flat. -/
theorem lTensor_injective_of_exact_of_flat {A M N P : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P] [Module.Flat A P]
    {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hf : Injective f) (hfg : Exact f g) (hg : Surjective g)
    (K : Type*) [AddCommGroup K] [Module A K] : Injective (f.lTensor K) := by
  let q : (K →₀ A) →ₗ[A] K := Finsupp.linearCombination A id
  have hq : Surjective q := Finsupp.linearCombination_id_surjective A K
  have h1 : Injective ((LinearMap.ker q).subtype.rTensor P) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (LinearMap.ker q).subtype_injective
  have h2 : Injective (f.lTensor (K →₀ A)) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h3 : Exact (LinearMap.ker q).subtype q := LinearMap.exact_subtype_ker_map q
  refine lTensor_injective_of_exact_of_exact_of_rTensor_injective (R := A)
    (M₁ := LinearMap.ker q) (M₂ := K →₀ A) (M₃ := K) h3 hq hfg hg ?_ h2
  exact h1

/-- A module whose base change to the algebraic closure of a residue field vanishes has vanishing
fibre over that residue field. -/
theorem subsingleton_residueField_tensor_of_algebraicClosure {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (p : Ideal A) [p.IsPrime]
    (h : Subsingleton (AlgebraicClosure p.ResidueField ⊗[A] M)) :
    Subsingleton (p.ResidueField ⊗[A] M) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap p.ResidueField (AlgebraicClosure p.ResidueField))
    (LinearMap.ker_eq_bot.2 (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)).injective)
  let i' : p.ResidueField →ₗ[A] AlgebraicClosure p.ResidueField :=
    (Algebra.linearMap p.ResidueField (AlgebraicClosure p.ResidueField)).restrictScalars A
  let r' : AlgebraicClosure p.ResidueField →ₗ[A] p.ResidueField := r.restrictScalars A
  have e : r' ∘ₗ i' = LinearMap.id := by
    ext x
    exact LinearMap.congr_fun hr x
  refine ⟨fun x y => ?_⟩
  have hx (z : p.ResidueField ⊗[A] M) : r'.rTensor M (i'.rTensor M z) = z := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e, LinearMap.rTensor_id,
      LinearMap.id_apply]
  rw [← hx x, ← hx y, Subsingleton.elim (i'.rTensor M x) (i'.rTensor M y)]

/-- A finite module over a `B`-algebra vanishes when its fibres over all primes of the base ring
`A` vanish. -/
theorem subsingleton_of_subsingleton_residueField_tensor {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M]
    (h : ∀ (p : Ideal A) [p.IsPrime], Subsingleton (AlgebraicClosure p.ResidueField ⊗[A] M)) :
    Subsingleton M := by
  rw [← Module.support_eq_empty_iff (R := B), Set.eq_empty_iff_forall_notMem]
  intro q hq
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hq
  refine not_subsingleton_iff_nontrivial.2 hq ?_
  let p : Ideal A := q.asIdeal.comap (algebraMap A B)
  have := subsingleton_residueField_tensor_of_algebraicClosure p (h p)
  let φ : p.ResidueField →+* q.asIdeal.ResidueField :=
    Ideal.ResidueField.map p q.asIdeal (algebraMap A B) rfl
  have hφ : ∀ (a : A) (c : p.ResidueField), φ (a • c) = algebraMap A B a • φ c := by
    intro a c
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    exact Ideal.ResidueField.map_algebraMap p q.asIdeal (algebraMap A B) rfl a
  let F : p.ResidueField ⊗[A] M →+ q.asIdeal.ResidueField ⊗[B] M :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (fun m => φ c ⊗ₜ[B] m)
        (fun m m' => TensorProduct.tmul_add _ _ _))
        (fun c c' => by
          ext m
          exact (congrArg (· ⊗ₜ[B] m) (map_add φ c c')).trans (TensorProduct.add_tmul _ _ _)))
      (fun a c m => by
        change φ (a • c) ⊗ₜ[B] m = φ c ⊗ₜ[B] (a • m)
        rw [hφ, TensorProduct.smul_tmul, algebraMap_smul])
  have h1 : ∀ m : M, (1 : q.asIdeal.ResidueField) ⊗ₜ[B] m = 0 := by
    intro m
    have e : F ((1 : p.ResidueField) ⊗ₜ[A] m) = (1 : q.asIdeal.ResidueField) ⊗ₜ[B] m :=
      congrArg (· ⊗ₜ[B] m) (map_one φ)
    rw [← e, Subsingleton.elim ((1 : p.ResidueField) ⊗ₜ[A] m) 0, map_zero]
  have h0 : ∀ x : q.asIdeal.ResidueField ⊗[B] M, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c m =>
      have : c ⊗ₜ[B] m = c • ((1 : q.asIdeal.ResidueField) ⊗ₜ[B] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, h1, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- A finite ring map between algebras over `A`, with flat finitely presented target, is
bijective when it is bijective on the geometric fibres over all primes
of `A`. -/
theorem bijective_algebraMap_of_bijective_fibres {A B D : Type*} [CommRing A] [CommRing B]
    [CommRing D] [Algebra A B] [Algebra A D] [Algebra B D] [IsScalarTower A B D]
    [Module.Finite B D] [Module.Flat A D] [Algebra.FiniteType A B] [Algebra.FinitePresentation A D]
    (h : ∀ (p : Ideal A) [p.IsPrime], Bijective
      ((IsScalarTower.toAlgHom A B D).toLinearMap.lTensor (AlgebraicClosure p.ResidueField))) :
    Bijective (algebraMap B D) := by
  let f : B →ₗ[A] D := (IsScalarTower.toAlgHom A B D).toLinearMap
  have hsurj : Surjective (algebraMap B D) := by
    let R : Submodule B D := LinearMap.range (Algebra.linearMap B D)
    have hs : Subsingleton (D ⧸ R) := by
      refine subsingleton_of_subsingleton_residueField_tensor (A := A) (B := B) (fun p _ => ?_)
      let m : D →ₗ[A] D ⧸ R := R.mkQ.restrictScalars A
      have hm : Surjective (m.lTensor (AlgebraicClosure p.ResidueField)) :=
        LinearMap.lTensor_surjective _ R.mkQ_surjective
      have hmf : m ∘ₗ f = 0 := by
        ext b
        exact (Submodule.Quotient.mk_eq_zero R).2 ⟨b, rfl⟩
      refine ⟨fun x y => ?_⟩
      have hz : ∀ x : (AlgebraicClosure p.ResidueField) ⊗[A] (D ⧸ R), x = 0 := by
        intro x
        obtain ⟨y, rfl⟩ := hm x
        obtain ⟨z, rfl⟩ := (h p).2 y
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hmf, LinearMap.lTensor_zero,
          LinearMap.zero_apply]
      rw [hz x, hz y]
    intro d
    exact (Submodule.Quotient.mk_eq_zero R).1 (Subsingleton.elim (R.mkQ d) 0)
  refine ⟨?_, hsurj⟩
  have : Algebra.FinitePresentation B D :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A B D
  have hfg : (RingHom.ker (algebraMap B D)).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId B D) hsurj
  let K : Ideal B := RingHom.ker (algebraMap B D)
  have : Module.Finite B K := Module.Finite.iff_fg.2 hfg
  have hK : Subsingleton K := by
    refine subsingleton_of_subsingleton_residueField_tensor (A := A) (B := B) (fun p _ => ?_)
    let i : K →ₗ[A] B := K.subtype.restrictScalars A
    have hex : Exact i f := fun b => ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
    have hinj : Injective (i.lTensor (AlgebraicClosure p.ResidueField)) :=
      lTensor_injective_of_exact_of_flat Subtype.val_injective hex hsurj _
    have hfi : f ∘ₗ i = 0 := by
      ext k
      exact k.2
    refine ⟨fun x y => hinj ((h p).1 ?_)⟩
    change (f.lTensor _) (i.lTensor _ x) = (f.lTensor _) (i.lTensor _ y)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hfi,
      LinearMap.lTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [injective_iff_map_eq_zero]
  intro b hb
  exact congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : K) 0)
end HodgeAtoms
