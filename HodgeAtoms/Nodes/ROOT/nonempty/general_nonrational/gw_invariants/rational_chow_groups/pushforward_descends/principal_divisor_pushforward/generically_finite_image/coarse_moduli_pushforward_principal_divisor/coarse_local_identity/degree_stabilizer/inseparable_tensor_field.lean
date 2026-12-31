module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Lemmas
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `K₁` be a field, `K₂` a finite field extension of `K₁`, and `κ` a field over `K₁`
such that `Spec κ ⟶ Spec K₁` is étale and there is at most one `K₁`-algebra homomorphism
`K₂ →ₐ[K₁] AlgebraicClosure κ`. Then `κ ⊗[K₁] K₂` is a field of dimension `[K₂ : K₁]` over `κ`. -/
@[blueprint "HodgeAtoms.Stack.isField_tensorProduct_of_etale_subsingleton_algHom"]
theorem isField_tensorProduct_of_etale_subsingleton_algHom
    (K₁ K₂ κ : Type u) [Field K₁] [Field K₂] [Field κ]
    [Algebra K₁ K₂] [Module.Finite K₁ K₂] [Algebra K₁ κ]
    (hEt : Etale (Spec.map (CommRingCat.ofHom (algebraMap K₁ κ))))
    (hSub : Subsingleton (K₂ →ₐ[K₁] AlgebraicClosure κ)) :
    IsField (TensorProduct K₁ κ K₂) ∧
      Module.finrank κ (TensorProduct K₁ κ K₂) = Module.finrank K₁ K₂ := by
  classical
  have hfinrank : Module.finrank κ (TensorProduct K₁ κ K₂) = Module.finrank K₁ K₂ := by
    let b := Module.finBasis K₁ K₂
    rw [Module.finrank_eq_card_basis (b.baseChange κ), Fintype.card_fin]
  refine ⟨?_, hfinrank⟩
  have hpos : 0 < Module.finrank κ (TensorProduct K₁ κ K₂) := by
    rw [hfinrank]
    exact Module.finrank_pos
  have : Nontrivial (TensorProduct K₁ κ K₂) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank κ (TensorProduct K₁ κ K₂) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have : Module.Finite κ (TensorProduct K₁ κ K₂) := inferInstance
  have : IsArtinianRing (TensorProduct K₁ κ K₂) :=
    IsArtinianRing.of_finite κ (TensorProduct K₁ κ K₂)
  -- `κ ⊗[K₁] K₂` is reduced because `Spec (κ ⊗[K₁] K₂) ≅ Spec κ ×_{Spec K₁} Spec K₂` is étale over `Spec K₂`.
  have hRed : IsReduced (TensorProduct K₁ κ K₂) := by
    let φ : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of K₁) :=
      Spec.map (CommRingCat.ofHom (algebraMap K₁ κ))
    let ψ : Spec (CommRingCat.of K₂) ⟶ Spec (CommRingCat.of K₁) :=
      Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))
    have : Etale φ := hEt
    have : Etale (Limits.pullback.snd φ ψ) := inferInstance
    have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K₂)) := inferInstance
    have : AlgebraicGeometry.IsReduced (Limits.pullback φ ψ) :=
      Stacks.AlgebraicGeometry.isReduced_of_etale (Limits.pullback.snd φ ψ)
    let ePb : Limits.pullback φ ψ ≅ Spec (CommRingCat.of (TensorProduct K₁ κ K₂)) :=
      pullbackSpecIso K₁ κ K₂
    have : Etale ePb.inv := inferInstance
    have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (TensorProduct K₁ κ K₂))) :=
      Stacks.AlgebraicGeometry.isReduced_of_etale ePb.inv
    have : IsReduced Γ(Spec (CommRingCat.of (TensorProduct K₁ κ K₂)), ⊤) := inferInstance
    let eΓ : TensorProduct K₁ κ K₂ ≃+* Γ(Spec (CommRingCat.of (TensorProduct K₁ κ K₂)), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct K₁ κ K₂))).symm.commRingCatIsoToRingEquiv
    exact ⟨fun x hx => eΓ.injective (by
      rw [map_zero]
      exact IsReduced.eq_zero _ (hx.map eΓ.toRingHom))⟩
  -- `PrimeSpectrum (κ ⊗[K₁] K₂)` is a subsingleton because every quotient by a prime embeds into `AlgebraicClosure κ` uniquely.
  have hPrimeSub : Subsingleton (PrimeSpectrum (TensorProduct K₁ κ K₂)) := by
    refine ⟨fun p₁ p₂ => ?_⟩
    have embOf : ∀ (p : PrimeSpectrum (TensorProduct K₁ κ K₂)),
        ∃ f : TensorProduct K₁ κ K₂ →ₐ[κ] AlgebraicClosure κ,
          RingHom.ker f.toRingHom = p.asIdeal := fun p => by
      have : p.asIdeal.IsPrime := p.isPrime
      have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
      let : Field (TensorProduct K₁ κ K₂ ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      let q : TensorProduct K₁ κ K₂ →ₐ[κ] (TensorProduct K₁ κ K₂ ⧸ p.asIdeal) :=
        Ideal.Quotient.mkₐ κ p.asIdeal
      have : Module.Finite κ (TensorProduct K₁ κ K₂ ⧸ p.asIdeal) :=
        Module.Finite.of_surjective q.toLinearMap Ideal.Quotient.mk_surjective
      have : Algebra.IsAlgebraic κ (TensorProduct K₁ κ K₂ ⧸ p.asIdeal) :=
        Algebra.IsAlgebraic.of_finite κ _
      let σ : (TensorProduct K₁ κ K₂ ⧸ p.asIdeal) →ₐ[κ] AlgebraicClosure κ :=
        IsAlgClosed.lift
      refine ⟨σ.comp q, ?_⟩
      ext x
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
        map_eq_zero_iff σ σ.toRingHom.injective]
      exact Ideal.Quotient.eq_zero_iff_mem (I := p.asIdeal) (a := x)
    obtain ⟨f₁, hf₁⟩ := embOf p₁
    obtain ⟨f₂, hf₂⟩ := embOf p₂
    have hf : f₁ = f₂ := by
      apply Algebra.TensorProduct.ext
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    apply PrimeSpectrum.ext
    rw [← hf₁, ← hf₂, hf]
  -- Unique prime = maximal ideal = nilradical = ⊥, hence a field.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct K₁ κ K₂)
  have hm_eq_bot : m = ⊥ := by
    have hnil : nilradical (TensorProduct K₁ κ K₂) = ⊥ := by
      ext x
      simp [nilradical]
    rw [← hnil, nilradical_eq_sInf]
    apply le_antisymm
    · apply le_sInf
      intro J hJ
      have hEq : (⟨J, hJ⟩ : PrimeSpectrum (TensorProduct K₁ κ K₂)) = ⟨m, hm.isPrime⟩ :=
        Subsingleton.elim _ _
      exact le_of_eq (congrArg PrimeSpectrum.asIdeal hEq).symm
    · exact sInf_le hm.isPrime
  have hbotMax : (⊥ : Ideal (TensorProduct K₁ κ K₂)).IsMaximal := hm_eq_bot ▸ hm
  let : Field (TensorProduct K₁ κ K₂ ⧸ (⊥ : Ideal (TensorProduct K₁ κ K₂))) :=
    Ideal.Quotient.field ⊥
  let eBot := RingEquiv.quotientBot (TensorProduct K₁ κ K₂)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, hb⟩ := (Field.toIsField _).mul_inv_cancel
    (fun h => ha (eBot.symm.injective (h.trans (map_zero eBot.symm).symm)))
  exact ⟨eBot b, eBot.symm.injective
    (by rw [map_mul, eBot.symm_apply_apply, hb, map_one])⟩

end HodgeAtoms.Stack
