module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.TensorProduct.Maps

public section

open LaurentPolynomial Ideal.extendedReesAlgebra
open scoped TensorProduct

namespace HodgeAtoms

/-- The affine comparison in the inverse-exponent convention of TauCeti. -/
@[blueprint "extended_rees_scalar_comparison"]
theorem extendedRees_scalarComparison {R : Type*} [CommRing R] (I : Ideal R)
    (S : Type*) [CommRing S] [Algebra R S] :
    ∃ f : S ⊗[R] I.extendedReesAlgebra →ₐ[S] (I.map (algebraMap R S)).extendedReesAlgebra,
      f (1 ⊗ₜ[R] tInv I) = tInv (I.map (algebraMap R S)) ∧
      Function.Surjective f ∧ (Module.Flat R S → Function.Injective f) := by
  let J := I.map (algebraMap R S)
  let ι := Algebra.TensorProduct.map (AlgHom.id S S) I.extendedReesAlgebra.val
  let e : S ⊗[R] R[T;T⁻¹] ≃ₐ[S] S[T;T⁻¹] := AddMonoidAlgebra.scalarTensorEquiv R S
  let φ : S ⊗[R] I.extendedReesAlgebra →ₐ[S] S[T;T⁻¹] := e.toAlgHom.comp ι
  have ht (s : S) (x : I.extendedReesAlgebra) :
      φ (s ⊗ₜ[R] x) = s • AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) (x : R[T;T⁻¹]) := by
    simp only [φ, e, ι, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
      AddMonoidAlgebra.scalarTensorEquiv_tmul]
  have hmem (x) : φ x ∈ J.extendedReesAlgebra := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul s a =>
      rw [ht, Ideal.mem_extendedReesAlgebra_iff]
      intro n
      rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_mapAlgHom,
        Algebra.ofId_apply, smul_eq_mul, show J = I.map (algebraMap R S) from rfl, ← Ideal.map_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
        (Ideal.mem_extendedReesAlgebra_iff.mp a.property n))
  have hparam : φ (1 ⊗ₜ[R] tInv I) = T (-1) := by
    simp only [ht, one_smul, coe_tInv, LaurentPolynomial.T, AddMonoidAlgebra.mapAlgHom_single,
      map_one]
  refine ⟨φ.codRestrict J.extendedReesAlgebra hmem,
    Subtype.ext (hparam.trans (coe_tInv J).symm), ?_, ?_⟩
  · have hmon (c : S) (hc : c ∈ J) : AddMonoidAlgebra.single (1 : ℤ) c ∈ φ.range := by
      change c ∈ I.map (algebraMap R S) at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨a, ha, rfl⟩ := hc
        have ha' : AddMonoidAlgebra.single (1 : ℤ) a ∈ I.extendedReesAlgebra := by
          rw [single_eq_C_mul_T, Ideal.C_mul_T_mem_extendedReesAlgebra_iff]
          simpa using ha
        refine (AlgHom.mem_range φ).mpr ⟨1 ⊗ₜ[R] (⟨_, ha'⟩ : I.extendedReesAlgebra), ?_⟩
        simp only [ht, one_smul, AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply]
      | zero => simp
      | add a b _ _ ha hb =>
        rw [AddMonoidAlgebra.single_add]
        exact add_mem ha hb
      | smul s a _ ha =>
        rw [← AddMonoidAlgebra.smul_single]
        exact φ.range.smul_mem ha s
    have hle : J.extendedReesAlgebra ≤ φ.range := by
      rw [← Ideal.adjoin_eq_extendedReesAlgebra, Algebra.adjoin_le_iff]
      rintro _ (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨_, hparam⟩
      · change C a * T 1 ∈ φ.range
        rw [← single_eq_C_mul_T]
        exact hmon a ha
    intro y
    obtain ⟨x, hx⟩ := hle y.property
    exact ⟨x, Subtype.ext hx⟩
  · intro hflat x y hxy
    have he : φ x = φ y := congrArg Subtype.val hxy
    have hi : ι x = ι y := e.injective he
    have hι (z) : I.extendedReesAlgebra.val.toLinearMap.lTensor S z = ι z :=
      AlgHom.lTensor_toLinearMap_apply S I.extendedReesAlgebra.val z
    exact Module.Flat.lTensor_preserves_injective_linearMap I.extendedReesAlgebra.val.toLinearMap
      Subtype.val_injective ((hι x).trans (hi.trans (hι y).symm))

end HodgeAtoms
