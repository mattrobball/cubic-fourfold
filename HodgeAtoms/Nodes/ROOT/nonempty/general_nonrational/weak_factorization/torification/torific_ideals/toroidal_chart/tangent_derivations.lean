module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.cotangent_localization

/-!
# Coordinate derivations at a point with residue field the ground field

A local algebra which is formally étale over a polynomial algebra has, at its closed point, the
partial derivatives with respect to the coordinates, and they control the action of an automorphism
which scales the coordinates on the cotangent space.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace HodgeAtoms

open IsLocalRing MvPolynomial

variable {K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra K O] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) K) O] [IsScalarTower K (MvPolynomial (Fin n) K) O]
  [Algebra.FormallyEtale (MvPolynomial (Fin n) K) O]

/-- The partial derivative with respect to a formally étale coordinate exists at the closed
point. -/
theorem exists_coordinate_derivation (k : Fin n) :
    ∃ D : Derivation K O (ResidueField O), ∀ l,
      D (algebraMap (MvPolynomial (Fin n) K) O (X l)) = if l = k then 1 else 0 := by
  obtain ⟨e, he⟩ := exists_cotangent_equiv_of_formallyEtale K (MvPolynomial (Fin n) K) O
    (ResidueField O)
  let B := (KaehlerDifferential.mvPolynomialBasis K (Fin n)).baseChange (ResidueField O)
  let f : Ω[O⁄K] →ₗ[O] ResidueField O :=
    ((B.coord k).comp e.toLinearMap).restrictScalars O ∘ₗ
      TensorProduct.mk O (ResidueField O) (Ω[O⁄K]) 1
  refine ⟨f.compDer (KaehlerDifferential.D K O), fun l => ?_⟩
  change B.coord k (e (1 ⊗ₜ KaehlerDifferential.D K O
    (algebraMap (MvPolynomial (Fin n) K) O (X l)))) = _
  have hB : B l = 1 ⊗ₜ KaehlerDifferential.D K (MvPolynomial (Fin n) K) (X l) := by
    rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rw [he, ← hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- A derivation at the closed point is determined by its values on formally étale
coordinates. -/
theorem derivation_ext_of_coordinates (D D' : Derivation K O (ResidueField O))
    (h : ∀ l, D (algebraMap (MvPolynomial (Fin n) K) O (X l)) =
      D' (algebraMap (MvPolynomial (Fin n) K) O (X l))) : D = D' := by
  obtain ⟨e, he⟩ := exists_cotangent_equiv_of_formallyEtale K (MvPolynomial (Fin n) K) O
    (ResidueField O)
  let B := (KaehlerDifferential.mvPolynomialBasis K (Fin n)).baseChange (ResidueField O)
  let g := D.liftKaehlerDifferential.liftBaseChange (ResidueField O)
  let g' := D'.liftKaehlerDifferential.liftBaseChange (ResidueField O)
  have hg : ∀ (E : Derivation K O (ResidueField O)) x,
      E.liftKaehlerDifferential.liftBaseChange (ResidueField O)
        (1 ⊗ₜ KaehlerDifferential.D K O x) = E x := fun E x => by
    rw [LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  have hgg : g ∘ₗ e.symm.toLinearMap = g' ∘ₗ e.symm.toLinearMap := by
    refine B.ext fun l => ?_
    have hB : e.symm (B l) = 1 ⊗ₜ KaehlerDifferential.D K O
        (algebraMap (MvPolynomial (Fin n) K) O (X l)) := by
      rw [LinearEquiv.symm_apply_eq, he, Module.Basis.baseChange_apply,
        KaehlerDifferential.mvPolynomialBasis_apply]
    change g (e.symm (B l)) = g' (e.symm (B l))
    rw [hB, hg, hg, h]
  ext x
  have := LinearMap.congr_fun hgg (e (1 ⊗ₜ KaehlerDifferential.D K O x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, g, g', hg]
    using this

/-- An automorphism which scales formally étale coordinates scales the partial derivatives. -/
theorem derivation_map_of_weights (hres : ∀ x : O, ∃ c : K, x - algebraMap K O c ∈ maximalIdeal O)
    (φ : O →ₐ[K] O) (hφ : ∀ x ∈ maximalIdeal O, φ x ∈ maximalIdeal O) (s : Fin n → K)
    (hs : ∀ l, φ (algebraMap (MvPolynomial (Fin n) K) O (X l)) =
      algebraMap K O (s l) * algebraMap (MvPolynomial (Fin n) K) O (X l))
    (k : Fin n) (D : Derivation K O (ResidueField O))
    (hD : ∀ l, D (algebraMap (MvPolynomial (Fin n) K) O (X l)) = if l = k then 1 else 0)
    (x : O) : D (φ x) = s k • D x := by
  have hr : ∀ a : O, residue O (φ a) = residue O a := fun a => by
    obtain ⟨c, hc⟩ := hres a
    have h1 := (residue_eq_zero_iff _).mpr (hφ _ hc)
    have h2 := (residue_eq_zero_iff _).mpr hc
    rw [map_sub, map_sub, AlgHom.commutes] at h1
    rw [map_sub] at h2
    rw [sub_eq_zero] at h1 h2
    rw [h1, h2]
  have hsm : ∀ (a : O) (m : ResidueField O), φ a • m = a • m := fun a m => by
    rw [Algebra.smul_def, Algebra.smul_def, ResidueField.algebraMap_eq, hr]
  let D' : Derivation K O (ResidueField O) := Derivation.mk' (D.toLinearMap ∘ₗ φ.toLinearMap)
    fun a b => by
      change D (φ (a * b)) = a • D (φ b) + b • D (φ a)
      rw [map_mul, D.leibniz, hsm, hsm]
  have h : D' = s k • D := by
    refine derivation_ext_of_coordinates (n := n) _ _ fun l => ?_
    change D (φ (algebraMap (MvPolynomial (Fin n) K) O (X l))) =
      s k • D (algebraMap (MvPolynomial (Fin n) K) O (X l))
    rw [hs, ← Algebra.smul_def, D.map_smul, hD]
    split_ifs with hl
    · rw [hl]
    · rw [smul_zero, smul_zero]
  exact congrArg (fun E : Derivation K O (ResidueField O) => E x) h

omit [Algebra (MvPolynomial (Fin n) K) O] [IsScalarTower K (MvPolynomial (Fin n) K) O]
  [Algebra.FormallyEtale (MvPolynomial (Fin n) K) O] in
/-- A derivation at the closed point is a functional on the cotangent space. -/
theorem exists_cotangent_functional (D : Derivation K O (ResidueField O)) :
    ∃ v : Module.Dual (ResidueField O) (CotangentSpace O),
      ∀ x : maximalIdeal O, v ((maximalIdeal O).toCotangent x) = D x := by
  have h0 : ∀ (a : O), a ∈ maximalIdeal O → ∀ m : ResidueField O, a • m = 0 := fun a ha m => by
    rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff _).mpr ha, zero_mul]
  let f : maximalIdeal O →ₗ[O] ResidueField O :=
    { toFun := fun x => D x
      map_add' := fun x y => map_add D (x : O) y
      map_smul' := fun r x => by
        change D (r * (x : O)) = r • D x
        rw [D.leibniz, h0 _ x.2, add_zero] }
  have hf : ∀ x y : maximalIdeal O, f (x * y) = 0 := fun x y => by
    change D ((x : O) * (y : O)) = 0
    rw [D.leibniz, h0 _ x.2, h0 _ y.2, add_zero]
  refine ⟨(Ideal.Cotangent.lift f hf).extendScalarsOfSurjective
    (S := ResidueField O) residue_surjective, fun x => ?_⟩
  rfl

end HodgeAtoms
