module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Countable
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.UniformSpace.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-!
# The conormal algebra of a regular closed immersion

Mathlib has no symmetric algebra or graded algebra of a sheaf of modules on a scheme and no regular
immersions.  The sheaves `Sym_{𝒪_Z}(C_{Z/X})` and `C_{Z/X,*} = ⊕ₙ Iⁿ/Iⁿ⁺¹` are quasi-coherent, and
over the affine open `Z ∩ U = Spec (A / I)` of `Z`, where `U = Spec A` is an affine open of `X` and
`I = I_Z(U)`, their sections are `Sym_{A/I}(I/I²)` and `⊕ₙ Iⁿ/Iⁿ⁺¹`.  So the sheaf statement is
stated through `A / I`, `I / I² = Ideal.Cotangent I`, `SymmetricAlgebra (A / I)` and the
degree-graded `A/I`-algebra `(A / I) ⊗[A] reesAlgebra I = reesAlgebra I / I • reesAlgebra I`,
whose degree-`n` part is `Iⁿ / Iⁿ⁺¹`.  The canonical graded map is the unique `A/I`-algebra map
sending `x mod I²` to the degree-one class of `x`.
-/

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

universe u

@[expose] public section




/-- Flat base change commutes with the symmetric algebra of the cotangent module and with
the conormal Rees algebra. Both equivalences carry each original degree-one class to its
base-changed degree-one class. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.principal_open_locality.principal_open_cover_locality.flat_base_change_equivalences"]
theorem HodgeAtoms.conormal_flat_base_change_equivalences
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) :
    ∃ σ : SymmetricAlgebra
        (B ⧸ I.map (algebraMap A B))
        (I.map (algebraMap A B)).Cotangent ≃ₐ[
          B ⧸ I.map (algebraMap A B)]
        (B ⧸ I.map (algebraMap A B)) ⊗[A ⧸ I]
          SymmetricAlgebra (A ⧸ I) I.Cotangent,
      (∀ x : I, σ (SymmetricAlgebra.ι
        (B ⧸ I.map (algebraMap A B))
        (I.map (algebraMap A B)).Cotangent
          ((I.map (algebraMap A B)).toCotangent
            ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)) =
        1 ⊗ₜ[A ⧸ I] SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent x)) ∧
      ∃ τ : (B ⧸ I.map (algebraMap A B)) ⊗[A ⧸ I]
          ((A ⧸ I) ⊗[A] reesAlgebra I) ≃ₐ[
            B ⧸ I.map (algebraMap A B)]
          (B ⧸ I.map (algebraMap A B)) ⊗[
            B] reesAlgebra (I.map (algebraMap A B)),
        ∀ x : I, τ (1 ⊗ₜ[A ⧸ I] (1 ⊗ₜ[A]
          (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 ((pow_one I).symm ▸ x.2)⟩ : reesAlgebra I))) =
          1 ⊗ₜ[B]
            (⟨monomial 1 (algebraMap A B x), reesAlgebra.monomial_mem.2
              ((pow_one (I.map (algebraMap A B))).symm ▸
                Ideal.mem_map_of_mem (algebraMap A B) x.2)⟩ :
                reesAlgebra (I.map (algebraMap A B))) := by
  classical
  let J : Ideal B := I.map (algebraMap A B)
  let C := A ⧸ I
  let D := B ⧸ J
  let N := C ⊗[A] reesAlgebra I
  let T := B ⊗[A] A
  let K : Ideal T := I.map (Algebra.TensorProduct.includeRight.toRingHom : A →+* T)
  let q : T ≃ₐ[B] B := Algebra.TensorProduct.rid A B B
  have hKJ : K.map q.toRingHom = J := by
    change (I.map _).map _ = I.map _
    rw [Ideal.map_map]
    congr 1
    ext a
    change a • (1 : B) = algebraMap A B a
    simp [Algebra.smul_def]
  have hJK : J.map q.symm.toRingHom = K := by
    rw [← hKJ, Ideal.map_map]
    have hcomp : q.symm.toRingHom.comp q.toRingHom = RingHom.id T := by
      apply RingHom.ext
      intro t
      exact q.symm_apply_apply t
    rw [hcomp, Ideal.map_id]
  have hα : K ≤ J.comap q.toAlgHom := by
    exact Ideal.map_le_iff_le_comap.mp hKJ.le
  have hβ : J ≤ K.comap q.symm.toAlgHom := by
    exact Ideal.map_le_iff_le_comap.mp hJK.le
  let α : K.Cotangent →ₗ[B] J.Cotangent := Ideal.mapCotangent K J q.toAlgHom hα
  let β : J.Cotangent →ₗ[B] K.Cotangent := Ideal.mapCotangent J K q.symm.toAlgHom hβ
  let η₀ : K.Cotangent ≃ₗ[B] J.Cotangent :=
    { α with
      invFun := β
      left_inv := by
        intro z
        obtain ⟨z, rfl⟩ := K.toCotangent_surjective z
        change K.toCotangent ⟨q.symm (q z), _⟩ = K.toCotangent z
        congr 1
        exact Subtype.ext (q.symm_apply_apply z)
      right_inv := by
        intro z
        obtain ⟨z, rfl⟩ := J.toCotangent_surjective z
        change J.toCotangent ⟨q (q.symm z), _⟩ = J.toCotangent z
        congr 1
        exact Subtype.ext (q.apply_symm_apply z) }
  let η : B ⊗[A] I.Cotangent ≃ₗ[B] J.Cotangent :=
    (I.tensorCotangentEquiv A B).trans η₀
  have hη (b : B) (x : I) :
      η (b ⊗ₜ[A] I.toCotangent x) =
        b • J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    change η₀ (I.tensorCotangentEquiv A B (b ⊗ₜ[A] I.toCotangent x)) = _
    rw [Ideal.tensorCotangentEquiv_tmul, map_smul]
    congr 1
    change J.toCotangent ⟨q (1 ⊗ₜ[A] (x : A)), _⟩ = _
    congr 1
    apply Subtype.ext
    change (x : A) • (1 : B) = algebraMap A B x
    simp [Algebra.smul_def]
  let NC := D ⊗[C] I.Cotangent
  let : Module C J.Cotangent := Module.compHom J.Cotangent (algebraMap C D)
  let : IsScalarTower C D J.Cotangent := IsScalarTower.of_compHom C D J.Cotangent
  let : IsScalarTower A D J.Cotangent :=
    IsScalarTower.of_algebraMap_smul (fun (a : A) (m : J.Cotangent) => by
      rw [IsScalarTower.algebraMap_apply A B D,
        IsScalarTower.algebraMap_smul D (algebraMap A B a) m,
        IsScalarTower.algebraMap_smul B a m])
  let : IsScalarTower A C J.Cotangent :=
    IsScalarTower.of_algebraMap_smul (fun (a : A) (m : J.Cotangent) => by
      change algebraMap C D (algebraMap A C a) • m = a • m
      rw [← IsScalarTower.algebraMap_apply A C D, IsScalarTower.algebraMap_smul D])
  let kA : I.Cotangent →ₗ[A] J.Cotangent :=
    Ideal.mapCotangent I J (Algebra.ofId A B) Ideal.le_comap_map
  let k : I.Cotangent →ₗ[C] J.Cotangent :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective kA
  let u : NC →ₗ[D] J.Cotangent := LinearMap.liftBaseChange D k
  let t₀ : I.Cotangent →ₗ[A] NC :=
    { toFun := fun m => (1 : D) ⊗ₜ[C] m
      map_add' := fun m n => TensorProduct.tmul_add _ _ _
      map_smul' := fun a m => by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul C a m,
          TensorProduct.tmul_smul]
        exact IsScalarTower.algebraMap_smul C a ((1 : D) ⊗ₜ[C] m : NC) }
  let t : B ⊗[A] I.Cotangent →ₗ[B] NC := LinearMap.liftBaseChange B t₀
  let vB : J.Cotangent →ₗ[B] NC := t ∘ₗ η.symm.toLinearMap
  let v : J.Cotangent →ₗ[D] NC :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective vB
  have hu (x : I) : u ((1 : D) ⊗ₜ[C] I.toCotangent x) =
      J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    change (1 : D) • kA (I.toCotangent x) = _
    rw [one_smul]
    rfl
  have hv (x : I) :
      v (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩) =
        (1 : D) ⊗ₜ[C] I.toCotangent x := by
    have hx : η.symm (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩) =
        1 ⊗ₜ[A] I.toCotangent x := by
      apply η.injective
      rw [η.apply_symm_apply, hη, one_smul]
    change t (η.symm (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)) = _
    rw [hx]
    change (1 : B) • ((1 : D) ⊗ₜ[C] I.toCotangent x : NC) = _
    exact one_smul B ((1 : D) ⊗ₜ[C] I.toCotangent x : NC)
  have huv (z : J.Cotangent) : u (v z) = z := by
    obtain ⟨z, rfl⟩ := η.surjective z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul b m =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
      rw [hη, ← IsScalarTower.algebraMap_smul D]
      simp only [map_smul, hv, hu]
  have hvu (z : NC) : v (u z) = z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul d m =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
      have hd : d ⊗ₜ[C] I.toCotangent x =
          d • ((1 : D) ⊗ₜ[C] I.toCotangent x : NC) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hd, map_smul, map_smul, hu, hv]
  let ξ : NC ≃ₗ[D] J.Cotangent :=
    { u with invFun := v, left_inv := hvu, right_inv := huv }
  let P : SymmetricAlgebra D NC →ₐ[D] SymmetricAlgebra D J.Cotangent :=
    SymmetricAlgebra.lift (SymmetricAlgebra.ι D J.Cotangent ∘ₗ ξ.toLinearMap)
  let Q : SymmetricAlgebra D J.Cotangent →ₐ[D] SymmetricAlgebra D NC :=
    SymmetricAlgebra.lift (SymmetricAlgebra.ι D NC ∘ₗ ξ.symm.toLinearMap)
  have hPQ : P.comp Q = AlgHom.id D (SymmetricAlgebra D J.Cotangent) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro z
    change P (Q (SymmetricAlgebra.ι D J.Cotangent z)) = SymmetricAlgebra.ι D J.Cotangent z
    rw [SymmetricAlgebra.lift_ι_apply]
    change P (SymmetricAlgebra.ι D NC (ξ.symm z)) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    change SymmetricAlgebra.ι D J.Cotangent (ξ (ξ.symm z)) = _
    exact congrArg (SymmetricAlgebra.ι D J.Cotangent) (ξ.apply_symm_apply z)
  have hQP : Q.comp P = AlgHom.id D (SymmetricAlgebra D NC) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro z
    change Q (P (SymmetricAlgebra.ι D NC z)) = SymmetricAlgebra.ι D NC z
    rw [SymmetricAlgebra.lift_ι_apply]
    change Q (SymmetricAlgebra.ι D J.Cotangent (ξ z)) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    change SymmetricAlgebra.ι D NC (ξ.symm (ξ z)) = _
    exact congrArg (SymmetricAlgebra.ι D NC) (ξ.symm_apply_apply z)
  let π : SymmetricAlgebra D NC ≃ₐ[D] SymmetricAlgebra D J.Cotangent :=
    AlgEquiv.ofAlgHom P Q hPQ hQP
  let β : D ⊗[C] SymmetricAlgebra C I.Cotangent ≃ₐ[D] SymmetricAlgebra D NC :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := C) (K := D) (M := I.Cotangent)).toAlgEquiv
  let σ : SymmetricAlgebra D J.Cotangent ≃ₐ[D] D ⊗[C] SymmetricAlgebra C I.Cotangent :=
    π.symm.trans β.symm
  have hσ (x : I) : σ (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)) =
        1 ⊗ₜ[C] SymmetricAlgebra.ι C I.Cotangent (I.toCotangent x) := by
    change β.symm (Q (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩))) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    change β.symm (SymmetricAlgebra.ι D NC
      (v (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩))) = _
    rw [hv]
    exact SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul (k := C) (K := D) 1 (I.toCotangent x)
  let ρ : B ⊗[A] reesAlgebra I ≃ₐ[B] reesAlgebra (I.map (algebraMap A B)) :=
    reesAlgebra.baseChangeEquiv I B
  have hρ : ∀ (n : ℕ) (x : A) (hx : x ∈ I ^ n),
      (ρ (1 ⊗ₜ[A] ⟨monomial n x, reesAlgebra.monomial_mem.2 hx⟩) : B[X]) =
        monomial n (algebraMap A B x) := by
    intro n x hx
    simp [ρ]
  let τ : D ⊗[C] N ≃ₐ[D] D ⊗[B] reesAlgebra J :=
    (Algebra.TensorProduct.cancelBaseChange A C D D (reesAlgebra I)).trans
      ((Algebra.TensorProduct.cancelBaseChange A B D D (reesAlgebra I)).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) ρ))
  have hτ (x : I) : τ (1 ⊗ₜ[C] (1 ⊗ₜ[A]
      (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I))) =
      1 ⊗ₜ[B] (⟨monomial 1 (algebraMap A B x), reesAlgebra.monomial_mem.2
        (by simpa using Ideal.mem_map_of_mem (algebraMap A B) x.2)⟩ : reesAlgebra J) := by
    have hr : ρ (1 ⊗ₜ[A]
        (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)) =
        (⟨monomial 1 (algebraMap A B x), reesAlgebra.monomial_mem.2
          (by simpa using Ideal.mem_map_of_mem (algebraMap A B) x.2)⟩ : reesAlgebra J) := by
      apply Subtype.ext
      exact hρ 1 x (by simp)
    change (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) ρ)
      ((Algebra.TensorProduct.cancelBaseChange A B D D (reesAlgebra I)).symm
        ((Algebra.TensorProduct.cancelBaseChange A C D D (reesAlgebra I))
          (1 ⊗ₜ[C] (1 ⊗ₜ[A]
            (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I))))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change 1 ⊗ₜ[B] ρ (1 ⊗ₜ[A]
      (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)) = _
    rw [hr]
  exact ⟨σ, hσ, τ, hτ⟩






