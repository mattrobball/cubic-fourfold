module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open CategoryTheory TensorProduct

universe u

namespace HodgeAtoms

/-- For a commutative square of rings `K → K' → L'` and `K → L → L'`, the two iterated
base changes `L' ⊗[K'] (K' ⊗[K] M)` and `L' ⊗[L] (L ⊗[K] M)` are isomorphic by an
`L'`-linear isomorphism sending `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
theorem exists_iterated_baseChange_iso {K K' L L' : Type u} [CommRing K] [CommRing K']
    [CommRing L] [CommRing L'] [Algebra K K'] [Algebra K L] [Algebra L L'] [Algebra K' L']
    (hKL : ∀ k : K, algebraMap L L' (algebraMap K L k) = algebraMap K' L' (algebraMap K K' k))
    (M : Type u) [AddCommGroup M] [Module K M] :
    ∃ τ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] M)) ≅ ModuleCat.of L' (L' ⊗[L] (L ⊗[K] M)),
      ∀ m : M, τ.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) = (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m) := by
  let : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq (fun k => hKL k)
  let e₁ := AlgebraTensorModule.cancelBaseChange K K' L' L' M
  let e₂ := AlgebraTensorModule.cancelBaseChange K L L' L' M
  refine ⟨(e₁.trans e₂.symm).toModuleIso, fun m => ?_⟩
  change e₂.symm (e₁ ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m))) = _
  rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    AlgebraTensorModule.cancelBaseChange_symm_tmul]

/-- Cotangent maps of morphisms of extensions commute when the underlying ring maps do.
Let `φ : P → Q`, `φ' : P' → Q'`, `g : P → P'` and `h : Q → Q'` be morphisms of
extensions over a commutative square `K → L → L'`, `K → K' → L'`, with
`h ∘ φ = φ' ∘ g` on the rings of the extensions. Then the cotangent-space maps and the
cotangent maps satisfy `map h ∘ map φ = map φ' ∘ map g`. -/
theorem extension_cotangent_map_comm
    {R R' K K' L L' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [CommRing L] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L'] [IsScalarTower R' K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L'] [Algebra R K'] [Algebra R L']
    [IsScalarTower R R' K'] [IsScalarTower R R' L']
    (P : Algebra.Extension.{u} R K) (P' : Algebra.Extension.{u} R' K')
    (Q : Algebra.Extension.{u} R L) (Q' : Algebra.Extension.{u} R' L')
    (g : P.Hom P') (h : Q.Hom Q') (φ : P.Hom Q) (φ' : P'.Hom Q')
    (hKL : ∀ k : K, algebraMap L L' (algebraMap K L k) = algebraMap K' L' (algebraMap K K' k))
    (hring : ∀ y : P.Ring, h.toRingHom (φ.toRingHom y) = φ'.toRingHom (g.toRingHom y)) :
    (∀ m : P.CotangentSpace, Algebra.Extension.CotangentSpace.map h
        (Algebra.Extension.CotangentSpace.map φ m) =
      Algebra.Extension.CotangentSpace.map φ' (Algebra.Extension.CotangentSpace.map g m)) ∧
    (∀ m : P.Cotangent, Algebra.Extension.Cotangent.map h (Algebra.Extension.Cotangent.map φ m) =
      Algebra.Extension.Cotangent.map φ' (Algebra.Extension.Cotangent.map g m)) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · induction m using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s ω =>
      have key : ∀ ω : Ω[P.Ring⁄R], ∀ s : K,
          Algebra.Extension.CotangentSpace.map h
              (Algebra.Extension.CotangentSpace.map φ (s ⊗ₜ[P.Ring] ω)) =
            Algebra.Extension.CotangentSpace.map φ'
              (Algebra.Extension.CotangentSpace.map g (s ⊗ₜ[P.Ring] ω)) := by
        intro ω
        have hω : ω ∈ Submodule.span P.Ring (Set.range (KaehlerDifferential.D R P.Ring)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hω using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨y, rfl⟩ := hw
          intro s
          simp only [Algebra.Extension.CotangentSpace.map_tmul,
            Algebra.Extension.Hom.toAlgHom_apply, hKL, hring]
        | zero => intro s; simp only [TensorProduct.tmul_zero, map_zero]
        | add x y _ _ hx hy => intro s; simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | smul r x _ hx =>
          intro s
          rw [← TensorProduct.smul_tmul]
          exact hx _
      exact key ω s
  · obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
    simp only [Algebra.Extension.Cotangent.map_mk, Algebra.Extension.Hom.toAlgHom_apply]
    congr 2
    exact hring x.1

end HodgeAtoms
