module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

public section

open Polynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- The polynomial ring in one variable over `L` is `L` tensor the polynomial ring over `ℂ`. -/
noncomputable def tensorPolynomialEquiv (L : Type*) [CommRing L] [Algebra ℂ L] :
    L ⊗[ℂ] Polynomial ℂ ≃+* Polynomial L := by
  let fL : L →ₐ[ℂ] Polynomial L :=
    AlgHom.mk' (Polynomial.C : L →+* Polynomial L) (fun c x => by
      simp [Algebra.smul_def, map_mul])
  let fP : Polynomial ℂ →ₐ[ℂ] Polynomial L := Polynomial.mapAlg ℂ L
  let F : L ⊗[ℂ] Polynomial ℂ →ₐ[ℂ] Polynomial L :=
    Algebra.TensorProduct.lift fL fP (fun x y => Commute.all (fL x) (fP y))
  let f : L ⊗[ℂ] Polynomial ℂ →+* Polynomial L := F.toRingHom
  let x : L ⊗[ℂ] Polynomial ℂ := (1 : L) ⊗ₜ[ℂ] Polynomial.X
  let g : Polynomial L →+* L ⊗[ℂ] Polynomial ℂ :=
    Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L) (B := Polynomial ℂ)) x
  have hf_tmul : ∀ (a : L) (p : Polynomial ℂ), f (a ⊗ₜ[ℂ] p) = fL a * fP p := by
    intro a p
    change F (a ⊗ₜ[ℂ] p) = _
    rw [Algebra.TensorProduct.lift_tmul]
  have hgC : ∀ a : L, g (Polynomial.C a) =
      Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
        (B := Polynomial ℂ) a := by
    intro a
    change ((Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
        (B := Polynomial ℂ)) x).comp Polynomial.C) a = _
    rw [Polynomial.eval₂RingHom_comp_C]
  have hgX : g (Polynomial.X : Polynomial L) = (1 : L) ⊗ₜ[ℂ] Polynomial.X := by
    change ((Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
        (B := Polynomial ℂ)) x)) Polynomial.X = _
    simp [Polynomial.eval₂_X, x]
  have hfg : f.comp g = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      show f (g (Polynomial.C a)) = Polynomial.C a
      rw [hgC a]
      change f (a ⊗ₜ[ℂ] (1 : Polynomial ℂ)) = Polynomial.C a
      rw [hf_tmul]
      simp [fL, fP]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      show f (g Polynomial.X) = Polynomial.X
      rw [hgX]
      change f ((1 : L) ⊗ₜ[ℂ] Polynomial.X) = Polynomial.X
      rw [hf_tmul]
      simp [fL, fP, Polynomial.mapAlg_eq_map, Polynomial.map_X, Polynomial.map_one]
  have hgf : g.comp f = RingHom.id (L ⊗[ℂ] Polynomial ℂ) := by
    refine Algebra.TensorProduct.ringHom_ext ?_ ?_
    · ext a
      have hval : f (a ⊗ₜ[ℂ] (1 : Polynomial ℂ)) = Polynomial.C a := by
        rw [hf_tmul]
        simp [fL, fP]
      change g (f (a ⊗ₜ[ℂ] (1 : Polynomial ℂ))) =
        Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
          (B := Polynomial ℂ) a
      rw [hval, hgC]
    · apply Polynomial.ringHom_ext
      · intro c
        have hval : f ((1 : L) ⊗ₜ[ℂ] Polynomial.C c) =
            Polynomial.C (algebraMap ℂ L c) := by
          rw [hf_tmul]
          simp [fL, fP, Polynomial.mapAlg_eq_map, Polynomial.map_C]
        change g (f ((1 : L) ⊗ₜ[ℂ] Polynomial.C c)) =
          Algebra.TensorProduct.includeRight (R := ℂ) (A := L)
            (B := Polynomial ℂ) (Polynomial.C c)
        rw [hval, hgC]
        change Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
            (B := Polynomial ℂ) (Algebra.algebraMap ℂ L c) =
          Algebra.TensorProduct.includeRight (R := ℂ) (A := L)
            (B := Polynomial ℂ) (Polynomial.C c)
        rw [show Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := L)
              (B := Polynomial ℂ) (algebraMap ℂ L c) =
              (algebraMap ℂ L c) ⊗ₜ[ℂ] (1 : Polynomial ℂ) from rfl]
        rw [← Algebra.TensorProduct.algebraMap_apply (R := ℂ) (S := ℂ) (A := L)
          (B := Polynomial ℂ) c]
        rw [Algebra.TensorProduct.algebraMap_apply' (R := ℂ) (A := L)
          (B := Polynomial ℂ) c]
        simp
      · have hval : f ((1 : L) ⊗ₜ[ℂ] Polynomial.X) = Polynomial.X := by
          rw [hf_tmul]
          simp [fL, fP, Polynomial.mapAlg_eq_map, Polynomial.map_X]
        change g (f ((1 : L) ⊗ₜ[ℂ] Polynomial.X)) =
          Algebra.TensorProduct.includeRight (R := ℂ) (A := L)
            (B := Polynomial ℂ) Polynomial.X
        rw [hval, hgX]
        change (1 : L) ⊗ₜ[ℂ] Polynomial.X =
          Algebra.TensorProduct.includeRight (R := ℂ) (A := L)
            (B := Polynomial ℂ) Polynomial.X
        rfl
  refine
    { toFun := f
      invFun := g
      left_inv := fun z => RingHom.congr_fun hgf z
      right_inv := fun z => RingHom.congr_fun hfg z
      map_mul' := f.map_mul
      map_add' := f.map_add }

end HodgeAtoms
