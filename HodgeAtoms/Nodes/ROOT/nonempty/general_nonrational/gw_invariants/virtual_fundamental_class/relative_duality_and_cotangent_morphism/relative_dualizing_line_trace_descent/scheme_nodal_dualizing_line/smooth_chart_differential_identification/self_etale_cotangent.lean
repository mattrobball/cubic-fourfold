module
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import TauCeti.RingTheory.Kaehler.Basic
public section
open TensorProduct
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
noncomputable def self_extension_map {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] :
    (Algebra.Extension.self R K).Hom (Algebra.Extension.self R L) := by
  refine ⟨algebraMap K L, ?_, ?_⟩
  · intro x
    change (algebraMap K L) ((algebraMap R K) x) = (algebraMap R L) ((algebraMap R R) x)
    simpa only [Algebra.algebraMap_self_apply] using (IsScalarTower.algebraMap_apply R K L x).symm
  · intro x
    change (algebraMap L L) ((algebraMap K L) x) = (algebraMap K L) ((algebraMap K K) x)
    simp only [Algebra.algebraMap_self_apply]

set_option backward.isDefEq.respectTransparency false in
noncomputable def self_space_equiv (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    (Algebra.Extension.self R K).CotangentSpace ≃ₗ[K] Ω[K⁄R] := by
  change K ⊗[K] Ω[K⁄R] ≃ₗ[K] Ω[K⁄R]
  exact TensorProduct.lid K _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem self_extension_map_cotangentSpace_generator {R K L : Type u}
    [CommRing R] [CommRing K] [CommRing L] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] (x : K) :
    (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L)))
      (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) =
        (((1 : L) ⊗ₜ[L] (KaehlerDifferential.D R L (algebraMap K L x) : Ω[L⁄R])) : L ⊗[L] Ω[L⁄R]) := by
  have h := Algebra.Extension.CotangentSpace.map_tmul
    (self_extension_map (R := R) (K := K) (L := L)) (1 : K) x
  change (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L)))
      (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) =
      (((algebraMap K L (1 : K)) ⊗ₜ[L] (KaehlerDifferential.D R L (algebraMap K L x) : Ω[L⁄R])) : L ⊗[L] Ω[L⁄R]) at h
  simpa only [map_one] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem self_etale_space_bijective {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L] :
    Function.Bijective ((Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L))).liftBaseChange L) := by
  let e : L ⊗[K] (Algebra.Extension.self R K).CotangentSpace ≃ₗ[L]
      (Algebra.Extension.self R L).CotangentSpace :=
    ((self_space_equiv R K).baseChange K L _ _) ≪≫ₗ
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R K L ≪≫ₗ (self_space_equiv R L).symm
  have heq : (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L))).liftBaseChange L = e.toLinearMap := by
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l x =>
      change K ⊗[K] Ω[K⁄R] at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul z ω =>
        induction ω using KaehlerDifferential.inductionOn generalizing l z with
        | D y =>
          have hgen := Algebra.Extension.CotangentSpace.map_tmul
            (self_extension_map (R := R) (K := K) (L := L)) z y
          change (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L)))
              ((z ⊗ₜ[K] (KaehlerDifferential.D R K y : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) =
            ((algebraMap K L z) ⊗ₜ[L] (KaehlerDifferential.D R L (algebraMap K L y) : Ω[L⁄R])) at hgen
          dsimp only [e]
          simp only [LinearMap.liftBaseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
            LinearEquiv.baseChange_tmul, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
            KaehlerDifferential.mapBaseChange_tmul]
          change l • (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L)))
              ((z ⊗ₜ[K] (KaehlerDifferential.D R K y : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) =
            (self_space_equiv R L).symm (l • KaehlerDifferential.map R R K L
              ((self_space_equiv R K) ((z ⊗ₜ[K] (KaehlerDifferential.D R K y : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R])))
          change l • (Algebra.Extension.CotangentSpace.map (self_extension_map (R := R) (K := K) (L := L)))
              ((z ⊗ₜ[K] (KaehlerDifferential.D R K y : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) =
            (TensorProduct.lid L Ω[L⁄R]).symm (l • KaehlerDifferential.map R R K L
              ((TensorProduct.lid K Ω[K⁄R]) (z ⊗ₜ[K] KaehlerDifferential.D R K y)))
          have hk : (TensorProduct.lid K Ω[K⁄R]) (z ⊗ₜ[K] KaehlerDifferential.D R K y) =
              z • KaehlerDifferential.D R K y := rfl
          have hm : KaehlerDifferential.map R R K L (z • KaehlerDifferential.D R K y) =
              (algebraMap K L z) • KaehlerDifferential.D R L (algebraMap K L y) := by
            rw [map_smul, KaehlerDifferential.map_D]
            exact (IsScalarTower.algebraMap_smul (R := K) (A := L) z _).symm
          rw [hgen, hk, hm, map_smul, TensorProduct.lid_symm_apply]
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | smul t ω ih =>
          simpa only [← TensorProduct.smul_tmul, smul_eq_mul] using ih l (t * z)
        | add ω η ih ih' =>
          simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) (ih l z) (ih' l z)
  rw [heq]
  exact e.bijective
end HodgeAtoms
