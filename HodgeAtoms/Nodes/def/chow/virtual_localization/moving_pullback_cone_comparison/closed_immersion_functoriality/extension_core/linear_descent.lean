module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_factor
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Projective

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A finite linear system over an affine scheme has a solution if it has
solutions on the affine members of a covering sieve. Test its cokernel on
the spectrum of its symmetric algebra, where degree one detects zero. -/
theorem coneSpecialization_matrixDescent {X : Scheme.{0}} [IsAffine X] {n m : ℕ}
    (L : (Fin m → Γ(X, ⊤)) →ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤))) (b : Fin n → Γ(X, ⊤))
    (S : Sieve X) (hs : S ∈ Scheme.fppfTopology X)
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ X), S f → IsAffine U →
      ∃ w : Fin m → Γ(U, ⊤), ∀ i, f.appTop (b i) =
        ∑ j, f.appTop (L (Pi.single j 1) i) * w j) :
    ∃ x, L x = b := by
  let R := Γ(X, ⊤)
  let M := (Fin n → R) ⧸ LinearMap.range L
  let B := CommRingCat.of (SymmetricAlgebra R M)
  let φ : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  let p := Spec.map φ ≫ X.isoSpec.inv
  have hp : p.appTop = φ ≫ (Scheme.ΓSpecIso B).inv := by
    rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality φ).symm
  let u := (SymmetricAlgebra.ι R M).comp (LinearMap.range L).mkQ
  suffices u b = 0 by
    rw [← map_zero (SymmetricAlgebra.ι R M)] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp (SymmetricAlgebra.ι_injective R M this)
  let e := (Scheme.ΓSpecIso B).inv
  apply (ConcreteCategory.bijective_of_isIso e).1
  apply regularSpecialization_affineSections _ (Scheme.fppfTopology.pullback_stable p hs)
  intro U f hf hu
  obtain ⟨w,hw⟩ := h (f ≫ p) hf hu
  let v := (e ≫ f.appTop).hom
  have he (x : Fin n → R) :
      v (u x) = ∑ i, (f ≫ p).appTop (x i) * v (u (Pi.single i 1)) := by
    have hx := (Pi.basisFun R (Fin n)).sum_repr x
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hx
    conv_lhs => rw [← hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, map_mul, Scheme.Hom.comp_appTop, hp]
    rfl
  change v (u b) = v 0
  rw [he]
  simp only [hw, Finset.sum_mul]
  rw [Finset.sum_comm, map_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : u (L (Pi.single j 1)) = 0 := by
    change SymmetricAlgebra.ι R M (Submodule.Quotient.mk _) = _
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self L _), map_zero]
  simp_rw [mul_right_comm _ (w j)]
  rw [← Finset.sum_mul, ← he, hz, map_zero, zero_mul]

/-- Linear forms on a finite projective module with finitely many prescribed
values descend along an fppf cover of an affine scheme. -/
theorem coneSpecialization_projectiveDescent {X : Scheme.{0}} [IsAffine X]
    {R E : Type} [CommRing R] [AddCommGroup E] [Module R E] [Module.Finite R E]
    [Module.Projective R E] (a : R →+* Γ(X, ⊤)) {n : ℕ} (x : Fin n → E)
    (b : Fin n → Γ(X, ⊤)) (S : Sieve X) (hs : S ∈ Scheme.fppfTopology X)
    (h : ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ X), S f → IsAffine U →
      ∃ v : E →ₛₗ[f.appTop.hom.comp a] Γ(U, ⊤), ∀ i, v (x i) = f.appTop (b i)) :
    ∃ v : E →ₛₗ[a] Γ(X, ⊤), ∀ i, v (x i) = b i := by
  obtain ⟨m,F,G,_,_,hFG⟩ := Module.Finite.exists_comp_eq_id_of_projective R E
  let L : (Fin m → Γ(X, ⊤)) →ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤)) :=
    LinearMap.pi fun i => ∑ j, a (G (x i) j) • LinearMap.proj j
  have he (w : Fin m → Γ(X, ⊤)) (i : Fin n) :
      L w i = ∑ j, a (G (x i) j) * w j := by
    simp [L, LinearMap.sum_apply]
  have hl (j : Fin m) (i : Fin n) : L (Pi.single j 1) i = a (G (x i) j) := by
    simp [he, Pi.single_apply]
  obtain ⟨w,hw⟩ := coneSpecialization_matrixDescent L b S hs (by
    intro U f hf hu
    obtain ⟨v,hv⟩ := h f hf hu
    refine ⟨fun j => v (F (Pi.single j 1)), fun i => ?_⟩
    have hx := (Pi.basisFun R (Fin m)).sum_repr (G (x i))
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hx
    have hxi : x i = F (∑ j, G (x i) j • Pi.single j 1) := by
      rw [hx]; exact (DFunLike.congr_fun hFG (x i)).symm
    rw [← hv]
    conv_lhs => rw [hxi]
    simp only [map_sum, map_smul, map_smulₛₗ, RingHom.comp_apply, smul_eq_mul, hl])
  refine ⟨{ toFun := fun y => ∑ j, a (G y j) * w j
            map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
            map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }, ?_⟩
  exact fun i => (he w i).symm.trans (congrFun hw i)

end HodgeAtoms.Stack
