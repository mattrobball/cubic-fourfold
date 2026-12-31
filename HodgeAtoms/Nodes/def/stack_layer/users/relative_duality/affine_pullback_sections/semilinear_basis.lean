module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.Finsupp.SMul
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension along a free ring extension

If `j : M → P` is the universal semilinear map along a ring homomorphism `c : R → S` and `S` is
free over `R` on a family `b`, every element of `P` is a unique finite sum of terms `b i • j x`.
-/

public section

open CategoryTheory TensorProduct

namespace HodgeAtoms

universe v

/-- Let `c : R → S` be a homomorphism of commutative rings, `j : M → P` an additive map from an
`R`-module to an `S`-module that is semilinear along `c` and universal for such maps, and `b` a
family of elements of `S` such that every element of `S` is a unique finite combination of the
`b i` with coefficients in `R`. Then every element of `P` is a unique finite sum of terms
`b i • j x`. -/
@[blueprint "semilinear_universal_map_free_sum"]
theorem bijective_sum_smul_of_existsUnique {R S M P I : Type v} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P] (c : R →+* S) (j : M → P)
    (hjadd : ∀ x y, j (x + y) = j x + j y) (hjsmul : ∀ (r : R) (x : M), j (r • x) = c r • j x)
    (h : ∀ (Q : ModuleCat.{v} S) (g : M → Q), (∀ x y, g (x + y) = g x + g y) →
      (∀ (r : R) (x : M), g (r • x) = c r • g x) →
        ∃! g' : ModuleCat.of S P ⟶ Q, ∀ m, g'.hom (j m) = g m)
    (b : I → S) (hb : Function.Bijective (fun r : I →₀ R => r.sum fun i a => c a * b i)) :
    Function.Bijective (fun m : I →₀ M => m.sum fun i x => b i • j x) := by
  classical
  letI : Algebra R S := c.toAlgebra
  letI : Module R P := Module.compHom P c
  haveI : IsScalarTower R S P := ⟨fun r s p => mul_smul (c r) s p⟩
  let jl : M →ₗ[R] P := { toFun := j, map_add' := hjadd, map_smul' := hjsmul }
  have hB : IsBaseChange S jl := by
    refine IsBaseChange.of_lift_unique jl fun Q _ _ _ _ g => ?_
    letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
    obtain ⟨g', h1, h2⟩ := h (ModuleCat.of S Q) g g.map_add (fun r x =>
      (g.map_smul r x).trans (algebraMap_smul S r (g x)).symm)
    refine ⟨g'.hom, LinearMap.ext h1, fun g'' h'' => ?_⟩
    have h3 := h2 (ModuleCat.ofHom g'') fun m => LinearMap.congr_fun h'' m
    exact congrArg ModuleCat.Hom.hom h3
  let L : (I →₀ R) →ₗ[R] S := Finsupp.linearCombination R b
  have hL : Function.Bijective L := by
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp hb
    exact Finsupp.sum_congr fun i _ => (Algebra.smul_def (r i) (b i)).symm
  let B : Module.Basis I R S := Module.Basis.ofRepr (LinearEquiv.ofBijective L hL).symm
  have hBb : ∀ i, B i = b i := fun i => by
    exact (Finsupp.linearCombination_single R 1 i).trans (one_smul R (b i))
  have hcomp := (hB.equiv.bijective).comp (TensorProduct.equivFinsuppOfBasisLeft
    (N := M) B).symm.bijective
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp hcomp
  refine (congrArg hB.equiv (TensorProduct.equivFinsuppOfBasisLeft_symm_apply B m)).trans ?_
  refine (map_finsuppSum hB.equiv m _).trans ?_
  exact Finsupp.sum_congr fun i _ => (hB.equiv_tmul (B i) (m i)).trans
    (congrArg (· • j (m i)) (hBb i))

end HodgeAtoms
