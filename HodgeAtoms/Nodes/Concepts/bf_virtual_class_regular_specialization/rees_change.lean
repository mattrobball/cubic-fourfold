module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

public section
set_option autoImplicit false

open TensorProduct

namespace HodgeAtoms

/-- Flat change of chart for the double deformation, with both Laurent
indices unchanged. In particular the two deformation parameters are preserved. -/
theorem doubleExtRees_flatBaseChange {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I J : Ideal R) :
    ∃ e : S ⊗[R] (doubleExtRees I J) ≃ₐ[S]
        doubleExtRees (I.map (algebraMap R S)) (J.map (algebraMap R S)),
      ∀ (s : S) (x : doubleExtRees I J) (p : ℤ × ℤ),
        (e (s ⊗ₜ[R] x)).val.coeff p = s * algebraMap R S (x.val.coeff p) := by
  classical
  let B := doubleExtRees I J
  let C := doubleExtRees (I.map (algebraMap R S)) (J.map (algebraMap R S))
  let σ : AddMonoidAlgebra R (ℤ × ℤ) →ₐ[R] AddMonoidAlgebra S (ℤ × ℤ) :=
    AddMonoidAlgebra.mapAlgHom _ (Algebra.ofId R S)
  have coeff (x : AddMonoidAlgebra R (ℤ × ℤ)) (p : ℤ × ℤ) :
      (σ x).coeff p = algebraMap R S (x.coeff p) :=
    AddMonoidAlgebra.coeff_mapAlgHom _ _ _
  let F : S ⊗[R] B →ₐ[S] AddMonoidAlgebra S (ℤ × ℤ) :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) (σ.comp B.val) (fun _ _ => Commute.all _ _)
  have eval (s : S) (x : B) : F (s ⊗ₜ[R] x) = s • σ x.val :=
    (Algebra.smul_def s (σ x.val)).symm
  have inj : Function.Injective F := by
    have hσ : IsBaseChange S σ.toLinearMap := by
      have h := (IsBaseChange.linearMap R S).finsuppPow (ℤ × ℤ)
      exact (IsBaseChange.iff_of_equiv_comm
        (AddMonoidAlgebra.coeffLinearEquiv R).symm
        (AddMonoidAlgebra.coeffLinearEquiv S).symm
        (LinearMap.ext fun v => by ext p; simp [coeff, σ])).mp h
    have hf (x : S ⊗[R] B) :
        hσ.equiv (B.val.toLinearMap.lTensor S x) = F x := by
      induction x with
      | tmul s b => rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, eval]; rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      B.val.toLinearMap (fun _ _ e => Subtype.ext e)
    apply hσ.equiv.injective
    rw [hf, hf, h]
  have ideal (p : ℤ × ℤ) :
      I.map (algebraMap R S) ^ p.1.toNat * J.map (algebraMap R S) ^ p.2.toNat =
      (I ^ p.1.toNat * J ^ p.2.toNat).map (algebraMap R S) := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
  have hr : F.range = C := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change F x ∈ C
      induction x with
      | add x y hx hy => rw [map_add]; exact C.add_mem hx hy
      | tmul s b =>
        rw [eval]
        apply C.smul_mem
        apply (doubleExtRees.mem_iff _ _).mpr
        intro p
        rw [coeff, ideal]
        exact Ideal.mem_map_of_mem _ (doubleExtRees.coeff_mem I J b p)
    · intro x hx
      have hmem := (doubleExtRees.mem_iff _ _).mp hx
      rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
      refine F.range.sum_mem fun p _ => ?_
      have hp := hmem p
      rw [ideal, Ideal.mem_map_iff_exists_sum_mul_map] at hp
      obtain ⟨t, ht, c, hsum⟩ := hp
      change AddMonoidAlgebra.singleAddHom p (x.coeff p) ∈ F.range
      rw [← hsum, map_sum]
      refine F.range.sum_mem fun i _ => ?_
      refine ⟨c i ⊗ₜ[R] doubleExtRees.mono I J p i.val (ht i.property), ?_⟩
      change F (c i ⊗ₜ[R] doubleExtRees.mono I J p i.val (ht i.property)) = _
      rw [eval, doubleExtRees.mono_val]
      simp only [σ, AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.smul_single]
      rfl
  refine ⟨(AlgEquiv.ofInjective F inj).trans (F.range.equivOfEq C hr), ?_⟩
  intro s x p
  change (F (s ⊗ₜ[R] x)).coeff p = _
  rw [eval, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff]
  rfl

end HodgeAtoms
