module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.TensorProduct.Maps

public section

open TensorProduct

namespace HodgeAtoms

universe u

/-- A pushout of commutative rings, with its universal property and with the base change of
flatness, formal unramifiedness and finite type. -/
theorem exists_ring_pushout (C A B : Type u) [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra C B] :
    ∃ (P : Type u) (_ : CommRing P) (i : A →+* P) (j : B →+* P),
      i.comp (algebraMap C A) = j.comp (algebraMap C B) ∧
      (∀ (S : Type u) [CommRing S] (f : A →+* S) (g : B →+* S),
        f.comp (algebraMap C A) = g.comp (algebraMap C B) →
          ∃ k : P →+* S, k.comp i = f ∧ k.comp j = g) ∧
      (∀ (S : Type u) [CommRing S] (k k' : P →+* S),
        k.comp i = k'.comp i → k.comp j = k'.comp j → k = k') ∧
      (Module.Flat C B → i.Flat) ∧ (Module.Flat C A → j.Flat) ∧
      (Algebra.FormallyUnramified C B → i.FormallyUnramified) ∧
      (Algebra.FiniteType C B → i.FiniteType) := by
  refine ⟨A ⊗[C] B, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : B →ₐ[C] A ⊗[C] B), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · ext c
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul c
  · intro S _ f g hfg
    letI : Algebra C S := (f.comp (algebraMap C A)).toAlgebra
    let f' : A →ₐ[C] S := { f with commutes' := fun _ => rfl }
    let g' : B →ₐ[C] S := { g with commutes' := fun c => (RingHom.congr_fun hfg c).symm }
    let k : A ⊗[C] B →ₐ[C] S :=
      Algebra.TensorProduct.lift f' g' (fun _ _ => mul_comm _ _)
    refine ⟨RingHomClass.toRingHom k, ?_, ?_⟩
    · refine RingHom.ext fun a => ?_
      refine (Algebra.TensorProduct.lift_tmul f' g' (fun _ _ => mul_comm _ _) a 1).trans ?_
      rw [map_one, mul_one]
      rfl
    · refine RingHom.ext fun b => ?_
      refine (Algebra.TensorProduct.lift_tmul f' g' (fun _ _ => mul_comm _ _) 1 b).trans ?_
      rw [map_one, one_mul]
      rfl
  · intro S _ k k' hi hj
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      have e : a ⊗ₜ[C] b = (a ⊗ₜ[C] (1 : B)) * ((1 : A) ⊗ₜ[C] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 : k (a ⊗ₜ[C] 1) = k' (a ⊗ₜ[C] 1) := RingHom.congr_fun hi a
      have h2 : k (1 ⊗ₜ[C] b) = k' (1 ⊗ₜ[C] b) := RingHom.congr_fun hj b
      rw [e, map_mul, map_mul, h1, h2]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro _
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A (A ⊗[C] B))
  · intro _
    have h1 : (algebraMap B (B ⊗[C] A)).Flat :=
      RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B (B ⊗[C] A))
    have h2 : (RingHomClass.toRingHom
        (Algebra.TensorProduct.comm C B A).toRingEquiv).Flat :=
      RingHom.Flat.of_bijective (Algebra.TensorProduct.comm C B A).bijective
    have h3 := RingHom.Flat.comp h1 h2
    have e : (RingHomClass.toRingHom (Algebra.TensorProduct.comm C B A).toRingEquiv).comp
        (algebraMap B (B ⊗[C] A)) =
        RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : B →ₐ[C] A ⊗[C] B) := by
      ext b
      rfl
    rwa [e] at h3
  · intro _
    exact RingHom.formallyUnramified_algebraMap.mpr
      (inferInstance : Algebra.FormallyUnramified A (A ⊗[C] B))
  · intro _
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A (A ⊗[C] B))

end HodgeAtoms
