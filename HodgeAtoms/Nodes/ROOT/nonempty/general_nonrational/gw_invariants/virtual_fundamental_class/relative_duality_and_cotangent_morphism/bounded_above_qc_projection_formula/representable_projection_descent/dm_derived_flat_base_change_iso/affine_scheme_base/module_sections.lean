module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.pushout_base_change
import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change of sections along a pushout of rings of functions
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- A semilinear map with the universal property of extension of scalars, for modules given with
their scalar actions, is compared with a second one over a pushout of rings: a linear map which
agrees with an isomorphism of the sources is bijective. -/
theorem bijective_of_universal_pushout
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (a : A →+* B) (c : A →+* C) (b : B →+* D) (d : C →+* D)
    (hpush : IsPushout (CommRingCat.ofHom c) (CommRingCat.ofHom a) (CommRingCat.ofHom d)
      (CommRingCat.ofHom b))
    {N N' M P : Type (u + 1)} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module B N']
    [AddCommGroup M] [Module C M] [AddCommGroup P] [Module D P]
    (φ₁ : N → N') (hφ₁ : ∀ x y, φ₁ (x + y) = φ₁ x + φ₁ y)
    (hs₁ : ∀ (r : A) n, φ₁ (r • n) = a r • φ₁ n)
    (φ₂ : M → P) (hφ₂ : ∀ x y, φ₂ (x + y) = φ₂ x + φ₂ y)
    (hs₂ : ∀ (r : C) m, φ₂ (r • m) = d r • φ₂ m)
    (u₁ : ∀ (Q : Type (u + 1)) [AddCommGroup Q] [Module B Q] (g : N → Q),
      (∀ x y, g (x + y) = g x + g y) → (∀ (r : A) n, g (r • n) = a r • g n) →
      ∃! g' : N' → Q, (∀ x y, g' (x + y) = g' x + g' y) ∧ (∀ (r : B) z, g' (r • z) = r • g' z) ∧
        ∀ n, g' (φ₁ n) = g n)
    (u₂ : ∀ (Q : Type (u + 1)) [AddCommGroup Q] [Module D Q] (g : M → Q),
      (∀ x y, g (x + y) = g x + g y) → (∀ (r : C) m, g (r • m) = d r • g m) →
      ∃! g' : P → Q, (∀ x y, g' (x + y) = g' x + g' y) ∧ (∀ (r : D) z, g' (r • z) = r • g' z) ∧
        ∀ m, g' (φ₂ m) = g m)
    (i : N → M) (hi : Function.Bijective i) (hiadd : ∀ x y, i (x + y) = i x + i y)
    (his : ∀ (r : A) n, i (r • n) = c r • i n)
    (F : N' → P) (hFadd : ∀ x y, F (x + y) = F x + F y) (hFs : ∀ (r : B) z, F (r • z) = b r • F z)
    (hF : ∀ n, F (φ₁ n) = φ₂ (i n)) : Function.Bijective F := by
  letI : Algebra A B := a.toAlgebra
  letI : Algebra A C := c.toAlgebra
  letI : Algebra B D := b.toAlgebra
  letI : Algebra C D := d.toAlgebra
  letI : Algebra A D := (d.comp c).toAlgebra
  have htower : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htower' : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun r =>
    congrArg (fun k : CommRingCat.of A ⟶ CommRingCat.of D => k.hom r) hpush.w
  have hpo : Algebra.IsPushout A B C D :=
    (CommRingCat.isPushout_iff_isPushout.mp hpush.flip)
  letI : Module A M := Module.compHom M c
  have htowerM : IsScalarTower A C M := ⟨fun r s m => mul_smul (c r) s m⟩
  letI : Module A N' := Module.compHom N' a
  have htowerN : IsScalarTower A B N' := ⟨fun r s n => mul_smul (a r) s n⟩
  letI : Module B P := Module.compHom P b
  letI : Module C P := Module.compHom P d
  have htowerP : IsScalarTower B D P := ⟨fun r s p => mul_smul (b r) s p⟩
  have htowerCP : IsScalarTower C D P := ⟨fun r s p => mul_smul (d r) s p⟩
  letI : Module A P := Module.compHom P (b.comp a)
  have htowerABP : IsScalarTower A B P := ⟨fun r s p => mul_smul (b (a r)) (b s) p ▸
    congrArg (· • p) (b.map_mul (a r) s)⟩
  let f₁ : N →ₗ[A] N' := { toFun := φ₁, map_add' := hφ₁, map_smul' := hs₁ }
  have h₁ : IsBaseChange B f₁ := by
    refine IsBaseChange.of_lift_unique f₁ fun Q _ _ _ _ g => ?_
    letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup B
    obtain ⟨g', ⟨ha, hs, he⟩, huniq⟩ := u₁ Q g g.map_add (fun r n =>
      (g.map_smul r n).trans (algebraMap_smul B r (g n)).symm)
    refine ⟨{ toFun := g', map_add' := ha, map_smul' := hs }, LinearMap.ext he, fun g'' h'' => ?_⟩
    exact LinearMap.ext (congrFun (huniq g'' ⟨g''.map_add, g''.map_smul,
      fun n => LinearMap.congr_fun h'' n⟩))
  let f₂ : M →ₗ[C] P :=
    { toFun := φ₂
      map_add' := hφ₂
      map_smul' := hs₂ }
  have h₂ : IsBaseChange D f₂ := by
    refine IsBaseChange.of_lift_unique f₂ fun Q _ _ _ _ g => ?_
    letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup D
    obtain ⟨g', ⟨ha, hs, he⟩, huniq⟩ := u₂ Q g g.map_add (fun r m =>
      (g.map_smul r m).trans (algebraMap_smul D r (g m)).symm)
    refine ⟨{ toFun := g', map_add' := ha, map_smul' := hs }, LinearMap.ext he, fun g'' h'' => ?_⟩
    exact LinearMap.ext (congrFun (huniq g'' ⟨g''.map_add, g''.map_smul,
      fun m => LinearMap.congr_fun h'' m⟩))
  obtain ⟨σ, hσ⟩ := pushout_isBaseChange_cancel A B C D htower htower' hpo htowerM htowerCP
    htowerP f₂ h₂
  let j₀ : N →ₗ[A] M := { toFun := i, map_add' := hiadd, map_smul' := fun r n => his r n }
  let j : N ≃ₗ[A] M := LinearEquiv.ofBijective j₀ hi
  let FB : N' →ₗ[B] P := { toFun := F, map_add' := hFadd, map_smul' := hFs }
  have heq : FB.comp h₁.equiv.toLinearMap =
      σ.toLinearMap.comp (j.baseChange A B N M).toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun s n => ?_
    have h : FB (h₁.equiv ((1 : B) ⊗ₜ[A] n)) = σ ((1 : B) ⊗ₜ[A] i n) := by
      rw [h₁.equiv_tmul, one_smul, hσ]
      exact hF n
    have hs : ∀ (x : B ⊗[A] N), x = s ⊗ₜ n → x = s • ((1 : B) ⊗ₜ[A] n) := fun x hx => by
      rw [hx, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change FB (h₁.equiv (s ⊗ₜ[A] n)) = σ (s ⊗ₜ[A] i n)
    rw [hs _ rfl, map_smul, map_smul, h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  have hcomp : Function.Bijective (FB ∘ h₁.equiv) := by
    have : FB ∘ h₁.equiv = σ ∘ (j.baseChange A B N M) := funext (LinearMap.congr_fun heq)
    rw [this]
    exact σ.bijective.comp (j.baseChange A B N M).bijective
  exact (Function.Bijective.of_comp_iff FB h₁.equiv.bijective).mp hcomp

/-- The identification of the functions on an affine scheme with the functions on a presheaf it
represents is natural in the scheme. -/
theorem globalFunctionsMap_evaluation_symm_natural {T T' : Scheme.{u}}
    {V V' : Scheme.{u}ᵒᵖ ⥤ Type u} (e : V ≅ yoneda.obj T) (e' : V' ≅ yoneda.obj T')
    (m : V' ⟶ V) (m' : T' ⟶ T) (hm : e'.hom ≫ yoneda.map m' = m ≫ e.hom) (s : Γ(T, ⊤)) :
    globalFunctionsMap m (globalFunctionsMap e.hom ((representedGlobalSectionsEvaluation T).symm s)) =
      globalFunctionsMap e'.hom ((representedGlobalSectionsEvaluation T').symm (m'.appTop s)) := by
  rw [← representedGlobalSectionsEvaluation_transport, globalFunctionsMap_comp_apply,
    globalFunctionsMap_comp_apply, hm]

end HodgeAtoms.Stack
