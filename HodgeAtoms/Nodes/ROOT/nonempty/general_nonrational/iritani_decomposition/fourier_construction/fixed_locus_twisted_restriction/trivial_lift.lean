module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.polynomial
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.unlocalize.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import Mathlib.LinearAlgebra.TensorProduct.Lift
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A nonzero ordinary class on a proper stack with trivial action survives
character localization. Evaluate the single character variable at one. -/
theorem bigJFixed_trivial_lift (F : FppfSliceStack S)
    (hF : IsSeparatedDMFiniteType (Base(F)))
    (hp : dmFiniteTypeProperStacks.IsProperStack (Base(F)))
    (d : ℕ) (a : rationalChowGroup (Base(F)).X (d : ℤ)) (ha : a ≠ 0) :
    ∃ z : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1), z ≠ 0 := by
  classical
  let X := trivialEquivariantDMStack F hF 1
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
  let A := trivialCoherentAction (yonedaGrp.obj T) F.val
  obtain ⟨q,hq⟩ := torsorQuotientCoconeDescent (𝟙 T) F F A (𝟙 _)
  let i : LocalizedTrivialActionBettiIndex 1 F := (⟨q,hq⟩,⟨d,a⟩)
  let z := DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) (d : ℤ)
    (trivialEquivariantChowLift 1 F hF hq d a)
  refine ⟨LocalizedEquivariantChow.tmul X 1 z,fun h => ?_⟩
  obtain ⟨r,hr⟩ := (localizedEquivariantChow_tmul_one_eq_zero_iff X z).mp h
  let R := EquivariantChowCoefficients.{0} 1
  let χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) :=
    Finsupp.single ⟨0⟩ 1
  let g := equivariantChowCharacterGenerator (r := 1) χ
  have hv := trivialActionChow_polynomial_relation 1 F hF hp {i} (fun _ => g ^ r)
    (by rw [Finset.sum_singleton,map_pow,map_pow]; exact hr)
  rw [Finset.sum_singleton] at hv
  let V := fun n : ℕ => rationalChowGroup (Base(F)).X (n : ℤ)
  have ht : (g ^ r) ⊗ₜ[ℚ] a = 0 := by
    have hh := congrArg (DirectSum.component ℚ ℕ (fun n => R ⊗[ℚ] V n) i.2.1) hv
    rw [DirectSum.component.lof_self,map_zero] at hh
    exact hh
  let f : Additive (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) →ₗ[ℤ] ℚ :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun t => ((show ULift.{0} (Fin 1) →₀ ℤ from t) ⟨0⟩ : ℤ)
        map_zero' := Int.cast_zero
        map_add' := fun x y => Int.cast_add ((show ULift.{0} (Fin 1) →₀ ℤ from x) ⟨0⟩)
          ((show ULift.{0} (Fin 1) →₀ ℤ from y) ⟨0⟩) }
  let φ : R →ₐ[ℚ] ℚ := SymmetricAlgebra.lift (f.liftBaseChange ℚ)
  have hg : φ g = 1 := by
    unfold g φ; rw [equivariantChowCharacterGenerator_eq,SymmetricAlgebra.lift_ι_apply,
      LinearMap.liftBaseChange_tmul,one_smul]
    change (((Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ⟨0⟩ : ℤ) : ℚ) = 1
    simp
  have hh := congrArg ((TensorProduct.lid ℚ (V d)).toLinearMap ∘ₗ
    TensorProduct.map φ.toLinearMap (LinearMap.id : V d →ₗ[ℚ] V d)) ht
  apply ha
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,
    LinearMap.id_apply,TensorProduct.lid_tmul,map_pow,hg,one_pow,one_smul,map_zero] using hh
end HodgeAtoms
