module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_commute
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.ordinary_add
import HodgeAtoms.Nodes.«def».chow.torus_character_line.tensor_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i
/-- The first Chern class of the character line for a sum of characters is the sum of the first
Chern classes, as elements of the operational Chow ring of the equivariant point. -/
theorem equivariantChowChernCharacter_add
    (χ ψ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm (χ + ψ))) 1) =
      equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1) +
      equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ)) 1) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_add, equivariantChowHomogeneousOperation_coe]
  funext t
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  set Eχψ := stackFiniteLocallyFree_pullback
    (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm (χ + ψ)) with hEχψdef
  set Eχ := stackFiniteLocallyFree_pullback
    (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ) with hEχdef
  set Eψ := stackFiniteLocallyFree_pullback
    (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ) with hEψdef
  simp only [Pi.add_apply]
  show (equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχψ 1).val t
      (inc[t.source, i] x) =
    (equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχ 1).val t
        (inc[t.source, i] x) +
      (equivariantChowChernClass (equivariantChowPoint (k := k) r) Eψ 1).val t
        (inc[t.source, i] x)
  by_cases ha : Nonempty (GeometricPoint t.source.toStackOver.X)
  · have hEχψ : ∀ (y : (stackActionQuotient Tgrp (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).X.toSchPseudofunctor.CoGrothendieck)
        (s : y.base), (Eχψ.pullback y).rank s = 1 :=
      stackFiniteLocallyFree_pullback_rank _ _ 1 (fun z w => torusCharacterLine_rank _ z w)
    have hEχ : ∀ (y : (stackActionQuotient Tgrp (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).X.toSchPseudofunctor.CoGrothendieck)
        (s : y.base), (Eχ.pullback y).rank s = 1 :=
      stackFiniteLocallyFree_pullback_rank _ _ 1 (fun z w => torusCharacterLine_rank _ z w)
    have hEψ : ∀ (y : (stackActionQuotient Tgrp (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).X.toSchPseudofunctor.CoGrothendieck)
        (s : y.base), (Eψ.pullback y).rank s = 1 :=
      stackFiniteLocallyFree_pullback_rank _ _ 1 (fun z w => torusCharacterLine_rank _ z w)
    set b0 := chosenStablePair t.source 1 i with hb0def
    have hb1 : t.source.toStackOver.chowDimension - (i - ((1 : ℕ) : ℤ)) < (b0.codim : ℤ) :=
      chosenStablePair_spec t.source 1 i
    have hFχψ : ∀ (y : (b0.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eχψ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eχψ 1 hEχψ y s
    have hFχ : ∀ (y : (b0.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eχ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eχ 1 hEχ y s
    have hFψ : ∀ (y : (b0.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eψ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eψ 1 hEψ y s
    let q := stackActionQuotientForget Tgrp t.source.stack t.source.action
    let forget := (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    let Qf := (b0.toQuotient q).left.vcomp
      (stackActionQuotientMap Tgrp t.source.stack
        (equivariantChowPoint (k := k) r).stack t.source.action
        (equivariantChowPoint (k := k) r).action t.hom).left
    let L := fun χ' : ULift.{u} (Fin r) →₀ ℤ =>
      torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ'
    obtain ⟨τ⟩ := stackActionQuotientMap_forget_iso Tgrp t.source.stack
      (equivariantChowPoint (k := k) r).stack t.source.action
      (equivariantChowPoint (k := k) r).action t.hom
    obtain ⟨m, c, hmc⟩ := b0.exists_mixed_pullback_carrierIso q
      (stackActionQuotientMap Tgrp t.source.stack
        (equivariantChowPoint (k := k) r).stack t.source.action
        (equivariantChowPoint (k := k) r).action t.hom).left forget τ
    have toMixed := fun χ' : ULift.{u} (Fin r) →₀ ℤ => hmc (L χ')
    have hG := fun χ' : ULift.{u} (Fin r) →₀ ℤ =>
      stackFiniteLocallyFree_pullback_rank m (stackFiniteLocallyFree_pullback c (L χ')) 1
        (stackFiniteLocallyFree_pullback_rank c (L χ') 1
          (fun z w => torusCharacterLine_rank χ' z w))
    obtain ⟨gχ⟩ := toMixed χ
    obtain ⟨gψ⟩ := toMixed ψ
    obtain ⟨gχψ⟩ := toMixed (χ + ψ)
    obtain ⟨i1⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso m
      (stackFiniteLocallyFree_pullback c (L χ)) (stackFiniteLocallyFree_pullback c (L ψ))
    obtain ⟨i2⟩ := torusCharacterLine_scheme_tensor_carrierIso
      (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ ψ c
    have hadd := ordinaryChern_one_add_tensor (b0.mixed q)
      ((t.source.comparisons i).mixedDM b0)
      (stackFiniteLocallyFree_pullback m (stackFiniteLocallyFree_pullback c (L χ)))
      (stackFiniteLocallyFree_pullback m (stackFiniteLocallyFree_pullback c (L ψ)))
      (stackFiniteLocallyFree_pullback Qf Eχψ)
      (hG χ) (hG ψ) hFχψ
      ⟨i1.symm ≪≫ stackFiniteLocallyFree_pullbackCarrierIso m i2 ≪≫ gχψ⟩
      (i + (b0.pair.dimension : ℤ) - (r : ℤ))
      (equivariantChowEval t.source i ha b0 x)
    have hiso := (Classical.choose_spec
      (equivariantChernOperations_compatible (K := k))).2.2.2.2
    rw [LinearMap.congr_fun (hiso (b0.mixed q) ((t.source.comparisons i).mixedDM b0)
        (stackFiniteLocallyFree_pullback m (stackFiniteLocallyFree_pullback c (L χ)))
        (stackFiniteLocallyFree_pullback Qf Eχ) 1 _ ⟨gχ⟩),
      LinearMap.congr_fun (hiso (b0.mixed q) ((t.source.comparisons i).mixedDM b0)
        (stackFiniteLocallyFree_pullback m (stackFiniteLocallyFree_pullback c (L ψ)))
        (stackFiniteLocallyFree_pullback Qf Eψ) 1 _ ⟨gψ⟩)] at hadd
    have stepχψ := equivariantChowChernClass_apply_lof_of_rank_one Eχψ t i ha b0 hb1 x
    have stepχ := equivariantChowChernClass_apply_lof_of_rank_one Eχ t i ha b0 hb1 x
    have stepψ := equivariantChowChernClass_apply_lof_of_rank_one Eψ t i ha b0 hb1 x
    rw [stepχψ, stepχ, stepψ, hadd]
    erw [map_add, map_add, map_add]
    rfl
  · haveI := equivariantChowGroup_subsingleton t.source i ha
    have hx : x = 0 := Subsingleton.elim x 0
    simp only [hx]
    erw [map_zero, map_zero, map_zero, map_zero, add_zero]


/-- The character-to-first-Chern-class assignment as a `ℤ`-linear map to the operational Chow
ring of the equivariant point. -/
def equivariantChowCharacterIntLinearMap :
    Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) →ₗ[ℤ]
      equivariantOperationalChowRing (equivariantChowPoint (k := k) r) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun χ =>
        equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
          (equivariantChowChernClass (equivariantChowPoint (k := k) r)
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
                (equivariantChowPoint (k := k) r).action).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1)
      map_zero' := by
        have h := equivariantChowChernCharacter_add (k := k) (r := r)
          (0 : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) 0
        simp only [add_zero] at h
        have h2 : ∀ x : equivariantOperationalChowRing (equivariantChowPoint (k := k) r),
            x = x + x → x = 0 := by
          intro x hx
          have hx2 : x + 0 = x + x := by rw [add_zero, ← hx]
          exact (add_left_cancel hx2).symm
        exact h2 _ h
      map_add' := fun χ ψ => equivariantChowChernCharacter_add χ ψ }

/-- The rational character-to-first-Chern-class assignment as a `ℚ`-linear map from the
rationalized character lattice to the operational Chow ring of the equivariant point. -/
def equivariantChowCharacterLinearMap :
    (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) →ₗ[ℚ]
      equivariantOperationalChowRing (equivariantChowPoint (k := k) r) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℚ _ equivariantChowCharacterIntLinearMap)

/-- The images of the rational character-to-first-Chern-class map pairwise commute in the
operational Chow ring of the equivariant point. -/
theorem equivariantChowCharacterLinearMap_commute
    (v w : ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    Commute (equivariantChowCharacterLinearMap (k := k) (r := r) v)
      (equivariantChowCharacterLinearMap (k := k) (r := r) w) := by
  induction v using TensorProduct.inductionOn with
  | tmul q χ =>
    induction w using TensorProduct.inductionOn with
    | tmul r' ψ =>
      have hχψ : Commute (equivariantChowCharacterIntLinearMap (k := k) (r := r) χ)
          (equivariantChowCharacterIntLinearMap (k := k) (r := r) ψ) :=
        equivariantChowChernCharacter_mul_comm (k := k) (r := r) χ ψ
      simp only [equivariantChowCharacterLinearMap,
        TensorProduct.AlgebraTensorModule.lift_tmul,
        LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Algebra.smul_def]
      exact Commute.mul_left (Algebra.commutes q _)
        (Commute.mul_right (Algebra.commutes r' _).symm hχψ)
    | add w₁ w₂ ih₁ ih₂ => rw [map_add]; exact Commute.add_right ih₁ ih₂
  | add v₁ v₂ ih₁ ih₂ => rw [map_add]; exact Commute.add_left ih₁ ih₂

/-- The subalgebra generated by the first Chern classes of character lines is commutative. -/
instance equivariantChowCharacterAdjoinCommSemiring : CommSemiring
    (Algebra.adjoin ℚ (Set.range (equivariantChowCharacterLinearMap (k := k) (r := r)))) :=
  { (inferInstance : Semiring
      (Algebra.adjoin ℚ (Set.range (equivariantChowCharacterLinearMap (k := k) (r := r))))) with
    mul_comm := by
          intro a b
          apply Subtype.ext
          obtain ⟨x, hx⟩ := a
          obtain ⟨y, hy⟩ := b
          show x * y = y * x
          induction hx using Algebra.adjoin_induction with
          | mem x hx =>
            obtain ⟨v, rfl⟩ := hx
            induction hy using Algebra.adjoin_induction with
            | mem y hy =>
              obtain ⟨w, rfl⟩ := hy
              exact equivariantChowCharacterLinearMap_commute v w
            | algebraMap q => exact (Algebra.commutes q _).symm
            | add y₁ y₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
            | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, mul_assoc]
          | algebraMap q => exact Algebra.commutes q _
          | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
          | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc] }

/-- The algebra homomorphism from the symmetric algebra on the rationalized character lattice to
the operational Chow ring of the equivariant point induced by first Chern classes, factored
through the commutative subalgebra they generate. -/
def equivariantChowCoefficientHom :
    SymmetricAlgebra ℚ
        (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) →ₐ[ℚ]
      equivariantOperationalChowRing (equivariantChowPoint (k := k) r) :=
  (Algebra.adjoin ℚ
    (Set.range (equivariantChowCharacterLinearMap (k := k) (r := r)))).val.comp
    (SymmetricAlgebra.lift
      { toFun := fun v =>
          ⟨equivariantChowCharacterLinearMap (k := k) (r := r) v,
            Algebra.subset_adjoin ⟨v, rfl⟩⟩
        map_add' := fun v w => Subtype.ext (map_add _ v w)
        map_smul' := fun q v => Subtype.ext (map_smul _ q v) })

/-- The rational character-to-first-Chern-class map on a pure tensor is the scalar multiple of
the first Chern class of the character line. -/
theorem equivariantChowCharacterLinearMap_tmul (q : ℚ)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowCharacterLinearMap (k := k) (r := r) (q ⊗ₜ[ℤ] χ) =
      q • equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1) := by
  simp only [equivariantChowCharacterLinearMap, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply]
  rfl

/-- The coefficient homomorphism on a degree-one generator is the rational
character-to-first-Chern-class map. -/
theorem equivariantChowCoefficientHom_ι
    (v : ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowCoefficientHom (SymmetricAlgebra.ι ℚ _ v) =
      equivariantChowCharacterLinearMap (k := k) (r := r) v := by
  show (Algebra.adjoin ℚ
      (Set.range (equivariantChowCharacterLinearMap (k := k) (r := r)))).val
      (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℚ _ v)) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

/-- The coefficient homomorphism sends a character generator to the first Chern class of its
character line in the operational Chow ring of the equivariant point. -/
theorem equivariantChowCoefficientHom_gen
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowCoefficientHom (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ)) =
      equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1) := by
  have hι : ∀ v : ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))),
      equivariantChowCoefficientHom (SymmetricAlgebra.ι ℚ _ v) =
        equivariantChowCharacterLinearMap (k := k) (r := r) v := by
    intro v
    show (Algebra.adjoin ℚ
        (Set.range (equivariantChowCharacterLinearMap (k := k) (r := r)))).val
        (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℚ _ v)) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  rw [hι]
  simp only [equivariantChowCharacterLinearMap, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]
  rfl

end HodgeAtoms.Stack
