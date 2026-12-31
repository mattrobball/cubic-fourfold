module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.isogeny_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.Concepts.localized_equivariant_chow_isogeny_restriction.coefficient_ring
import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TauCeti
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Both endpoint coordinates in terms of the exponent of the
pulled back character. -/
theorem seidelEndCharacterPowers
    (b : {b : T₁ ⟶ T₁ // TauCeti.GroupScheme.IsIsogeny b}) (kv c₁ c₂ : ℤ) (n : ℤ)
    (σ : ℂˣ) (t : 𝟙_ (Over S) ⟶ (T₁).X)
    (hmult1 : TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) = σ ^ n) :
      ClosedPointAction.pointsEquiv (t ≫ b.val.hom.hom ≫
        (loopTorusCocharacter c₁ c₂).hom.hom ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom) =
        σ ^ (n * (c₁ - kv * c₂)) ∧
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
        (ClosedPointAction.baseIso.hom ≫ (t ≫ b.val.hom.hom ≫
          (loopTorusCocharacter c₁ c₂).hom.hom)) ⟨false⟩ = σ ^ (n * c₂) := by
  have hc_true : TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
          c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool))) ⟨true⟩ = c₁ := by
    rw [TauCeti.SplitTorus.cocharEquiv_apply]
    simp [AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, toAdd_ofAdd]
  have hc_false : TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
          c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool))) ⟨false⟩ = c₂ := by
    rw [TauCeti.SplitTorus.cocharEquiv_apply]
    simp [AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, toAdd_ofAdd]
  have hc_ψ1 : TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1)))) ⟨0⟩ = 1 := by
    rw [TauCeti.SplitTorus.cocharEquiv_applyAddHom, Pi.single_eq_same]
  have hc_Fin : TauCeti.SplitTorus.cocharEquiv
      (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
        (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom) 0 = 1 := by
    rw [TauCeti.SplitTorus.cocharEquiv_apply]
    have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
    simp [hd]
  have hpoints : ∀ w : 𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X,
      ClosedPointAction.pointsEquiv w =
        TauCeti.SplitTorus.schemePointsMulEquiv (sigma := Fin 1)
          (ClosedPointAction.baseIso.hom ≫ w) 0 := by
    intro w
    have h := ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm (R := ℂ)
      (ClosedPointAction.pointsEquiv w)
    rw [MulEquiv.symm_apply_apply] at h
    exact h.symm
  have hcoord_true : TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
      ((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ⟨true⟩ =
      σ ^ (n * c₁) := by
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, hc_true, hmult1,
      ← zpow_mul]
  have hcoord_false : TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
      ((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ⟨false⟩ =
      σ ^ (n * c₂) := by
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, hc_false, hmult1,
      ← zpow_mul]
  have hmult_kv : TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) = σ ^ (n * (c₁ - kv * c₂)) := by
    rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
      Finsupp.prod_add_index (by intro a _; exact zpow_zero _)
        (by intro a _ b1 b2; exact zpow_add _ b1 b2),
      Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _),
      hcoord_true, hcoord_false, zpow_one, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  have hcoord3 : TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift (Fin 1))
      ((((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom) ⟨0⟩ =
      σ ^ (n * (c₁ - kv * c₂)) := by
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, hc_ψ1, hmult_kv,
      zpow_one]
  have hmult_final : TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (((((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) = σ ^ (n * (c₁ - kv * c₂)) := by
    rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
      Finsupp.prod_single_index (zpow_zero _), hcoord3, zpow_one]
  have hcoord4 : TauCeti.SplitTorus.schemePointsMulEquiv (sigma := Fin 1)
      ((((((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom) 0 =
      σ ^ (n * (c₁ - kv * c₂)) := by
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, hc_Fin, hmult_final,
      zpow_one]
  have hloop_hom : (loopTorusCocharacter c₁ c₂).hom.hom =
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
        (AddMonoidHom.toMultiplicative
          (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
            c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom :=
    congrArg (fun m => m.hom.hom) (loopTorusCocharacter_eq c₁ c₂)
  have hcomp_loop : ((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (loopTorusCocharacter c₁ c₂).hom.hom =
      (((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom := by
    rw [hloop_hom]
    rfl
  have hcomp_kv : ((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom =
      (((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom := rfl
  have hcomp_final : ((((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom =
      ((((((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift Bool)
          (AddMonoidHom.toMultiplicative
            (c₁ • Finsupp.applyAddHom (⟨true⟩ : ULift Bool) +
              c₂ • Finsupp.applyAddHom (⟨false⟩ : ULift Bool)))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom := rfl
  constructor
  · rw [hpoints]
    simp only [← Category.assoc]
    rw [hcomp_loop, hcomp_kv, hcomp_final]
    simp only [← Category.assoc]
    exact hcoord4
  · simp only [← Category.assoc]
    rw [hcomp_loop]
    exact hcoord_false

/-- Points of the composite one-parameter subgroup through an isogeny. -/
theorem seidelEndMotion_points
    (b : {b : T₁ ⟶ T₁ // TauCeti.GroupScheme.IsIsogeny b}) (kv c₁ c₂ : ℤ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ (σ : ℂˣ) (t : 𝟙_ (Over S) ⟶ (T₁).X),
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ t) ⟨0⟩ = σ →
      ClosedPointAction.pointsEquiv (t ≫ b.val.hom.hom ≫
        (loopTorusCocharacter c₁ c₂).hom.hom ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
            Finsupp.single (⟨false⟩ : ULift Bool) (-kv)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
          (AddMonoidHom.toMultiplicative
            (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom) =
        σ ^ (n * (c₁ - kv * c₂)) ∧
      TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
        (ClosedPointAction.baseIso.hom ≫ (t ≫ b.val.hom.hom ≫
          (loopTorusCocharacter c₁ c₂).hom.hom)) ⟨false⟩ = σ ^ (n * c₂) := by
  let h₁ := DiagonalizableGroup.schemeFunctor_obj ℂ
    (op (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))
  let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor ℂ
  let arrow := eqToHom h₁ ≫ b.val ≫ eqToHom h₁.symm
  let f : TauCeti.SplitTorus.characterGroup (ULift (Fin 1)) ⟶
      TauCeti.SplitTorus.characterGroup (ULift (Fin 1)) := (full.preimage arrow).unop
  have hf : DiagonalizableGroup.groupSchemeMap ℂ f = b.val := by
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom h₁)).mp
      ((cancel_mono (eqToHom h₁.symm)).mp (by simpa only [Category.assoc, arrow, f] using h))
  obtain ⟨n, hn⟩ := HodgeAtoms.Stack.rankOneCharacter_power f
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, zero_smul] at hn
    let L : (ULift (Fin 1) →₀ ℤ) →ₗ[ℤ] (ULift (Fin 1) →₀ ℤ) :=
      f.hom.hom.toAdditive.toIntLinearMap
    have hi : Function.Injective (L.baseChange ℚ) :=
      (HodgeAtoms.Stack.isogenyCoefficientRing_facts (k := ℂ) (r := 1) (s := 1) f
        (by rw [hf]; exact b.property)).1.injective
    have h0 : L (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) = 0 :=
      congrArg Multiplicative.toAdd hn
    have h1 : (1 : ℚ) ⊗ₜ[ℤ] (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ) :
        ULift (Fin 1) →₀ ℤ) = 0 := by
      apply hi
      rw [LinearMap.baseChange_tmul, h0, TensorProduct.tmul_zero, map_zero]
    let c : (ULift (Fin 1) →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply (⟨0⟩ : ULift (Fin 1))
    have h2 : (1 : ℚ) ⊗ₜ[ℤ] c (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) =
        (0 : ℚ ⊗[ℤ] ℤ) := by
      have h3 := congrArg (LinearMap.lTensor ℚ c) h1
      rwa [LinearMap.lTensor_tmul, map_zero] at h3
    have h4 := congrArg (TensorProduct.rid ℤ ℚ) h2
    rw [TensorProduct.rid_tmul, map_zero] at h4
    have h5 : c (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) = 1 :=
      Finsupp.single_eq_same
    rw [h5, one_smul] at h4
    exact one_ne_zero h4
  refine ⟨n, hn0, ?_⟩
  intro σ t hσ
  have hb : TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift (Fin 1))
      ((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ⟨0⟩ = σ ^ n := by
    have h := HodgeAtoms.Stack.rankOneTorus_coordinate_power f n hn
      (ClosedPointAction.baseIso.hom ≫ t)
    rw [hf, hσ] at h
    exact h
  have hmult1 : TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (((ClosedPointAction.baseIso.hom ≫ t) ≫ b.val.hom.hom) ≫
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))).hom.hom) = σ ^ n := by
    rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
      Finsupp.prod_single_index (zpow_zero _), hb, zpow_one]
  exact seidelEndCharacterPowers b kv c₁ c₂ n σ t hmult1

/-- The powers on the fibre and the base use precisely the pullback
of the standard character by the given isogeny. -/
theorem seidelEndIsogenyPowers
    (b : {b : T₁ ⟶ T₁ // TauCeti.GroupScheme.IsIsogeny b}) (kv c₁ c₂ : ℤ) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ)
    (t : 𝟙_ (Over S) ⟶ (T₁).X) :
    let n := χ (ULift.up 0)
    let σ := TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ t) ⟨0⟩
    ClosedPointAction.pointsEquiv (t ≫ b.val.hom.hom ≫
      (loopTorusCocharacter c₁ c₂).hom.hom ≫
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨true⟩ : ULift Bool) 1 +
          Finsupp.single (⟨false⟩ : ULift Bool) (-kv)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift (Fin 1))
        (AddMonoidHom.toMultiplicative
          (Finsupp.applyAddHom (⟨0⟩ : ULift (Fin 1))))).hom.hom ≫
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom) =
      σ ^ (n * (c₁ - kv * c₂)) ∧
    TauCeti.SplitTorus.schemePointsMulEquiv (sigma := ULift Bool)
      (ClosedPointAction.baseIso.hom ≫ (t ≫ b.val.hom.hom ≫
        (loopTorusCocharacter c₁ c₂).hom.hom)) ⟨false⟩ = σ ^ (n * c₂) := by
  intro n σ
  refine seidelEndCharacterPowers b kv c₁ c₂ n σ t ?_
  have hmap := congrArg (fun f => f.hom.hom) hχ
  change b.val.hom.hom ≫ _ = _ at hmap
  rw [Category.assoc, hmap,
    TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
  have h : χ = Finsupp.single (ULift.up (0 : Fin 1)) n := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j (ULift.up 0), Finsupp.single_eq_same]
  conv_lhs => rw [h, Finsupp.prod_single_index (by simp)]

end HodgeAtoms
