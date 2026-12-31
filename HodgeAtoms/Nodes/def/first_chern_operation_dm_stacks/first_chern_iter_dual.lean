module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectnessAlongADenseSubsite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The first Chern iterates of the transported dual of an invertible sheaf on a
separated finite-type Deligne-Mumford stack are the signed first Chern iterates of
the sheaf: `c₁(L^∨)^e ∩ - = (-1)^e • (c₁(L)^e ∩ -)`, where `L^∨` is the internal-Hom
dual of `L` over the commutative structure sheaf, transported back to modules over
the ring-valued structure sheaf along `structureSheafComparison`. -/
@[blueprint "first_chern_iter_dual"]
theorem firstChernChowOperationIter_dual
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L] :
    let toComm := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Y.X).hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Y.X).inv
    let D := fromComm.obj (SheafOfModules.dual.{u + 1} (toComm.obj L))
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor)) (toComm.obj L) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom L
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor))
        (SheafOfModules.dual.{u + 1} (toComm.obj L)) :=
      SheafOfModules.IsInvertible.dual.{u + 1} _
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor) D :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
    ∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      firstChernChowOperationIter Y hY D e m γ =
        ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ := by
  have key : ∀ [TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
          (SheafOfModules.dual.{u + 1}
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y.X).hom).obj L)))],
      ∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      firstChernChowOperationIter Y hY
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
            (SheafOfModules.dual.{u + 1}
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison Y.X).hom).obj L))) e m γ =
        ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ := by
    let R := structureSheaf Y.X.toSchPseudofunctor
    let Rc := structureSheafCommRing Y.X.toSchPseudofunctor
    let e := structureSheafComparison Y.X
    let toComm := SheafOfModules.restrictScalars.{u + 1} e.hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1} e.inv
    let Lc := toComm.obj L
    let Dc := SheafOfModules.dual.{u + 1} Lc
    let D := fromComm.obj Dc
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf Rc) Lc :=
      isInvertible_restrictScalars_of_isIso e.hom L
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf Rc) Dc :=
      SheafOfModules.IsInvertible.dual.{u + 1} _
    haveI : TauCeti.SheafOfModules.IsInvertible (R := R) D :=
      isInvertible_restrictScalars_of_isIso e.inv _
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf Rc) (toComm.obj D) :=
      isInvertible_restrictScalars_of_isIso e.hom D
    have hstep : ∀ (t : ℤ) (x : rationalChowGroup Y.X t),
        firstChernChowOperation Y hY D t x =
          - firstChernChowOperation Y hY L t x := by
      intro t x
      let U : SheafOfModules.{u + 1} R := SheafOfModules.unit R
      let Uc : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf Rc) :=
        SheafOfModules.unit _
      let T : SheafOfModules.{u + 1} R :=
        fromComm.obj (TauCeti.SheafOfModules.tensorProduct Rc Lc (toComm.obj D))
      haveI : TauCeti.SheafOfModules.IsInvertible (R := R) T :=
        isInvertible_restrictScalars_of_isIso e.inv _
          (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
            (R := Rc) (M := Lc) (N := toComm.obj D))
      have hadd : firstChernChowOperation Y hY T t =
          firstChernChowOperation Y hY L t + firstChernChowOperation Y hY D t :=
        firstChernChowOperation_tensor_additivity Y hY L D t
      have hback : toComm.obj D ≅ Dc :=
        Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId e.hom e.inv e.hom_inv_id Dc
      haveI : CategoryTheory.IsIso ((CategoryTheory.ihom.ev Lc).app Uc) :=
        SheafOfModules.isIso_evaluation_dual_of_isInvertible Lc
      have htens : TauCeti.SheafOfModules.tensorProduct Rc Lc (toComm.obj D) ≅ Uc :=
        (TauCeti.SheafOfModules.tensorProductCongrRight Rc hback).trans
          ((TauCeti.SheafOfModules.tensorProductIso Rc Lc Dc).trans
            ((SheafOfModules.tensorUnderlyingIso Lc Dc).symm.trans
              (asIso ((CategoryTheory.ihom.ev Lc).app Uc))))
      have hunit : fromComm.obj Uc ≅ U :=
        Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso e.symm
      have eTU : T ≅ U := (fromComm.mapIso htens).trans hunit
      haveI : TauCeti.SheafOfModules.IsInvertible (R := R) U :=
        TauCeti.SheafOfModules.IsInvertible.of_iso (M := T) (N := U) eTU
      have hiso : firstChernChowOperation Y hY T t =
          firstChernChowOperation Y hY U t :=
        firstChernChowOperation_iso Y hY T U eTU t
      have hzero : firstChernChowOperation Y hY U t x = 0 :=
        firstChernChowOperation_unit_eq_zero Y hY t x
      have h1 := LinearMap.congr_fun hadd x
      have h2 := LinearMap.congr_fun hiso x
      rw [LinearMap.add_apply, h2, hzero] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Y.X a),
        ((hab ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a)) :
            rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) y =
          cast (congrArg (rationalChowGroup Y.X) hab) y := by
      intro a b hab y; cases hab; rfl
    have hzero_iter : ∀ (M : SheafOfModules.{u + 1} R)
        [TauCeti.SheafOfModules.IsInvertible (R := R) M] (t : ℤ)
        (x : rationalChowGroup Y.X t),
        firstChernChowOperationIter Y hY M 0 t x =
          cast (congrArg (rationalChowGroup Y.X) (show t = t - ((0 : ℕ) : ℤ) by simp)) x := by
      intro M _ t x
      simp only [firstChernChowOperationIter]
      exact hid _ _
    have hsucc_iter : ∀ (M : SheafOfModules.{u + 1} R)
        [TauCeti.SheafOfModules.IsInvertible (R := R) M] (k : ℕ) (t : ℤ)
        (x : rationalChowGroup Y.X t),
        firstChernChowOperationIter Y hY M (k + 1) t x =
          cast (congrArg (rationalChowGroup Y.X)
              (show t - (k : ℤ) - 1 = t - ((k + 1 : ℕ) : ℤ) by push_cast; omega))
            (firstChernChowOperation Y hY M (t - (k : ℤ))
              (firstChernChowOperationIter Y hY M k t x)) := by
      intro M _ k t x
      simp only [firstChernChowOperationIter, LinearMap.comp_apply]
      exact hid _ _
    have hcastsmul : ∀ {a b : ℤ} (h : a = b) (c : ℚ) (y : rationalChowGroup Y.X a),
        cast (congrArg (rationalChowGroup Y.X) h) (c • y) =
          c • cast (congrArg (rationalChowGroup Y.X) h) y := by
      intro a b h c y; cases h; rfl
    have hcastneg : ∀ {a b : ℤ} (h : a = b) (y : rationalChowGroup Y.X a),
        cast (congrArg (rationalChowGroup Y.X) h) (-y) =
          - cast (congrArg (rationalChowGroup Y.X) h) y := by
      intro a b h y; cases h; rfl
    intro _inst e m γ
    show firstChernChowOperationIter Y hY D e m γ =
      ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ
    induction e generalizing m γ with
    | zero =>
      rw [hzero_iter D m γ, hzero_iter L m γ]
      simp
    | succ k ih =>
      rw [hsucc_iter D k m γ, hsucc_iter L k m γ, ih m γ, map_smul,
        hstep (m - (k : ℤ)) (firstChernChowOperationIter Y hY L k m γ),
        hcastsmul, hcastneg]
      simp [pow_succ, smul_neg, neg_smul]
      · push_cast; omega
      · push_cast; omega
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).obj L) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom L
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      (SheafOfModules.dual.{u + 1}
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).obj L)) :=
    SheafOfModules.IsInvertible.dual.{u + 1} _
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
        (SheafOfModules.dual.{u + 1}
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj L))) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
  exact key

end HodgeAtoms.Stack
