module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity_cycle_additivity

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Additivity of the first Chern class cap operation in the line bundle: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a field
`K`, `c₁(L ⊗ M) ∩ - = c₁(L) ∩ - + c₁(M) ∩ -` as operators
`CH_m(Y)_ℚ → CH_{m-1}(Y)_ℚ`, where `L ⊗ M` is the tensor product on the étale ringed site
transported back to `𝒪_Y`-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity"]
theorem firstChernChowOperation_tensor_additivity
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
      (m : ℤ),
      (let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
       let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
       let LM := fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
         (structureSheafCommRing Y.X.toSchPseudofunctor) (toCommY.obj L) (toCommY.obj M))
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := TauCeti.SheafOfModules.ringCatSheaf
             (structureSheafCommRing Y.X.toSchPseudofunctor))
           (toCommY.obj L) :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).hom L (hM := hL)
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := TauCeti.SheafOfModules.ringCatSheaf
             (structureSheafCommRing Y.X.toSchPseudofunctor))
           (toCommY.obj M) :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).hom M (hM := hM)
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).inv _
           (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
             (R := structureSheafCommRing Y.X.toSchPseudofunctor)
             (M := toCommY.obj L) (N := toCommY.obj M))
       firstChernChowOperation Y hY LM m = firstChernChowOperation Y hY L m + firstChernChowOperation Y hY M m) := by
  intro B Good Y hY L M hL hM m toCommY fromCommY LM
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj L) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).hom L (hM := hL)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj M) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).hom M (hM := hM)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing Y.X.toSchPseudofunctor)
        (M := toCommY.obj L) (N := toCommY.obj M))
  have hPre : ∀ w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m,
      firstChernOperationDMStacks Y hY LM m w =
        firstChernOperationDMStacks Y hY L m w + firstChernOperationDMStacks Y hY M m w := by
    intro w
    have h : firstChernOperationDMStacks Y hY LM m =
        firstChernOperationDMStacks Y hY L m + firstChernOperationDMStacks Y hY M m :=
      firstChernOperationDMStacks_tensor_additivity Y hY L M m
    rw [h]
    exact LinearMap.add_apply _ _ _
  have hChow : ∀ (N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
      (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m),
      firstChernChowOperation Y hY N m
          ((rationalChowQuotientComparison Y hY m).exists.choose
            (Submodule.Quotient.mk w)) =
        firstChernOperationDMStacks Y hY N m w := by
    intro N _ w
    unfold firstChernChowOperation
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  apply LinearMap.ext
  intro γ
  obtain ⟨q, rfl⟩ := EquivLike.surjective
    (rationalChowQuotientComparison Y hY m).exists.choose γ
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K Y hY m) q
  simp only [Submodule.mkQ_apply, LinearMap.add_apply]
  simp only [hChow]
  exact hPre w

end HodgeAtoms.Stack
