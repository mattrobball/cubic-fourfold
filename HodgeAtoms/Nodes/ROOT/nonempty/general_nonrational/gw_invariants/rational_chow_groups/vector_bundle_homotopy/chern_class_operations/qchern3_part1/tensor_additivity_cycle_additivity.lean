module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity_generator_additivity
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Additivity of the cycle-level first Chern cap operation in the line bundle: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a field
`K`, `c₁(L ⊗ M) ∩ - = c₁(L) ∩ - + c₁(M) ∩ -` as operators
`Z_m(Y)_ℚ → CH_{m-1}(Y)_ℚ`, where `L ⊗ M` is the tensor product on the étale ringed site
transported back to `𝒪_Y`-modules. -/
@[blueprint "tensor_additivity_cycle_additivity"]
theorem firstChernOperationDMStacks_tensor_additivity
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
       firstChernOperationDMStacks Y hY LM m = firstChernOperationDMStacks Y hY L m + firstChernOperationDMStacks Y hY M m) := by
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
  have hgen : ∀ w : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m},
      firstChernCapGenerator Y hY LM w.1 m =
        firstChernCapGenerator Y hY L w.1 m + firstChernCapGenerator Y hY M w.1 m :=
    fun w => firstChernCapGenerator_tensor_additivity Y hY L M m w.1 w.2
  unfold firstChernOperationDMStacks
  apply LinearMap.ext
  intro l
  simp only [LinearMap.add_apply, Finsupp.linearCombination_apply]
  simp [hgen, smul_add]

end HodgeAtoms.Stack
