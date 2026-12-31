module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.invertible_tensor_dual_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne--Mumford stack `X`, an effective Cartier divisor `D`, and invertible sheaves
`P` and `L` on the structure sheaf of `X`, the ideal sheaf of `D` is the dual twist
`P ⊗ L∨` precisely when `L` is the restriction of scalars of `P ⊗ O_X(D)` on the underlying
ring sheaf. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_twist_of_dual"]
theorem forgettingCartier_twist_of_dual
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX)
    (P L : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj P)]
    [TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj L)]
    (e : D.ideal ≅ TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj P)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj L).dual) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    Nonempty (L ≅ fromComm.obj (TauCeti.SheafOfModules.tensorProduct R
      (toComm.obj P)
      (toComm.obj (fromComm.obj (StackEffectiveCartierDivisor.lineBundle hX D))))) := by
  dsimp only
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S0 := ringCatSheaf R
  let S1 := structureSheaf X.toSchPseudofunctor
  let φ := structureSheafComparison X
  let toComm : SheafOfModules.{u + 1} S1 ⥤ SheafOfModules.{u + 1} S0 :=
    SheafOfModules.restrictScalars.{u + 1} φ.hom
  let fromComm : SheafOfModules.{u + 1} S0 ⥤ SheafOfModules.{u + 1} S1 :=
    SheafOfModules.restrictScalars.{u + 1} φ.inv
  let A := toComm.obj P
  let B := toComm.obj L
  let K := StackEffectiveCartierDivisor.lineBundle hX D
  obtain ⟨hN⟩ := invertible_tensor_dual_cancel hX A B
  have hdual : D.ideal.dual ≅ (TauCeti.SheafOfModules.tensorProduct R A B.dual).dual :=
    SheafOfModules.dualIso.{u + 1} e
  have hK : D.ideal.dual ≅ K := Iso.refl _
  have hB : B ≅ TauCeti.SheafOfModules.tensorProduct R A K :=
    hN ≪≫ TauCeti.SheafOfModules.tensorProductCongrRight R (M := A) (hdual.symm ≪≫ hK)
  have hcomp1 : toComm ⋙ fromComm = 𝟭 (SheafOfModules.{u + 1} S1) := by
    rw [Stacks.SheafOfModules.restrictScalars_comp φ.inv φ.hom, φ.inv_hom_id]
    exact Stacks.SheafOfModules.restrictScalars_id.{u + 1, u + 1, u + 1, u + 1} S1
  have hcomp2 : fromComm ⋙ toComm = 𝟭 (SheafOfModules.{u + 1} S0) := by
    rw [Stacks.SheafOfModules.restrictScalars_comp φ.hom φ.inv, φ.hom_inv_id]
    exact Stacks.SheafOfModules.restrictScalars_id.{u + 1, u + 1, u + 1, u + 1} S0
  have hcancelL : fromComm.obj (toComm.obj L) ≅ L :=
    eqToIso (congrArg
      (fun F : SheafOfModules.{u + 1} S1 ⥤ SheafOfModules.{u + 1} S1 => F.obj L) hcomp1)
  have hcancelK : toComm.obj (fromComm.obj K) ≅ K :=
    eqToIso (congrArg
      (fun F : SheafOfModules.{u + 1} S0 ⥤ SheafOfModules.{u + 1} S0 => F.obj K) hcomp2)
  exact ⟨hcancelL.symm ≪≫ fromComm.mapIso hB ≪≫ fromComm.mapIso
    (TauCeti.SheafOfModules.tensorProductCongrRight R (M := A) hcancelK.symm)⟩

end HodgeAtoms.Stack
