module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_evaluation_ext_bijective

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- For a scheme `P`, a sheaf of `O_P`-modules `T` and `n : ℕ`, evaluation at a constant
unit `ρ` (a map from the constant abelian sheaf to the underlying abelian sheaf of `O_P`
sending `1` to the unit section) is injective on derived module maps `O_P ⟶ T[n]`: the map
sends `a` to `ρ`, then `a` on underlying abelian sheaves, then the identification of the
underlying abelian complex of `T[n]` with the shift by `n` of `T` in degree zero. -/
@[blueprint "projective_space_evaluation_derived_injective"]
theorem projectiveSpaceEvaluation_derived_injective {P : Scheme.{u}}
    (T : SheafOfModules.{u} P.ringCatSheaf) (n : ℕ)
    (ρ : (constantSheaf _ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (SheafOfModules.toSheaf P.ringCatSheaf).obj (SheafOfModules.unit P.ringCatSheaf))
    (hρ : ConcreteCategory.hom ((constantSheafAdj _ AddCommGrpCat.{u} isTerminalTop).homEquiv _ _ ρ)
        (ULift.up 1) = (1 : P.presheaf.obj (op ⊤))) :
    Function.Injective (fun a :
        (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) 0).obj
          (SheafOfModules.unit P.ringCatSheaf) ⟶
        (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) (-(n : ℤ))).obj T =>
      (DerivedCategory.singleFunctor _ 0).map ρ ≫
        ((SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategorySingleFunctor 0).inv.app
          (SheafOfModules.unit P.ringCatSheaf) ≫
        (SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategory.map a ≫
        ((SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategorySingleFunctor
          (-(n : ℤ))).hom.app T ≫
        ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app ((SheafOfModules.toSheaf P.ringCatSheaf).obj T)) := by
  let _ : HasExt.{u} (SheafOfModules.{u} P.ringCatSheaf) :=
    hasExt_of_enoughInjectives.{u} (SheafOfModules.{u} P.ringCatSheaf)
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  have hbij : Function.Bijective (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor F ρ T n) :=
    projectiveSpaceEvaluation_ext_bijective T n ρ hρ
  let eM := (DerivedCategory.singleFunctors (SheafOfModules.{u} P.ringCatSheaf)).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _)
  let eA := (DerivedCategory.singleFunctors
    (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _)
  -- the fixed map carrying the evaluator onto the `Ext` comparison of 22476
  let ψ := eA.hom.app (F.obj T) ≫ (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).inv.app T ≫
    F.mapDerivedCategory.map (eM.inv.app T) ≫
    (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _ ≫
    ((F.mapDerivedCategorySingleFunctor 0).hom.app T)⟦(n : ℤ)⟧'
  have key : ∀ a : (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) 0).obj
        (SheafOfModules.unit P.ringCatSheaf) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) (-(n : ℤ))).obj T,
      ((DerivedCategory.singleFunctor _ 0).map ρ ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
        F.mapDerivedCategory.map a ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        eA.inv.app (F.obj T)) ≫ ψ =
      (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor F ρ T n
        (Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T))).hom := by
    intro a
    rw [Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor_apply, Abelian.Ext.comp_hom,
      Abelian.Ext.mapExactFunctor_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp,
      Abelian.Ext.hom, Equiv.apply_symm_apply, ShiftedHom.map]
    simp only [ψ, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
      Functor.map_comp]
  intro a b hab
  have h := (key a).symm.trans ((congrArg (· ≫ ψ) hab).trans (key b))
  have hy : a ≫ eM.inv.app T = b ≫ eM.inv.app T :=
    Abelian.Ext.homEquiv.symm.injective (hbij.1 (Abelian.Ext.ext h))
  exact (cancel_mono (eM.inv.app T)).1 hy

end HodgeAtoms
