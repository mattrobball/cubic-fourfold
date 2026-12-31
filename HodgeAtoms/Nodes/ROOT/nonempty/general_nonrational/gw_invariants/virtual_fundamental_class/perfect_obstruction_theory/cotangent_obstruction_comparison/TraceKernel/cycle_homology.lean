module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection

public section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- If a map of complexes takes a cycle to the image of a section under a
quasi-isomorphism from a single, the induced derived map to that single
evaluates to the specified section on the homology class of the cycle. -/
theorem traceKernel_cycle_homology
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} R)]
    {K L : CochainComplex (SheafOfModules.{w} R) ℤ} (n : ℤ)
    (hK : (DerivedCategory.Q.obj K).IsLE n)
    (f : K ⟶ L) {N : SheafOfModules.{w} R}
    (i : (CochainComplex.singleFunctor _ n).obj N ⟶ L)
    [IsIso (DerivedCategory.Q.map i)] (U : Cᵒᵖ)
    (z : (K.cycles n).val.obj U) (s : N.val.obj U)
    (hz : (K.iCycles n ≫ f.f n).val.app U z =
      ((singleObjXSelf (ComplexShape.up ℤ) n N).inv ≫ i.f n).val.app U s) :
    (K.homologyπ n ≫ (DerivedCategory.homologyFunctorFactors _ n).inv.app K ≫
      homologyToSingleAddEquiv _ n hK N
        (DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map i))).val.app U z = s := by
  let S := (CochainComplex.singleFunctor (SheafOfModules.{w} R) n).obj N
  let a := singleObjCyclesSelfIso (ComplexShape.up ℤ) n N
  let b := singleObjHomologySelfIso (ComplexShape.up ℤ) n N
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} R) n
  let e := DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} R) n
  have hc : (cyclesMap f n).val.app U z = (a.inv ≫ cyclesMap i n).val.app U s := by
    apply Stacks.SheafOfModules.injective_app_of_mono (L.iCycles n) U
    change (cyclesMap f n ≫ L.iCycles n).val.app U z =
      ((a.inv ≫ cyclesMap i n) ≫ L.iCycles n).val.app U s
    rw [cyclesMap_i, Category.assoc, cyclesMap_i, ← Category.assoc,
      singleObjCyclesSelfIso_inv_iCycles]
    exact hz
  have nat {D : CochainComplex (SheafOfModules.{w} R) ℤ} (u : D ⟶ L) :
      e.inv.app D ≫ H.map (DerivedCategory.Q.map u) = homologyMap u n ≫ e.inv.app L :=
    (e.inv.naturality u).symm
  let j := b.inv ≫ e.inv.app S ≫ H.map (DerivedCategory.Q.map i)
  apply Stacks.SheafOfModules.injective_app_of_mono j U
  rw [homologyToSingleAddEquiv_apply, Stacks.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  change ((K.homologyπ n ≫ e.inv.app K ≫ H.map (DerivedCategory.Q.map f ≫
    inv (DerivedCategory.Q.map i)) ≫ e.hom.app S ≫ b.hom) ≫ j).val.app U z = j.val.app U s
  dsimp only [j]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_app_assoc,
    ← H.map_comp, IsIso.inv_hom_id, Category.comp_id]
  rw [nat f, nat i, ← Category.assoc, homologyπ_naturality, Category.assoc]
  have hb : b.inv ≫ homologyMap i n = a.inv ≫ cyclesMap i n ≫ L.homologyπ n := by
    dsimp only [a, b]
    rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality]
  rw [← Category.assoc b.inv, hb, Category.assoc, Category.assoc]
  exact congrArg (fun x => (L.homologyπ n ≫ e.inv.app L).val.app U x) hc

end HodgeAtoms.Stack
