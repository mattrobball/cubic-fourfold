module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusVectPullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs.api
import Oka.AlgebraicGeometry.Modules.CocycleTwist

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)

namespace HodgeAtoms

universe u

/-- A conormal base-change isomorphism satisfying `IsConormalBaseChange` agrees with the canonical
comparison induced by `pullbackSheafHom` on ideal sheaves. -/
theorem isConormalBaseChange_eq_lci
    {C P C' P' : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {i' : C' ⟶ P'} [IsClosedImmersion i'] {h : P' ⟶ P} {g' : C' ⟶ C}
    (sqi : IsPullback g' i' i h)
    {N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj}
    (hN : IsConormalBaseChange sqi.w N) :
    N.hom =
      (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app i.ker.sheaf ≫
        (pullback i').map
          (i.ker.pullbackSheafHom h ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sqi.flip).symm)) ≫
        i'.conormalObjIsoPullbackKer.inv := by
  obtain ⟨μ, hμ1, hμ2⟩ := isConormalBaseChange_clauses hN
  have heq : i.ker.comap h = i'.ker :=
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sqi.flip).symm
  let μ₀ : (pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf :=
    i.ker.pullbackSheafHom h ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf heq)
  have key : ∀ {I J : P'.IdealSheafData} (e : I = J),
      eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ J.sheafι = I.sheafι := by
    intro I J e
    subst e
    exact Category.id_comp I.sheafι
  have hμ₀1 : μ₀ ≫ i'.ker.sheafι =
      (pullback h).map i.ker.sheafι ≫ (pullbackObjUnitIso h).hom := by
    have h1 : (i.ker.pullbackSheafHom h ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf heq)) ≫
        i'.ker.sheafι =
        i.ker.pullbackSheafHom h ≫ (i.ker.comap h).sheafι :=
      (Category.assoc _ _ _).trans (congrArg (i.ker.pullbackSheafHom h ≫ ·) (key heq))
    exact h1.trans (Scheme.IdealSheafData.pullbackSheafHom_sheafι i.ker h)
  have hμeq : μ = μ₀ := by
    have hcomp : μ ≫ i'.ker.sheafι = μ₀ ≫ i'.ker.sheafι := hμ1.trans hμ₀1.symm
    apply Scheme.Modules.Hom.ext_apply
    intro U x
    apply i'.ker.sheafι_app_injective U
    have happ := congrArg (fun m : (pullback h).obj i.ker.sheaf ⟶ SheafOfModules.unit P'.ringCatSheaf =>
      (ConcreteCategory.hom (Scheme.Modules.Hom.app m U)) x) hcomp
    exact happ
  have hsq : (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app i.ker.sheaf =
      (pullbackComp g' i).hom.app i.ker.sheaf ≫
        (pullbackCongr sqi.w).hom.app i.ker.sheaf ≫
        (pullbackComp i' h).inv.app i.ker.sheaf := by
    simp [Stacks.AlgebraicGeometry.modulesPullbackSquareIso]
  rw [hμeq] at hμ2
  have hN' : N.hom =
      ((pullback g').map i.conormalObjIsoPullbackKer.hom ≫
        (pullbackComp g' i).hom.app i.ker.sheaf ≫
        (pullbackCongr sqi.w).hom.app i.ker.sheaf ≫
        (pullbackComp i' h).inv.app i.ker.sheaf ≫
        (pullback i').map μ₀) ≫ i'.conormalObjIsoPullbackKer.inv := by
    have h := congrArg (· ≫ i'.conormalObjIsoPullbackKer.inv) hμ2.symm
    have hL : (N.hom ≫ i'.conormalObjIsoPullbackKer.hom) ≫ i'.conormalObjIsoPullbackKer.inv =
        N.hom :=
      (Category.assoc _ _ _).trans
        ((congrArg (N.hom ≫ ·) i'.conormalObjIsoPullbackKer.hom_inv_id).trans (Category.comp_id _))
    exact hL.symm.trans h
  rw [hsq]
  refine hN'.trans ?_
  have e1 := Category.assoc ((pullback g').map i.conormalObjIsoPullbackKer.hom)
    ((pullbackComp g' i).hom.app i.ker.sheaf ≫ (pullbackCongr sqi.w).hom.app i.ker.sheaf ≫
      (pullbackComp i' h).inv.app i.ker.sheaf ≫ (pullback i').map μ₀)
    i'.conormalObjIsoPullbackKer.inv
  have e2 := congrArg ((pullback g').map i.conormalObjIsoPullbackKer.hom ≫ ·)
    (Category.assoc ((pullbackComp g' i).hom.app i.ker.sheaf)
      ((pullbackCongr sqi.w).hom.app i.ker.sheaf ≫ (pullbackComp i' h).inv.app i.ker.sheaf ≫
        (pullback i').map μ₀)
      i'.conormalObjIsoPullbackKer.inv)
  have e3 := congrArg (fun z => (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
      (pullbackComp g' i).hom.app i.ker.sheaf ≫ z)
    (Category.assoc ((pullbackCongr sqi.w).hom.app i.ker.sheaf)
      ((pullbackComp i' h).inv.app i.ker.sheaf ≫ (pullback i').map μ₀)
      i'.conormalObjIsoPullbackKer.inv)
  have e4 := congrArg (fun z => (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
      (pullbackComp g' i).hom.app i.ker.sheaf ≫ (pullbackCongr sqi.w).hom.app i.ker.sheaf ≫ z)
    (Category.assoc ((pullbackComp i' h).inv.app i.ker.sheaf)
      ((pullback i').map μ₀) i'.conormalObjIsoPullbackKer.inv)
  have e5 := (congrArg ((pullback g').map i.conormalObjIsoPullbackKer.hom ≫ ·)
    (Category.assoc ((pullbackComp g' i).hom.app i.ker.sheaf)
      ((pullbackCongr sqi.w).hom.app i.ker.sheaf ≫ (pullbackComp i' h).inv.app i.ker.sheaf)
      ((pullback i').map μ₀ ≫ i'.conormalObjIsoPullbackKer.inv))).symm
  have e6 := (congrArg (fun z => (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
      (pullbackComp g' i).hom.app i.ker.sheaf ≫ z)
    (Category.assoc ((pullbackCongr sqi.w).hom.app i.ker.sheaf)
      ((pullbackComp i' h).inv.app i.ker.sheaf)
      ((pullback i').map μ₀ ≫ i'.conormalObjIsoPullbackKer.inv))).symm
  exact e1.trans (e2.trans (e3.trans (e4.trans (e6.trans e5))))

end HodgeAtoms
