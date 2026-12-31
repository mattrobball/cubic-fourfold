module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

attribute [local instance] CategoryTheory.uliftCategory

theorem dual_restrict_app {P : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule P)
    {x y : P.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y)
    (z : Γ((M.pullback y).dual.obj, ⊤)) :
    ((stackFiniteLocallyFree_dual M).carrier.val.map a.op).hom z =
      (dualPullbackIsoOfIso a.base (M.pullback y) (M.pullback x)
        (stackFiniteLocallyFree_trans M a)).hom.app ⊤
          (a.base.pullbackSections (M.pullback y).dual.obj ⊤ z) := by
  rfl

theorem dual_chart_eval {P : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule P)
    (x : P.toSchPseudofunctor.CoGrothendieck)
    (z : Γ((M.pullback x).dual.obj, ⊤)) :
    (((stackFiniteLocallyFree_dual M).pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom z =
      Scheme.Hom.pullbackSections (𝟙 x.base) (M.pullback x).dual.obj ⊤ z := by
  let e := dualPullbackIsoOfIso (𝟙 x.base) (M.pullback x) (M.pullback x)
    (stackFiniteLocallyFree_trans M (𝟙 x))
  have hid : e.hom.app ⊤ (Scheme.Hom.pullbackSections (𝟙 x.base) (M.pullback x).dual.obj ⊤ z) = z :=
    (dual_restrict_app M (𝟙 x) z).symm.trans
      (ConcreteCategory.congr_hom ((stackFiniteLocallyFree_dual M).carrier.val.presheaf.map_id _) z)
  change e.inv.app ⊤ z = _
  exact (congrArg (e.inv.app ⊤) hid.symm).trans
    (congrArg (fun k => Scheme.Modules.Hom.app k ⊤
      (Scheme.Hom.pullbackSections (𝟙 x.base) (M.pullback x).dual.obj ⊤ z)) e.hom_inv_id)

theorem dual_chart_family {P : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule P)
    (A : SchemeChartEtaleObjectData P.toSchPseudofunctor)
    (z : M.carrier.val.obj (op (etaleElemToCoGroth A.object
      (Functor.elementsMk _ (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))))) :
    ∃ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier A.object),
      s.1 (Functor.elementsMk _ (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))) = z := by
  let j₀ := Functor.elementsMk A.object.V.obj (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))
  let F := etaleSectionsFunctor M.carrier A.object
  let i : ∀ j : A.object.V.obj.Elements, j₀ ⟶ j := fun j =>
    ⟨(A.chart.hom.hom.app j.1 j.2 : j.1.unop ⟶ A.U).op, by
      let f : j.1.unop ⟶ A.U := A.chart.hom.hom.app j.1 j.2
      have hn := congrArg (fun m => m (𝟙 A.U)) (A.chart.inv.hom.naturality f.op)
      have hid : A.chart.inv.hom.app j.1 (A.chart.hom.hom.app j.1 j.2) = j.2 :=
        congrArg (fun η => η.hom.app j.1 j.2) A.chart.hom_inv_id
      exact hn.symm.trans ((congrArg (A.chart.inv.hom.app j.1) (Category.comp_id f)).trans hid)⟩
  have uniq : ∀ {j} (g : j₀ ⟶ j), g = i j := by
    intro j g
    ext
    have hn := congrArg (fun m => m j₀.2) (A.chart.hom.hom.naturality g.hom)
    have hi : A.chart.hom.hom.app (op A.U) j₀.2 = 𝟙 A.U :=
      congrArg (fun η => η.hom.app (op A.U) (𝟙 A.U)) A.chart.inv_hom_id
    exact (Category.comp_id g.hom.unop).symm.trans
      ((congrArg (g.hom.unop ≫ ·) hi.symm).trans (hn.symm.trans
        (congrArg (A.chart.hom.hom.app j.1) g.map_val)))
  refine ⟨⟨fun j => F.map (i j) z, ?_⟩, ?_⟩
  · intro j k g
    exact ConcreteCategory.congr_hom ((F.map_comp (i j) g).symm.trans
      (congrArg F.map (uniq (i j ≫ g)))) z
  · exact ConcreteCategory.congr_hom ((congrArg F.map (uniq (𝟙 j₀)).symm).trans (F.map_id j₀)) z

end HodgeAtoms
