module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {T : Scheme.{u}} {M N : T.Modules}
    (hM : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf M)
    (hN : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf N)
    (e : (normalChartEtaleModule T).obj M ≅ (normalChartEtaleModule T).obj N)

include hM hN e in
/-- Lift a specified comparison between étale realizations of bundles. -/
def normalChartEtaleLiftIso : M ≅ N := by
  classical
  let f := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hM hN).2 e.hom
  let g := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hN hM).2 e.inv
  refine ⟨f.choose, g.choose, ?_, ?_⟩
  · apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hM hM).1
    rw [CategoryTheory.Functor.map_comp, f.choose_spec, g.choose_spec, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hN hN).1
    rw [CategoryTheory.Functor.map_comp, g.choose_spec, f.choose_spec, e.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The lifted map realizes the given étale comparison exactly. -/
theorem normalChartEtaleLiftIso_hom :
    (normalChartEtaleModule T).map (normalChartEtaleLiftIso hM hN e).hom = e.hom :=
  ((normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hM hN).2 e.hom).choose_spec

/-- An étale comparison commuting with the transition arrows of two bundles
gives a commuting square for their lifted comparisons on schemes. -/
theorem normalChartEtaleLiftIso_natural {S : Scheme.{u}} (t : S ⟶ T)
    {M' N' : S.Modules}
    (hM' : SheafOfModules.isFiniteLocallyFree S.ringCatSheaf M')
    (hN' : SheafOfModules.isFiniteLocallyFree S.ringCatSheaf N')
    (hMt : SheafOfModules.isFiniteLocallyFree S.ringCatSheaf ((Scheme.Modules.pullback t).obj M))
    (e' : (normalChartEtaleModule S).obj M' ≅ (normalChartEtaleModule S).obj N')
    (a : (Scheme.Modules.pullback t).obj M ⟶ M')
    (b : (Scheme.Modules.pullback t).obj N ⟶ N')
    (h : (normalChartEtaleModule S).map a ≫ e'.hom =
      (normalChartEtaleModulePullbackComparison t).hom.app M ≫
      (Sheaf.modulePullback.{u+1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap t)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).map e.hom ≫
      (normalChartEtaleModulePullbackComparison t).inv.app N ≫
      (normalChartEtaleModule S).map b) :
    a ≫ (normalChartEtaleLiftIso hM' hN' e').hom =
      (Scheme.Modules.pullback t).map (normalChartEtaleLiftIso hM hN e).hom ≫ b := by
  apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S hMt hN').1
  rw [CategoryTheory.Functor.map_comp, normalChartEtaleLiftIso_hom, h, CategoryTheory.Functor.map_comp]
  have eq := (normalChartEtaleModulePullbackComparison t).hom.naturality
    (normalChartEtaleLiftIso hM hN e).hom
  rw [CategoryTheory.Functor.comp_map (Scheme.Modules.pullback t) (normalChartEtaleModule S),
    CategoryTheory.Functor.comp_map (normalChartEtaleModule T) _, normalChartEtaleLiftIso_hom] at eq
  rw [← Category.assoc, ← eq, Category.assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
