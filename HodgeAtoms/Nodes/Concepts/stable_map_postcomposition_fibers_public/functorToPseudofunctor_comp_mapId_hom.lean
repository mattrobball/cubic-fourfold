module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}





















theorem functorToPseudofunctor_comp_mapId_hom {D E : Type*} [Category D] [Category E]
    (G : D ⥤ E) (F : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}) (a : LocallyDiscrete D) :
    ((G.toPseudofunctor.comp F).mapId a).hom =
      eqToHom (congrArg F.map (congrArg Quiver.Hom.toLoc (G.map_id a.as))) ≫
        (F.mapId ⟨G.obj a.as⟩).hom := by
  change F.map₂ (eqToHom (congrArg Quiver.Hom.toLoc (G.map_id a.as))) ≫
      (F.mapId ⟨G.obj a.as⟩).hom = _
  rw [PrelaxFunctor.map₂_eqToHom]









end ActionConstructions

end HodgeAtoms
