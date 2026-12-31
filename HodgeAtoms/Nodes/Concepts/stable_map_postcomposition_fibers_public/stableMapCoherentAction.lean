module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction

public noncomputable section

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


























/-- Coherent left action of `𝒢` on `stableMapSlicePseudofunctor sY n` by postcomposition,
obtained by restricting `markedMapCoherentAction` using `isStableMap_postcomp_iff`. -/
def stableMapCoherentAction (A : TargetPresheafAction sY 𝒢) (n : ℕ) :
    CoherentGroupPresheafAction 𝒢 (stableMapSlicePseudofunctor sY n) := by
  haveI := private_decl% (stableMapObjectProperty_isClosed sY n)
  exact restrictMarkedMapCoherentAction A n (stableMapObjectProperty sY n)
    (fun U g X hX => (isStableMap_postcomp_iff X.of.obj (A.act U g).hom (A.act_snd U g)).2 hX)




end ActionConstructions

end HodgeAtoms
