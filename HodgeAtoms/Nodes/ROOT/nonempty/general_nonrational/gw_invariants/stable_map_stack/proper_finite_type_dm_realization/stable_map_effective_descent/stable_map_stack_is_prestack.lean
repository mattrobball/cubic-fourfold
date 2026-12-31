module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms.HilbertGraph

/-- For any morphism of schemes `sY : Y ⟶ S`, isomorphisms of stable maps to `Y` over schemes
over `S` descend uniquely along fppf covers. -/
@[blueprint "stable_map_stack_is_prestack"]
theorem stableMapSliceIsPrestack {Y S : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    let F := HodgeAtoms.Stack.stableMapSlicePseudofunctor sY n
    let J := Scheme.fppfTopology.over S
    F.IsPrestack J := by
  haveI : (stableMapObjectProperty sY n).IsClosedUnderMapObj :=
    stableMapObjectProperty_isClosed sY n
  have hfull : (stableMapObjectProperty sY n).fullsubcategory.IsPrestack
      (Scheme.fppfTopology.over S) := by
    constructor
    intro U M N
    rw [isSheaf_iff_isSheaf_of_type]
    have hmarked := (markedMapSlicePseudofunctor_isPrestack sY n).isSheaf M.obj N.obj
    rw [isSheaf_iff_isSheaf_of_type] at hmarked
    let e : (stableMapObjectProperty sY n).fullsubcategory.presheafHom M N ≅
        (markedMapSlicePseudofunctor sY n).presheafHom M.obj N.obj :=
      NatIso.ofComponents (fun T => Equiv.toIso
        { toFun := fun φ => φ.hom
          invFun := fun ψ => ObjectProperty.homMk ψ
          left_inv := fun φ => rfl
          right_inv := fun ψ => rfl }) (by
        intro T₁ T₂ p
        ext φ
        rfl)
    exact Presieve.isSheaf_iso _ e.symm hmarked
  show (stableMapSlicePseudofunctor sY n).IsPrestack (Scheme.fppfTopology.over S)
  rw [stableMapSlicePseudofunctor_eq sY n]
  exact hfull

end HodgeAtoms.HilbertGraph
