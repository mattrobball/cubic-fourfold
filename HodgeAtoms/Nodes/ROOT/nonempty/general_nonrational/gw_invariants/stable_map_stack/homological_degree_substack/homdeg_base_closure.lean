module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change_open

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The degree-β property is closed under map and isomorphisms, gives a groupoid, and its
intersection with stability is closed. -/
@[blueprint "homdeg_base_closure"]
theorem homdeg_base_closure
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    let stable := stableMapObjectProperty Y.structureMap n
    (∀ β, ∃ hPull : (degree β).IsClosedUnderMapObj,
      (degree β).IsClosedUnderIsomorphisms ∧
      (letI := hPull
       ∀ T, IsGroupoid ((degree β).fullsubcategory.obj T) ∧
         Nonempty (((degree β).ι.app T).toFunctor.FullyFaithful)) ∧
      (let stableDegree : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
       stableDegree.IsClosedUnderMapObj)) := by
  dsimp only
  intro β
  let D := markedMapDegreeObjectProperty Y.structureMap n β
  have hPull : D.IsClosedUnderMapObj := by
    constructor
    intro T T' M hM a
    have h : markedMapDescendedDegreeOpen Y.structureMap n T.as.unop M β = ⊤ := hM
    refine (homdeg_base_loci_base_change_open Y n T.as.unop M T'.as.unop a.as.unop β).trans ?_
    rw [h, Scheme.Hom.preimage_top]
  refine ⟨hPull, ?_, ?_, ?_⟩
  · constructor
    intro T
    constructor
    intro M N e hM
    have h : markedMapDescendedDegreeOpen Y.structureMap n T.as.unop M β = ⊤ := hM
    exact (homdeg_base_loci_iso Y.structureMap n T.as.unop M N ⟨e⟩ β).symm.trans h
  · intro T
    let : IsGroupoid ((markedMapSlicePseudofunctor Y.structureMap n).obj T) :=
      inferInstanceAs (IsGroupoid (MarkedMapObject Y.structureMap T.as.unop.hom n))
    exact ⟨inferInstanceAs (IsGroupoid (D.prop T).FullSubcategory), ⟨(D.prop T).fullyFaithfulι⟩⟩
  · constructor
    intro T T' M hM a
    obtain ⟨hD, hStable⟩ := markedStableMapDegreeObjectProperty_prop_iff.mp hM
    have := stableMapObjectProperty_isClosed Y.structureMap n
    exact markedStableMapDegreeObjectProperty_prop_iff.mpr
      ⟨D.map_obj hD a, (stableMapObjectProperty Y.structureMap n).map_obj hStable a⟩

end HodgeAtoms.Stack
