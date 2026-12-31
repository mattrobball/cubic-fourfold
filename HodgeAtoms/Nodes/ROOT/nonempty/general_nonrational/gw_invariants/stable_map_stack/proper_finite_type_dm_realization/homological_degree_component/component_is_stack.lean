module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The stable maps of a fixed homology class form an fppf stack. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack"]
theorem homologicalDegreeComponent_isStack (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    K.IsStack (Scheme.fppfTopology.over Base) := by
  intro F degree stable both K
  have hdeg := arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n
  let : both.IsClosedUnderMapObj := (hdeg.1 β).choose_spec.2.2
  let J := Scheme.fppfTopology.over Base
  let : stable.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
  have hS : stable.fullsubcategory.IsStack J := by
    have h : (stableMapSlicePseudofunctor Y.structureMap n).IsStack J :=
      stableMapSliceIsStack Y n
    rw [stableMapSlicePseudofunctor_eq] at h
    exact h
  let : degree.IsClosedUnderIsomorphisms := (hdeg.1 β).choose_spec.1
  have hiff (T) (x : F.obj T) :
      both.prop T x ↔ degree.prop T x ∧ stable.prop T x :=
    markedStableMapDegreeObjectProperty_prop_iff
  -- Forget only the degree condition. Full faithfulness gives descent of morphisms.
  let inc (T) : both.prop T ≤ stable.prop T := fun x hx => ((hiff T x).mp hx).2
  let incl : Pseudofunctor.StrongTrans K stable.fullsubcategory := by
    set_option backward.defeqAttrib.useBackward true in
    set_option backward.isDefEq.respectTransparency false in
    exact { app T := Cat.Hom.ofFunctor (ObjectProperty.ιOfLE (inc T))
            naturality _ := Iso.refl _ }
  let ff : ∀ T : CSch, (incl.app ⟨op T⟩).toFunctor.FullyFaithful :=
    fun T => ObjectProperty.fullyFaithfulιOfLE (inc ⟨op T⟩)
  refine { toIsPrestack := Pseudofunctor.isPrestack_source_of_fullyFaithful incl ff
           essSurj_of_sieve := ?_ }
  intro T R hR
  let g := fun i : R.arrows.category => i.obj.hom
  let G := stable.fullsubcategory
  have : (G.toDescentData g).EssSurj :=
    Pseudofunctor.IsStack.essSurj_of_sieve G R hR
  constructor
  intro D
  -- Descend the underlying stable maps and check degree on the original sieve.
  let D' := (incl.mapDescentData g).obj D
  let x : stable.Obj ⟨op T⟩ := (G.toDescentData g).objPreimage D'
  let e : (G.toDescentData g).obj x ≅ D' := (G.toDescentData g).objObjPreimageIso D'
  have surj : ∀ t : T.left, ∃ i : R.arrows.category, ∃ u, (g i).left u = t := by
    intro t
    obtain ⟨U, f, hf, u, hu⟩ := Scheme.exists_mem_range_of_mem_fppfTopology
      ((Scheme.fppfTopology.mem_over_iff _).mp hR) t
    let a : Over.mk (f ≫ T.hom) ⟶ T := Over.homMk f
    exact ⟨⟨Over.mk a, (Sieve.overEquiv_iff R f).mp hf⟩, u, hu⟩
  have hx : degree.prop ⟨op T⟩ x.obj := by
    apply ((hdeg.2.2 T x.obj).2.2.2.2.2 β R.arrows.category (fun i => i.obj.left) g surj).mpr
    intro i
    let E := (stable.prop ⟨op i.obj.left⟩).ι.mapIso (Pseudofunctor.DescentData.isoApp e i)
    exact (degree.prop _).prop_of_iso E.symm ((hiff _ _).mp (D.obj i).property).1
  -- Full faithfulness on descent data lifts the comparison isomorphism.
  let y : both.Obj ⟨op T⟩ := ⟨x.obj, (hiff _ _).mpr ⟨hx, x.property⟩⟩
  exact ⟨y, ⟨(incl.fullyFaithfulMapDescentData g ff).preimageIso
    ((incl.toDescentDataCompMapDescentDataIso g).app y ≪≫ e)⟩⟩

end HodgeAtoms.HilbertGraph
