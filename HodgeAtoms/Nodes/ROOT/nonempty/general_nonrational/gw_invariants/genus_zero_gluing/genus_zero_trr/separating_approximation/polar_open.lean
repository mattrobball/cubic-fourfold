module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.common_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open HodgeAtoms.HilbertGraph
local notation "CSch" => Over S₀

/-- In a stable family the degree open gives an object of the degree substack, and every arrow from an object of that degree factors on bases through the open. -/
theorem polarDegreeOpen (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (z : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap n)) (hs : PrestableMap.IsStableMap z.fiber.of.obj) :
    letI := degreeStableMapProperty_isClosed Y n β
    let K := (degreeStableMapProperty Y n β).fullsubcategory
    let i := Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι
    ∃ (y : K.CoGrothendieck) (g : i.obj y ⟶ z), Mono g.base.left ∧
      ∀ (x : K.CoGrothendieck) (f : i.obj x ⟶ z), ∃ l : x.base ⟶ y.base, l ≫ g.base = f.base := by
  intro K i
  let F := markedMapSlicePseudofunctor Y.structureMap n
  let U := markedMapDescendedDegreeOpen Y.structureMap n z.base z.fiber β
  let T := Over.mk (U.ι ≫ z.base.hom)
  let j : T ⟶ z.base := Over.homMk U.ι rfl
  let v := (F.map j.op.toLoc).toFunctor.obj z.fiber
  obtain ⟨hres, -, -, -, hbc, -⟩ :=
    (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.2 z.base z.fiber
  have hv : (degreeStableMapProperty Y n β).prop ⟨op T⟩ v := by
    refine markedStableMapDegreeObjectProperty_prop_iff.mpr ⟨(hres β).2.2, ?_⟩
    let st := stableMapObjectProperty Y.structureMap n
    have : st.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
    exact ((st.fullsubcategory.map j.op.toLoc).toFunctor.obj
      ⟨z.fiber, stableMapObjectProperty_prop_iff.mpr hs⟩).property
  let y : K.CoGrothendieck := ⟨T,⟨v,hv⟩⟩
  let g : i.obj y ⟶ z := ⟨j,𝟙 _⟩
  have : AlgebraicGeometry.IsOpenImmersion U.ι := (hres β).1
  refine ⟨y,g, inferInstanceAs (Mono U.ι), ?_⟩
  intro x f
  let deg := markedMapDegreeObjectProperty Y.structureMap n β
  have hi : (deg.prop ⟨op x.base⟩).IsClosedUnderIsomorphisms :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β).choose_spec.1.isClosedUnderIsomorphisms _
  have hx : deg.prop ⟨op x.base⟩ (i.obj x).fiber :=
    (markedStableMapDegreeObjectProperty_prop_iff.mp x.fiber.property).1
  let iso {v w : MarkedMapObject Y.structureMap x.base.hom n} (k : v ⟶ w) : v ≅ w :=
    ⟨k, Groupoid.inv k, Groupoid.comp_inv k, Groupoid.inv_comp k⟩
  have e : (i.obj x).fiber ≅ (F.map f.base.op.toLoc).toFunctor.obj z.fiber := iso f.fiber
  have h := ObjectProperty.IsClosedUnderIsomorphisms.of_iso e hx
  exact ((hbc x.base f.base).2 β).mp h |>.exists

end HodgeAtoms.Stack
