module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.stable_map_product
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {Z : StackOver B₀} (hZ : IsSeparatedDMFiniteType Z)
    (f g : M(Y,n,β).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)

include hZ

/-- Maps from a stable-map stack to a separated finite-type Deligne–Mumford stack are isomorphic if their values are isomorphic on every test family. -/
theorem qrrStablePointIso 
    (point : ∀ T : Scheme.{0}, ∀ x : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((f.app ⟨op T⟩).toFunctor.obj x ≅ (g.app ⟨op T⟩).toFunctor.obj x)) :
    Nonempty (f ≅ g) := by
  let p := M(Y,n,β).toBase
  let m := 𝟙 M(Y,n,β).X.toSchPseudofunctor
  have unit : ∃ e : (m ≫ p : M(Y,n,β).X.toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor) ≅
      p ≫ schemeStackMap (𝟙 B₀), IsTwoCartesianWithCell p (schemeStackMap (𝟙 B₀)) m p e := by
    rw [Stack.schemeStackMap_id_eq]
    exact ⟨_, isTwoCartesianWithCell_identity p⟩
  obtain ⟨e,sq⟩ := unit
  apply iso_of_pointwise_on_stableMap_product Y n β (Z := Z) hZ.1 hZ.2.1
    (Over.mk (𝟙 B₀)) m p e sq f g
  intro x
  obtain ⟨i⟩ := point x.base x.fiber
  exact ⟨(Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor x.base).mapIso i, rfl⟩

/-- It suffices to compare the values of two morphisms from the stable-map stack on objects of the degree subcategory over complex schemes. -/
theorem qrrStableSliceIso 
    (point : letI := degreeStableMapProperty_isClosed Y n β
      ∀ T : Over B₀, ∀ ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩,
      let x := SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) T.hom ξ
      Nonempty ((f.app ⟨op T.left⟩).toFunctor.obj x ≅ (g.app ⟨op T.left⟩).toFunctor.obj x)) :
    Nonempty (f ≅ g) := by
  have := degreeStableMapProperty_isClosed Y n β
  apply qrrStablePointIso hZ f g
  intro T x
  obtain ⟨s,ξ,h⟩ := exists_inclFibre_obj_eq (F := (degreeStableMapProperty Y n β).fullsubcategory) x
  subst x
  exact point (Over.mk s) ξ

end HodgeAtoms
