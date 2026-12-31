module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.def.chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.InvariantAffineOpen

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A function equal to one on the inner chart is nonvanishing at any
marked point over the inner stack. Its basic open contains the whole
inner chart and makes the function invertible. -/
theorem coneSpecialization_shrinkOpen {X F : StackInGroupoids.{0}}
    {w : StackInGroupoids.Hom F X} {Z U P : Scheme.{0}}
    {t : StackInGroupoids.Hom (schemeStack Z) F}
    {u : StackInGroupoids.Hom (schemeStack U) X}
    (i : U ⟶ P) (j : Z ⟶ U) (cart : IsTwoCartesian t (schemeStackMap j) w u)
    (η : StackPoints F) (x : U) (hx : StackPoints.ofScheme u x = stackPointsMap w η)
    (r : Γ(P, ⊤)) (hr : (j ≫ i).appTop r = 1) :
    i x ∈ P.basicOpen r ∧
    ∀ {U' P' : Scheme.{0}} [IsAffine P'] (h : U' ⟶ U) (f : P' ⟶ P),
      Set.range h = (U.basicOpen (i.appTop r) : Set U) →
      Set.range f = (P.basicOpen r : Set P) →
      Set.range j ⊆ Set.range h ∧ IsUnit (f.appTop r) := by
  have h := mem_range_stackPointsMap_of_isTwoCartesian cart η
    (StackPoints.ofScheme (𝟙 (schemeStack U).toSchPseudofunctor) x)
    (hx.symm.trans (stackPointsMap_ofScheme_id u x).symm)
  rw [range_stackPointsMap_schemeStackMap] at h
  obtain ⟨y,hy,he⟩ := h
  have eq : y = x := (isHomeomorph_stackPointsOfScheme_id U).injective he
  have sub : Set.range j ⊆ (i ⁻¹ᵁ P.basicOpen r : Set U) := by
    rintro _ ⟨z,rfl⟩
    change z ∈ (j ≫ i) ⁻¹ᵁ P.basicOpen r
    rw [Scheme.Hom.preimage_basicOpen_top,hr,Scheme.basicOpen_one]
    trivial
  refine ⟨sub (eq ▸ hy),?_⟩
  intro U' P' _ g f hg hf
  refine ⟨by rw [hg, ← i.preimage_basicOpen_top]; exact sub, ?_⟩
  apply Stacks.AlgebraicGeometry.isUnit_of_basicOpen_eq_top
  rw [← f.preimage_basicOpen_top]
  exact top_unique fun y _ => (show f y ∈ (P.basicOpen r : Set P) from by rw [← hf]; exact ⟨y,rfl⟩)
end HodgeAtoms.Stack
