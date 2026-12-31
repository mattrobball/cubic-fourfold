module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.values
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_to_base
public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
attribute [local instance] degreeStableMapProperty_isClosed
set_option backward.isDefEq.respectTransparency false

theorem verticalDegreeBase (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (hG : ∀ Z : (Over SC)ᵒᵖ, IsGroupoid ((degreeStableMapProperty V n β).fullsubcategory.obj ⟨Z⟩))
    (hS : (degreeStableMapProperty V n β).fullsubcategory.IsStack (Scheme.fppfTopology.over SC))
    {N D' : StackOver SC} (k : StackOver.Hom N (stableMapDMRealization V n β))
    (p : StackOver.Hom (stableMapDMRealization V n β) D') {B : Scheme.{0}} (b₀ : B ⟶ SC)
    (bm : StackInGroupoids.Hom N.X (schemeStack B))
    (wb : bm.vcomp (schemeStackMap b₀) = N.toBase)
    (BB : StackOver B) (pp : St[N.X] ⟶ St[BB.X])
    (hf : bm = pp.vcomp BB.toBase) :
    (k.left.vcomp p.left).vcomp D'.toBase = N.toBase ∧
    let k' : St[N.X] ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory := k.left
    let p₁ : StackInGroupoids.Hom
      (StackOver.ofSlice (degreeStableMapProperty V n β).fullsubcategory hG hS).X D'.X := p.left
    (k' ≫ p₁ ≫ D'.toBase : St[N.X] ⟶ St[schemeStack SC]) =
      (pp ≫ BB.toBase) ≫ schemeStackMap b₀ := by
  constructor
  · change ((k.left ≫ p.left) ≫ D'.toOver.hom) = N.toOver.hom
    rw [Category.assoc, p.w, k.w]
  · dsimp only
    have hpw : p.left.vcomp D'.toBase = (stableMapDMRealization V n β).toBase := p.w
    have hkw : k.left.vcomp (stableMapDMRealization V n β).toBase = N.toBase := k.w
    exact (congrArg (fun a => k.left.vcomp a) hpw).trans
      (hkw.trans (wb.symm.trans (congrArg (fun t => t.vcomp (schemeStackMap b₀)) hf)))

end HodgeAtoms.Stack
