module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A total arrow with nonempty source detects equality of the fixed degrees. -/
theorem stableMapDegree_of_arrow (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (P : (markedMapSlicePseudofunctor X.structureMap n).ObjectProperty) [P.IsClosedUnderMapObj]
    {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) (s : x.base.left)
    {β γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)}
    (hx : (degreeStableMapProperty X n β).prop ⟨op x.base⟩ x.fiber.obj)
    (hy : (degreeStableMapProperty X n γ).prop ⟨op y.base⟩ y.fiber.obj) : β = γ := by
  let F := markedMapSlicePseudofunctor X.structureMap n
  let z := (F.map f.base.op.toLoc).toFunctor.obj y.fiber.obj
  have e : x.fiber.obj ≅ z := Core.isoMk f.fiber.hom.iso
  have H := homdeg_base_loci.{0} X n x.base x.fiber.obj
  have K := homdeg_base_loci.{0} X n y.base y.fiber.obj
  let D := markedMapDescendedDegreeOpen X.structureMap n
  have hb : D x.base x.fiber.obj β = ⊤ := degreeStableMapProperty_degree hx
  have hg : D y.base y.fiber.obj γ = ⊤ := degreeStableMapProperty_degree hy
  have hg' : D x.base x.fiber.obj γ = ⊤ := by
    refine (H.2.2.2.1 z ⟨e⟩ γ).trans ?_
    refine ((K.2.2.2.2.1 x.base f.base).1 γ).1.trans ?_
    change f.base.left ⁻¹ᵁ D y.base y.fiber.obj γ = ⊤
    rw [hg, Scheme.Hom.preimage_top]
  by_contra hne
  refine (Set.disjoint_left.mp (H.2.1 hne)) (show s ∈ D x.base x.fiber.obj β from ?_) ?_
  · change s ∈ D x.base x.fiber.obj β
    rw [hb]
    trivial
  · change s ∈ D x.base x.fiber.obj γ
    rw [hg']
    trivial

end HodgeAtoms.Stack
