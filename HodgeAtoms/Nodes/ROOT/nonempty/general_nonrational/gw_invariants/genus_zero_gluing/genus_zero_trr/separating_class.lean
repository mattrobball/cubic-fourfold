module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_split

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)

/-- **The class of a glued family.** A family of stable maps glued from two pieces has the sum of their classes. -/
theorem OneNodeGlued.class_add {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {P : Fam(Y,n₁)} {Q : Fam(Y,n₂)} {D : Fam(Y,k)}
    (g : OneNodeGlued i₁ i₂ e P Q D) [Nonempty D.base.left]
    (hP : (degreeStableMapProperty Y n₁ β₁).prop ⟨op P.base⟩ P.fiber)
    (hQ : (degreeStableMapProperty Y n₂ β₂).prop ⟨op Q.base⟩ Q.fiber)
    (hD : (degreeStableMapProperty Y k β).prop ⟨op D.base⟩ D.fiber) : β₁ + β₂ = β := by
  have w := congrArg (· ≫ D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom) g.isPushout.w
  simp only [Category.assoc] at w
  rw [g.left_map, g.right_map] at w
  obtain ⟨ξ, g₀, hξ, c₁, c₂⟩ :=
    oneNodeGlued_exists Y β₁ β₂ i₁ i₂ e P Q D.base g.baseLeft g.baseRight hP hQ w
  obtain ⟨f, -, -⟩ := g.arrow g₀ (𝟙 P) (𝟙 Q) (𝟙 D.base)
    ((Category.comp_id _).trans (c₁.symm.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (c₂.symm.trans (Category.id_comp _).symm))
  exact (degree_eq_of_family_hom f hD hξ).symm

end HodgeAtoms
