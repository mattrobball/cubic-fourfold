module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k}

/-- Gluing prescribed representatives of both pieces gives back the original map up to isomorphism. -/
theorem exists_cut_of_family_values {δ₁ δ₂ : H₂(Y)} {W : Scheme.{0}} {r : W ⟶ S₀}
    {x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁)}
    {y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂)}
    (d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op W⟩) {P₁ : Fam(Y,n₁)} {P₂ : Fam(Y,n₂)}
    (gl : OneNodeGlued i₁ i₂ e P₁ P₂ ((stableMapFamily Y k β).obj at(W,d)))
    (hβ : δ₁ + δ₂ = β)
    (f₁ : (stableMapFamily Y n₁ δ₁).obj at(W,val(x.left,W,idt(W,r))) ⟶ P₁)
    (f₂ : (stableMapFamily Y n₂ δ₂).obj at(W,val(y.left,W,idt(W,r))) ⟶ P₂)
    (hf₁ : f₁.base.left = eqToHom (stableMapFamily_base at(W,val(x.left,W,idt(W,r)))) ≫
      eqToHom (stableMapFamily_base at(W,d)).symm ≫ gl.baseLeft.inv.left)
    (hf₂ : f₂.base.left = eqToHom (stableMapFamily_base at(W,val(y.left,W,idt(W,r)))) ≫
      eqToHom (stableMapFamily_base at(W,d)).symm ≫ gl.baseRight.inv.left) :
    ∃ (g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)),
      Nonempty (OneNodeCutGluing Y i₁ i₂ e x y g) ∧ Nonempty (val(g.left,W,idt(W,r)) ≅ d) := by
  let D := (stableMapFamily Y k β).obj at(W,d)
  have w := congrArg (· ≫ D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom) gl.isPushout.w
  simp only [Category.assoc] at w
  rw [gl.left_map, gl.right_map] at w
  -- the two pieces have the same value at the node over all schemes over `W`
  obtain ⟨g, ⟨G⟩⟩ := exists_oneNodeCutGluing Y δ₁ δ₂ β hβ i₁ i₂ e x y (fun T q => by
    obtain ⟨⟨q⟩⟩ := q
    have a₁ := pt_schemeStack_hom_eq (Z := (schemePower Y.over n₁).left)
      (x.left ≫ (evaluationProductMorphism Y n₁ δ₁).left) q
    have a₂ := pt_schemeStack_hom_eq (Z := (schemePower Y.over n₂).left)
      (y.left ≫ (evaluationProductMorphism Y n₂ δ₂).left) q
    have b₁ := stableMapEvaluation_coordinate Y n₁ δ₁ W val(x.left,W,idt(W,r)) i₁
    have b₂ := stableMapEvaluation_coordinate Y n₂ δ₂ W val(y.left,W,idt(W,r)) i₂
    have c₁ := (stableMap_value_of_family _ f₁ _ hf₁ i₁).2
    have c₂ := (stableMap_value_of_family _ f₂ _ hf₂ i₂).2
    refine (congrArg (· ≫ _) a₁).trans (Eq.trans ?_ (congrArg (· ≫ _) a₂).symm)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (q ≫ ·) (b₁.trans (Eq.trans ?_ b₂.symm))
    refine ((Category.assoc _ _ _).symm.trans c₁).trans (Eq.trans ?_ (c₂.symm.trans (Category.assoc _ _ _)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans (Category.assoc _ _ _).symm))
  obtain ⟨θ, _⟩ := G.exists_iso_of_glued d gl f₁ f₂ hf₁ hf₂
  exact ⟨g, ⟨G⟩, ⟨θ⟩⟩

end HodgeAtoms
