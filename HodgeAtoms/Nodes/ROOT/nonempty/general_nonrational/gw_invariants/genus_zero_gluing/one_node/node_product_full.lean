module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f (LocallyDiscrete.mk (op T)))
local notation "cg(" S "," x ")" => CoGrothendieck.mk S x

theorem oneNodeProduct_full (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    {S : Scheme.{0}} (x y : D.X.toSchPseudofunctor.obj ⟨op S⟩)
    (b : fib[γ.left.vcomp μ.b,S].obj x ⟶ fib[γ.left.vcomp μ.b,S].obj y)
    (base : fib[D.toBase,S].obj x ⟶ fib[D.toBase,S].obj y)
    (pieces :
    ∃ (l : fib[a₁.left.vcomp μ₁.b,S].obj x ⟶ fib[a₁.left.vcomp μ₁.b,S].obj y)
      (r : fib[a₂.left.vcomp μ₂.b,S].obj x ⟶ fib[a₂.left.vcomp μ₂.b,S].obj y),
      (H.glue cg(S,x)).left.left.hom ≫ (familyHom b).left.hom =
        (familyHom l).left.hom ≫ (H.glue cg(S,y)).left.left.hom ∧
      (H.glue cg(S,x)).right.left.hom ≫ (familyHom b).left.hom =
        (familyHom r).left.hom ≫ (H.glue cg(S,y)).right.left.hom) :
    ∃ f : x ⟶ y, fib[γ.left.vcomp μ.b,S].map f = b := by
  obtain ⟨l, r, hl, hr⟩ := pieces
  have key {n : ℕ} {β' : H₂(Y)} {V : PrestableTheory Y n β'} (m : V.CurveModel)
      (a : StackOver.Hom D V.base)
      (v : fib[a.left.vcomp m.b,S].obj x ⟶ fib[a.left.vcomp m.b,S].obj y) :
      ∃ f : fib[a.left,S].obj x ⟶ fib[a.left,S].obj y, fib[m.b,S].map f = v := by
    have hb : fib[a.left.vcomp V.base.toBase,S].obj x ⟶ fib[a.left.vcomp V.base.toBase,S].obj y := by
      rw [show a.left.vcomp V.base.toBase = D.toBase from Over.w a]
      exact base
    let E := fib[m.b,S].prod' fib[V.base.toBase,S]
    have : E.IsEquivalence := m.base_equiv ⟨op S⟩
    obtain ⟨f, hf⟩ := E.map_surjective (X := fib[a.left,S].obj x) (Y := fib[a.left,S].obj y) (v, hb)
    exact ⟨f, congrArg Prod.fst hf⟩
  obtain ⟨u, hu⟩ := key μ₁ a₁ l
  obtain ⟨v, hv⟩ := key μ₂ a₂ r
  obtain ⟨cell, hc⟩ := cart.exists_lift_isEquivalence
  let L := (TauCeti.Stack.twoFiberProduct.lift.{1,0} T₁.base.toBase T₂.base.toBase
    a₁.left a₂.left cell).app ⟨op S⟩
  have : L.toFunctor.IsEquivalence := hc (op S)
  let w : L.toFunctor.obj x ⟶ L.toFunctor.obj y := ⟨u, v, by
    let r₁ : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) := fib[a₁.left.vcomp T₁.base.toBase,S].obj x
    let r₂ : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) := fib[a₂.left.vcomp T₂.base.toBase,S].obj y
    exact Subsingleton.elim (α := r₁.down ⟶ r₂.down) _ _⟩
  obtain ⟨f, hf⟩ := L.toFunctor.map_surjective (X := x) (Y := y) w
  have fl : fib[a₁.left.vcomp μ₁.b,S].map f = l :=
    (congrArg fib[μ₁.b,S].map (show fib[a₁.left,S].map f = u from congrArg CategoricalPullback.Hom.fst hf)).trans hu
  have fr : fib[a₂.left.vcomp μ₂.b,S].map f = r :=
    (congrArg fib[μ₂.b,S].map (show fib[a₂.left,S].map f = v from congrArg CategoricalPullback.Hom.snd hf)).trans hv
  refine ⟨f, familyHom_injective _ _ ?_⟩
  rw [← HodgeAtoms.markedCurveTotalMap_ι, ← HodgeAtoms.markedCurveTotalMap_ι]
  apply congrArg HodgeAtoms.markedCurveTotalMap
  obtain ⟨_, _, un⟩ := (H.glue cg(S,x)).arrow (H.glue cg(S,y))
    ((CoGrothendieck.ι (markedCurveStack n₁) S).map l)
    ((CoGrothendieck.ι (markedCurveStack n₂) S).map r) (𝟙 S) rfl rfl
  refine (un _ ⟨rfl, ?_, ?_⟩).trans (un _ ⟨rfl, ?_, ?_⟩).symm
  · have h := H.left_comm ((CoGrothendieck.ι D.X.toSchPseudofunctor S).map f)
    simp only [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, fl] at h
    exact h
  · have h := H.right_comm ((CoGrothendieck.ι D.X.toSchPseudofunctor S).map f)
    simp only [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, fr] at h
    exact h
  · rw [HodgeAtoms.markedCurveTotalMap_ι, HodgeAtoms.markedCurveTotalMap_ι]
    exact hl
  · rw [HodgeAtoms.markedCurveTotalMap_ι, HodgeAtoms.markedCurveTotalMap_ι]
    exact hr

end HodgeAtoms.Stack
