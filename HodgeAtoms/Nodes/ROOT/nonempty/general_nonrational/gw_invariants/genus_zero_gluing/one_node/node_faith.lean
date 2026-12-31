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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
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
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- The glued curve already determines both branch isomorphisms,
even after forgetting the distinguished node. -/
theorem bigJFixed_clutching_faithful (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b)) :
    ∀ S : Scheme.{0}, (γ.left.app ⟨op S⟩).toFunctor.Faithful := by
  intro S
  obtain ⟨cell, hc⟩ := cart.exists_lift_isEquivalence
  let L := (TauCeti.Stack.twoFiberProduct.lift.{1,0} T₁.base.toBase T₂.base.toBase
    a₁.left a₂.left cell).app ⟨op S⟩
  have : L.toFunctor.IsEquivalence := hc (op S)
  constructor
  intro x y f g hg
  have key {n : ℕ} {β' : H₂(Y)} {V : PrestableTheory Y n β'} (m : V.CurveModel)
      (a : StackOver.Hom D V.base)
      (eq : (MarkedCurveSections.familyHom (((a.left.vcomp m.b).app ⟨op S⟩).toFunctor.map f)).left.hom =
        (MarkedCurveSections.familyHom (((a.left.vcomp m.b).app ⟨op S⟩).toFunctor.map g)).left.hom) :
      (a.left.app ⟨op S⟩).toFunctor.map f = (a.left.app ⟨op S⟩).toFunctor.map g := by
    have := m.base_equiv ⟨op S⟩
    apply ((m.b.app ⟨op S⟩).toFunctor.prod' (V.base.toBase.app ⟨op S⟩).toFunctor).map_injective
    refine Prod.ext (familyHom_injective _ _ eq) ?_
    let x' : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) :=
      ((a.left.vcomp V.base.toBase).app ⟨op S⟩).toFunctor.obj x
    let y' : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) :=
      ((a.left.vcomp V.base.toBase).app ⟨op S⟩).toFunctor.obj y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) _ _
  have mono := (H.glue (CoGrothendieck.mk S y)).mono_legs
  let I := CoGrothendieck.ι D.X.toSchPseudofunctor S
  have lf := H.left_comm (I.map f)
  have lg := H.left_comm (I.map g)
  have rf := H.right_comm (I.map f)
  have rg := H.right_comm (I.map g)
  have e : ((γ.left.vcomp μ.b).app ⟨op S⟩).toFunctor.map f =
      ((γ.left.vcomp μ.b).app ⟨op S⟩).toFunctor.map g :=
    congrArg (μ.b.app ⟨op S⟩).toFunctor.map hg
  simp only [I, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
    e] at lf lg rf rg
  apply L.toFunctor.map_injective
  apply CategoricalPullback.hom_ext
  · apply key μ₁ a₁
    rw [← HodgeAtoms.markedCurveTotalMap_ι, ← HodgeAtoms.markedCurveTotalMap_ι]
    have := mono.1
    exact (cancel_mono (H.glue (CoGrothendieck.mk S y)).left.left.hom).mp (lf.symm.trans lg)
  · apply key μ₂ a₂
    rw [← HodgeAtoms.markedCurveTotalMap_ι, ← HodgeAtoms.markedCurveTotalMap_ι]
    have := mono.2
    exact (cancel_mono (H.glue (CoGrothendieck.mk S y)).right.left.hom).mp (rf.symm.trans rg)

theorem oneNodePoint_faithful (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)) :
    let u : StackInGroupoids.Hom D.X T.C := node(N,γ,T)
    ∀ S : Scheme.{0}, (u.app ⟨op S⟩).toFunctor.Faithful := by
  intro u S
  let {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) := Bicategory.homCategory X Y
  let z := N.s.vcomp N.l
  have hz : z.vcomp (pulledCurves γ.left T.q) ≅ 𝟙 D.X.toSchPseudofunctor :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
  have c : u.vcomp T.q ≅ γ.left :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z (twoFibreProductComm γ.left T.q).symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hz γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _
  constructor
  intro x y f g h
  have := bigJFixed_clutching_faithful μ μ₁ μ₂ cart H S
  apply (γ.left.app ⟨op S⟩).toFunctor.map_injective
  apply (cancel_epi ((c.hom.as.app ⟨op S⟩).toNatTrans.app x)).mp
  exact ((c.hom.as.app ⟨op S⟩).toNatTrans.naturality f).symm.trans
      ((congrArg (fun t => (T.q.app ⟨op S⟩).toFunctor.map t ≫
        (c.hom.as.app ⟨op S⟩).toNatTrans.app y) h).trans
        ((c.hom.as.app ⟨op S⟩).toNatTrans.naturality g))

end HodgeAtoms.Stack
