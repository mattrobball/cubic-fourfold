module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q
set_option quotPrecheck false
local notation "snd(" a "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1,0} a q

/-- Identify a point of the stable-map curve from its image on another
pullback of the universal curve, using the comparison on the base. -/
theorem nodeStableValue {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {D : StackInGroupoids.{0}} (b : StackInGroupoids.Hom D T.B)
    (S : Scheme.{0}) (x : pull(T.p,T.q).toSchPseudofunctor.obj ⟨op S⟩)
    (y : pull(b,T.q).toSchPseudofunctor.obj ⟨op S⟩)
    {z : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩}
    {d : D.toSchPseudofunctor.obj ⟨op S⟩}
    (α : fib[π(T.p,T.q),⟨op S⟩].obj x ⟶ z)
    (c : fib[T.p,⟨op S⟩].obj z ⟶ fib[b,⟨op S⟩].obj d)
    (k : fib[snd(T.p,T.q),⟨op S⟩].obj x ⟶ fib[snd(b,T.q),⟨op S⟩].obj y)
    (δ : fib[π(b,T.q),⟨op S⟩].obj y ⟶ d)
    (h : fib[T.p,⟨op S⟩].map α ≫ c = cellAt (twoFibreProductComm T.p T.q).hom ⟨op S⟩ x ≫
      fib[T.q,⟨op S⟩].map k ≫ cellAt (twoFibreProductComm b T.q).inv ⟨op S⟩ y ≫ fib[b,⟨op S⟩].map δ)
    (s : S ⟶ (stableMapCurve Y n β).obj ⟨S,z⟩)
    (hs : (μ.point b S y).hom ≫ (μ.familyMap (fib[b,⟨op S⟩].map δ)).hom =
      yoneda.map s ≫ (μ.total ⟨S,z⟩).inv ≫ (μ.familyMap c).hom) :
    ((μ.point T.p S x).hom ≫ (μ.total ⟨S,fib[π(T.p,T.q),⟨op S⟩].obj x⟩).hom) ≫
      yoneda.map ((stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map α)) = yoneda.map s := by
  let t := LocallyDiscrete.mk (op S)
  let L : Family n S ⥤ (Scheme.{0}ᵒᵖ ⥤ Type 0) := {
    obj := fun z => (familyOf z).space.left.obj
    map := fun l => (familyHom l).left.hom
    map_id := fun z => by rw [familyHom_id]; rfl
    map_comp := fun f g => by rw [familyHom_comp, Over.comp_left]; rfl }
  let M := fib[μ.b,t] ⋙ L
  let u := cellAt (twoFibreProductComm T.p T.q).hom t x ≫
    fib[T.q,t].map k ≫ cellAt (twoFibreProductComm b T.q).inv t y
  have hu : fib[T.p,t].map α ≫ c = u ≫ fib[b,t].map δ := by
    unfold u
    rw [Category.assoc, Category.assoc]
    exact h
  have hp := congrArg InducedCategory.Hom.hom (nodePointTransport μ.toCurveStackModel T.p b S x y u k rfl)
  change (μ.point T.p S x).hom ≫ M.map u = (μ.point b S y).hom at hp
  let : IsIso c := (T.B.isGroupoid _).all_isIso c
  rw [nodePresentationVertical]
  change ((μ.point T.p S x).hom ≫ M.map (fib[T.p,t].map α)) ≫ (μ.total ⟨S,z⟩).hom = _
  apply (cancel_mono (μ.total ⟨S,z⟩).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (M.map c)).mp
  rw [Category.assoc, ← M.map_comp, hu, M.map_comp, ← Category.assoc, hp, Category.assoc]
  exact hs

end HodgeAtoms.Stack
