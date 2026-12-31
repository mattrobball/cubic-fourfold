module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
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
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

section One
variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel) {S : Scheme.{0}}
local notation "baseOf(" d ")" => ((ap(T.theory.b,S)).obj d).down.as

theorem PrestableTheory.CurveModel.domainValue_over (x : ob(M(Y,n,β).X,S))
    {d : ob(T.B,S)} (b : (ap(T.p,S)).obj x ⟶ d) :
    m.domainValue x b ≫ yoneda.map Y.structureMap =
      (m.family d).space.hom.hom ≫ yoneda.map baseOf(d) := by
  obtain ⟨hs⟩ := T.theory.valid.2.2.1
  have hhom : T.p.vcomp T.theory.b = (stableMapDMRealization Y n β).toBase :=
    hom_schemeStack_eq_of_iso hs
  have r1 : baseOf((ap(T.p,S)).obj x) =
      (((T.p.vcomp T.theory.b).app ⟨op S⟩).toFunctor.obj x).down.as := rfl
  have r2 : (((stableMapDMRealization Y n β).toBase.app ⟨op S⟩).toFunctor.obj x).down.as =
      eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)).symm ≫
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
    clear b r1 hs hhom
    obtain ⟨A, hA⟩ := x
    change _ = S at hA
    cases hA
    exact (Category.id_comp _).symm
  have hbase_p : baseOf((ap(T.p,S)).obj x) =
      eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)).symm ≫
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom :=
    r1.trans ((congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj x).down.as) hhom).trans r2)
  have hbase_b : baseOf((ap(T.p,S)).obj x) = baseOf(d) :=
    Discrete.eq_of_hom (X := ((ap(T.theory.b,S)).obj ((ap(T.p,S)).obj x)).down)
      (Y := ((ap(T.theory.b,S)).obj d).down) ((ap(T.theory.b,S)).map b)
  have htarget :
      (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) ≫
          Y.structureMap =
        stableMapCurveBase (CoGrothendieck.mk S x) ≫ baseOf(d) := by
    rw [← hbase_b, hbase_p, Category.assoc, pullback.condition, ← Category.assoc,
      ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.w]
    simp [stableMapCurveBase]
  have hfam : (m.familyMap (inv b)).hom ≫
        (m.family ((ap(T.p,S)).obj x)).space.hom.hom =
      (m.family d).space.hom.hom := by
    show (familyHom ((ap(m.b,S)).map (inv b))).left.hom ≫
        (m.family ((ap(T.p,S)).obj x)).space.hom.hom =
      (m.family d).space.hom.hom
    have hw : (familyHom ((ap(m.b,S)).map (inv b))).left ≫
          (m.family ((ap(T.p,S)).obj x)).space.hom =
        (m.family d).space.hom :=
      (familyHom ((ap(m.b,S)).map (inv b))).w
    exact congrArg InducedCategory.Hom.hom hw
  show ((m.familyMap (inv b)).hom ≫ (m.total (CoGrothendieck.mk S x)).hom ≫
      yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom)) ≫
      yoneda.map Y.structureMap = _
  rw [Category.assoc, Category.assoc, ← yoneda.map_comp, htarget, yoneda.map_comp,
    ← Category.assoc (m.total (CoGrothendieck.mk S x)).hom, m.total_base, ← Category.assoc]
  exact congrArg (· ≫ yoneda.map baseOf(d)) hfam

end One
end HodgeAtoms.Stack
