module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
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

theorem PrestableTheory.CurveModel.domainMapOpen
    (hopen : ∀ (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (S : Scheme.{0}) (σ : S ⟶ Spec (.of ℂ)) (A : Family n S)
    (v : (familyOf A).space.left.obj ⟶ yoneda.obj Y.scheme)
    (hv : v ≫ yoneda.map Y.structureMap = (familyOf A).space.hom.hom ≫ yoneda.map σ),
    ∃ O : S.Opens, ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ ξ : MarkedMapObject Y.structureMap (p ≫ σ) n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk (p ≫ σ))⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) ξ
          (((markedCurveStack n).map p.op.toLoc).toFunctor.obj A)
          (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v)) ↔
        Set.range p ⊆ O)
    (hiff : ∀ {S : Scheme.{0}} (d : ob(T.B,S))
    (v : (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme),
    m.realizesDomainMap d v ↔
      ∃ ξ : MarkedMapObject Y.structureMap ((ap(T.theory.b,S)).obj d).down.as n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk ((ap(T.theory.b,S)).obj d).down.as)⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk ((ap(T.theory.b,S)).obj d).down.as)⟩) ξ
          ((ap(m.b,S)).obj d) v)
    (d : ob(T.B,S))
    (v : (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme)
    (hv : v ≫ yoneda.map Y.structureMap =
      (m.family d).space.hom.hom ≫ yoneda.map baseOf(d)) :
    ∃ O : S.Opens, ∀ (V : Scheme.{0}) (d' : ob(T.B,V))
      (f : CoGrothendieck.mk V d' ⟶ CoGrothendieck.mk S d),
      m.realizesDomainMap d' (HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map m.b).map f) ≫ v) ↔ Set.range f.base ⊆ O := by
  obtain ⟨O, hO⟩ := hopen Y n β S baseOf(d) ((ap(m.b,S)).obj d) v hv
  refine ⟨O, fun V d' f => ?_⟩
  rw [hiff, ← hO V f.base]
  haveI : IsGroupoid ((markedCurveStack n).obj
      ⟨op ((CoGrothendieck.map m.b).obj (CoGrothendieck.mk V d')).base⟩) :=
    HodgeAtoms.Stack.markedCurveStack_isGroupoid n _
  haveI : IsIso (((CoGrothendieck.map m.b).map f).fiber) :=
    IsGroupoid.all_isIso _
  have hbase : ((ap(T.theory.b, V)).obj d').down.as = f.base ≫ baseOf(d) :=
    Discrete.eq_of_hom ((CoGrothendieck.map T.theory.b).map f).fiber
  rw [hbase]
  have hid : (familyHom (inv ((CoGrothendieck.map m.b).map f).fiber)).left.hom ≫
      (familyHom ((CoGrothendieck.map m.b).map f).fiber).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, IsIso.inv_hom_id, HodgeAtoms.familyHom_id]; rfl
  constructor
  · rintro ⟨ξ, hprop, hmap⟩
    refine ⟨ξ, hprop, ?_⟩
    have h := hmap.comp_familyHom (inv ((CoGrothendieck.map m.b).map f).fiber)
    have hmap_eq : (familyHom (inv ((CoGrothendieck.map m.b).map f).fiber)).left.hom ≫
        (HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map m.b).map f) ≫ v) =
        pullback.fst (familyOf ((ap(m.b, S)).obj d)).space.hom.hom
          (yoneda.map f.base) ≫ v := by
      show (familyHom (inv ((CoGrothendieck.map m.b).map f).fiber)).left.hom ≫
          (((familyHom ((CoGrothendieck.map m.b).map f).fiber).left.hom ≫
          pullback.fst (familyOf ((ap(m.b, S)).obj d)).space.hom.hom
            (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))) ≫ v) = _
      rw [← Category.assoc, ← Category.assoc, hid, Category.id_comp]; rfl
    rw [← hmap_eq]
    exact h
  · rintro ⟨ξ, hprop, hmap⟩
    refine ⟨ξ, hprop, ?_⟩
    have h := hmap.comp_familyHom ((CoGrothendieck.map m.b).map f).fiber
    have hmap_eq : (familyHom ((CoGrothendieck.map m.b).map f).fiber).left.hom ≫
        (pullback.fst (familyOf ((ap(m.b, S)).obj d)).space.hom.hom
          (yoneda.map f.base) ≫ v) =
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map m.b).map f) ≫ v := by
      show (familyHom ((CoGrothendieck.map m.b).map f).fiber).left.hom ≫
          (pullback.fst (familyOf ((ap(m.b, S)).obj d)).space.hom.hom
            (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) ≫ v) = _
      rw [Category.assoc]; rfl
    rw [← hmap_eq]
    exact h

end One
end HodgeAtoms.Stack
