module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.faithful_of_smooth_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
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
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
attribute [local instance] CategoryTheory.uliftCategory
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

section One
variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel) {S : Scheme.{0}}
local notation "baseOf(" d ")" => ((ap(T.theory.b,S)).obj d).down.as

theorem PrestableTheory.CurveModel.realizesDomainMap_iff (d : ob(T.B,S))
    (v : (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme) :
    m.realizesDomainMap d v ↔
      ∃ ξ : MarkedMapObject Y.structureMap baseOf(d) n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk baseOf(d))⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk baseOf(d))⟩) ξ
          ((ap(m.b,S)).obj d) v := by
  haveI := degreeStableMapProperty_isClosed Y n β
  have famMap_comp : ∀ {a b c : ob(T.B,S)} (f : a ⟶ b) (g : b ⟶ c),
      (m.familyMap (f ≫ g)).hom = (m.familyMap f).hom ≫ (m.familyMap g).hom := by
    intro a b c f g
    show (MarkedCurveSections.familyHom ((ap(m.b,S)).map (f ≫ g))).left.hom =
      (MarkedCurveSections.familyHom ((ap(m.b,S)).map f)).left.hom ≫
        (MarkedCurveSections.familyHom ((ap(m.b,S)).map g)).left.hom
    rw [Functor.map_comp, familyHom_comp_left_hom]
  have famMap_id : ∀ a : ob(T.B,S), (m.familyMap (𝟙 a)).hom = 𝟙 _ := by
    intro a
    show (MarkedCurveSections.familyHom ((ap(m.b,S)).map (𝟙 a))).left.hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id, HodgeAtoms.familyHom_id]
    rfl
  have baseOf_map : ∀ {a b : ob(T.B,S)} (f : a ⟶ b), baseOf(a) = baseOf(b) := by
    intro a b f
    exact Discrete.eq_of_hom ((ap(T.theory.b,S)).map f)
  have baseOf_p : ∀ x : ob(M(Y,n,β).X,S), baseOf((ap(T.p,S)).obj x) =
      SliceExtension.g (F := (degreeStableMapProperty Y n β).fullsubcategory) x := by
    intro x
    obtain ⟨e⟩ := T.theory.valid.2.2.1
    exact Discrete.eq_of_hom ((e.hom.as.app ⟨op S⟩).toNatTrans.app x)
  have key : ∀ (B0 : Over (Spec (.of ℂ))) (hleft : B0.left = S)
      (ξ0 : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op B0⟩)
      (hdeg0 : (degreeStableMapProperty Y n β).prop ⟨op B0⟩ ξ0)
      (e0 : yoneda.obj ξ0.of.obj.curve.total ≅ (m.family d).space.left.obj)
      (hb : e0.hom ≫ (m.family d).space.hom.hom =
        yoneda.map (ξ0.of.obj.curve.toBase ≫ eqToHom hleft))
      (hm : ∀ i, yoneda.map (eqToHom hleft.symm ≫ ξ0.of.obj.curve.marking i) ≫ e0.hom =
        ((m.family d).marking i).hom)
      (hmap : e0.hom ≫ v =
        yoneda.map (ξ0.of.obj.map ≫ pullback.fst Y.structureMap B0.hom)),
      B0 = Over.mk baseOf(d) →
      ∃ ξ : MarkedMapObject Y.structureMap baseOf(d) n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk baseOf(d))⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk baseOf(d))⟩) ξ
          ((ap(m.b,S)).obj d) v := by
    intro B0 hleft ξ0 hdeg0 e0 hb hm hmap hB0
    subst hB0
    refine ⟨ξ0, hdeg0, ?_⟩
    rw [isMapOnFamily_iff]
    refine ⟨e0, ?_, ?_, ?_⟩
    · have hh : eqToHom hleft = 𝟙 S := eqToHom_refl _ hleft
      rw [hh] at hb
      exact hb.trans (congrArg yoneda.map (Category.comp_id ξ0.of.obj.curve.toBase))
    · intro i
      have hh : eqToHom hleft.symm = 𝟙 S := eqToHom_refl _ hleft.symm
      have hmi := hm i
      rw [hh] at hmi
      exact (congrArg (fun t => yoneda.map t ≫ e0.hom)
        (Category.id_comp (ξ0.of.obj.curve.marking i))).symm.trans hmi
    · exact hmap
  constructor
  · rintro ⟨x, b0, hv⟩
    let z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor := CoGrothendieck.mk S x
    let w := (stableMapFamily Y n β).obj z
    obtain ⟨φb, hφbhom, hφbbase, hφbmark⟩ :=
      exists_total_iso_of_familyHom ((ap(m.b,S)).map b0)
    let e0 : yoneda.obj w.fiber.of.obj.curve.total ≅ (m.family d).space.left.obj :=
      (m.total z).symm ≪≫ φb
    have hleft : w.base.left = S := stableMapFamily_base z
    have hb : e0.hom ≫ (m.family d).space.hom.hom =
        yoneda.map (w.fiber.of.obj.curve.toBase ≫ eqToHom hleft) := by
      have h2 : e0.hom ≫ (m.family d).space.hom.hom =
          (m.total z).inv ≫ (m.family ((ap(T.p,S)).obj x)).space.hom.hom :=
        (Category.assoc _ _ _).trans (congrArg ((m.total z).inv ≫ ·) hφbbase)
      rw [h2]
      exact (Iso.inv_comp_eq (m.total z)).2 (m.total_base z).symm
    have hm : ∀ i, yoneda.map (eqToHom hleft.symm ≫ w.fiber.of.obj.curve.marking i) ≫
        e0.hom = ((m.family d).marking i).hom := by
      intro i
      have e1 : yoneda.map (eqToHom hleft.symm ≫ w.fiber.of.obj.curve.marking i) ≫ e0.hom =
          ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ (m.total z).hom ≫
            (m.total z).inv ≫ φb.hom := by
        show yoneda.map (stableMapCurveMark i z).1 ≫ ((m.total z).inv ≫ φb.hom) = _
        rw [← m.total_mark z i, ← Category.assoc]
        rfl
      have e2 : ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ (m.total z).hom ≫
            (m.total z).inv ≫ φb.hom =
          ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ φb.hom := by
        simp only [Iso.hom_inv_id_assoc]
      exact e1.trans (e2.trans (hφbmark i))
    have hv' : (m.familyMap (inv b0)).hom ≫ (m.total z).hom ≫
        yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom) = v := hv
    have hφfam : φb.hom = (m.familyMap b0).hom := hφbhom
    have hcomp : φb.hom ≫ (m.familyMap (inv b0)).hom =
        𝟙 (m.family ((ap(T.p,S)).obj x)).space.left.obj :=
      calc φb.hom ≫ (m.familyMap (inv b0)).hom
          = (m.familyMap b0).hom ≫ (m.familyMap (inv b0)).hom :=
            congrArg (· ≫ (m.familyMap (inv b0)).hom) hφfam
        _ = (m.familyMap (b0 ≫ inv b0)).hom := (famMap_comp b0 (inv b0)).symm
        _ = (m.familyMap (𝟙 _)).hom :=
            congrArg (fun f : (ap(T.p,S)).obj x ⟶ (ap(T.p,S)).obj x =>
              (m.familyMap f).hom) (IsIso.hom_inv_id b0)
        _ = 𝟙 (m.family ((ap(T.p,S)).obj x)).space.left.obj := famMap_id _
    have hmap : e0.hom ≫ v =
        yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom) := by
      calc e0.hom ≫ v = (m.total z).inv ≫ φb.hom ≫
            ((m.familyMap (inv b0)).hom ≫ (m.total z).hom ≫
              yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom)) := by
            show ((m.total z).inv ≫ φb.hom) ≫ v = _
            rw [hv']
            simp only [Category.assoc]
        _ = (m.total z).inv ≫ ((φb.hom ≫ (m.familyMap (inv b0)).hom) ≫ (m.total z).hom ≫
              yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom)) := by
            simp only [Category.assoc]
        _ = (m.total z).inv ≫ (m.total z).hom ≫
              yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom) := by
            rw [hcomp]
            exact congrArg (fun t => (m.total z).inv ≫ t) (Category.id_comp _)
        _ = yoneda.map (w.fiber.of.obj.map ≫ pullback.fst Y.structureMap w.base.hom) := by
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hdeg0 : (degreeStableMapProperty Y n β).prop ⟨op w.base⟩ w.fiber :=
      (z.fiber.1.fiber).property
    refine key w.base hleft w.fiber hdeg0 e0 hb hm hmap ?_
    have h1 : w.base = Over.mk
        (SliceExtension.g (F := (degreeStableMapProperty Y n β).fullsubcategory) x) :=
      SliceExtension.base_eq x
    have hg : SliceExtension.g (F := (degreeStableMapProperty Y n β).fullsubcategory) x =
        baseOf(d) := (baseOf_p x).symm.trans (baseOf_map b0)
    rw [h1, hg]
  · rintro ⟨ξ, hdeg, hmap⟩
    obtain ⟨e0, hb0, hm0, hmap0⟩ :=
      (isMapOnFamily_iff (sY := Y.structureMap) (s := ⟨op (Over.mk baseOf(d))⟩)
        ξ ((ap(m.b,S)).obj d) v).1 hmap
    let x : ob(M(Y,n,β).X,S) :=
      SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory)
        baseOf(d) ⟨ξ, hdeg⟩
    let z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor := CoGrothendieck.mk S x
    have heq : eqToHom (stableMapFamily_base z) = 𝟙 S := eqToHom_refl _ _
    have htb : (m.total z).hom ≫ yoneda.map ξ.of.obj.curve.toBase =
        (m.family ((ap(T.p,S)).obj x)).space.hom.hom := by
      have h := m.total_base z
      change (m.total z).hom ≫ yoneda.map
        (ξ.of.obj.curve.toBase ≫ eqToHom (stableMapFamily_base z)) = _ at h
      rw [heq, Category.comp_id] at h
      exact h
    have htm : ∀ i, ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ (m.total z).hom =
        yoneda.map (ξ.of.obj.curve.marking i) := by
      intro i
      have h := m.total_mark z i
      change ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ (m.total z).hom =
        yoneda.map (eqToHom (stableMapFamily_base z).symm ≫ ξ.of.obj.curve.marking i) at h
      have heq' : eqToHom (stableMapFamily_base z).symm = 𝟙 S := eqToHom_refl _ _
      rw [heq', Category.id_comp] at h
      exact h
    let φ : (m.family ((ap(T.p,S)).obj x)).space.left.obj ≅
        (m.family d).space.left.obj := (m.total z) ≪≫ e0
    have hbφ : φ.hom ≫ (m.family d).space.hom.hom =
        (m.family ((ap(T.p,S)).obj x)).space.hom.hom :=
      (Category.assoc _ _ _).trans ((congrArg ((m.total z).hom ≫ ·) hb0).trans htb)
    have hmφ : ∀ i, ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫ φ.hom =
        ((m.family d).marking i).hom := by
      intro i
      show ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫
        ((m.total z).hom ≫ e0.hom) = _
      rw [← Category.assoc, htm i, hm0 i]
      rfl
    obtain ⟨α, hαhom⟩ := exists_familyHom_of_total_iso φ hbφ hmφ
    have hbaseeq : baseOf((ap(T.p,S)).obj x) = baseOf(d) := by
      rw [baseOf_p x]
      exact sliceExtension_g_mk (M₀ := (degreeStableMapProperty Y n β).fullsubcategory)
        baseOf(d) ⟨ξ, hdeg⟩
    obtain ⟨ιb⟩ := nonempty_schemeStack_iso_of_down_as_eq ⟨op S⟩
      ((ap(T.theory.b,S)).obj ((ap(T.p,S)).obj x)) ((ap(T.theory.b,S)).obj d) hbaseeq
    haveI := m.base_equiv ⟨op S⟩
    obtain ⟨bb, hbb⟩ := (inferInstance :
      ((ap(m.b,S)).prod' (ap(T.theory.b,S))).Full).map_surjective (α, ιb.hom)
    have hα : (ap(m.b,S)).map bb = α := congrArg Prod.fst hbb
    have h2 : (m.familyMap bb).hom = φ.hom := by
      show (MarkedCurveSections.familyHom ((ap(m.b,S)).map bb)).left.hom = φ.hom
      rw [hα]
      exact hαhom
    have hθ : (m.familyMap (inv bb)).hom ≫ φ.hom =
        𝟙 (m.family d).space.left.obj :=
      calc (m.familyMap (inv bb)).hom ≫ φ.hom
          = (m.familyMap (inv bb)).hom ≫ (m.familyMap bb).hom :=
            congrArg ((m.familyMap (inv bb)).hom ≫ ·) h2.symm
        _ = (m.familyMap (inv bb ≫ bb)).hom := (famMap_comp (inv bb) bb).symm
        _ = (m.familyMap (𝟙 _)).hom :=
            congrArg (fun f : d ⟶ d => (m.familyMap f).hom) (IsIso.inv_hom_id bb)
        _ = 𝟙 (m.family d).space.left.obj := famMap_id _
    have hθeq : (m.familyMap (inv bb)).hom = φ.inv := by
      calc (m.familyMap (inv bb)).hom
          = (m.familyMap (inv bb)).hom ≫ (φ.hom ≫ φ.inv) := by
            rw [Iso.hom_inv_id, Category.comp_id]
        _ = ((m.familyMap (inv bb)).hom ≫ φ.hom) ≫ φ.inv :=
            (Category.assoc _ _ _).symm
        _ = φ.inv := by rw [hθ, Category.id_comp]
    refine ⟨x, bb, ?_⟩
    show (m.familyMap (inv bb)).hom ≫ (m.total z).hom ≫
      yoneda.map (ξ.of.obj.map ≫ pullback.fst Y.structureMap baseOf(d)) = v
    calc (m.familyMap (inv bb)).hom ≫ (m.total z).hom ≫
          yoneda.map (ξ.of.obj.map ≫ pullback.fst Y.structureMap baseOf(d))
        = e0.inv ≫ yoneda.map
            (ξ.of.obj.map ≫ pullback.fst Y.structureMap baseOf(d)) := by
          rw [hθeq]
          show (e0.inv ≫ (m.total z).inv) ≫ ((m.total z).hom ≫
            yoneda.map (ξ.of.obj.map ≫ pullback.fst Y.structureMap baseOf(d))) = _
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = v := (Iso.inv_comp_eq e0).2 hmap0.symm

end One
end HodgeAtoms.Stack
