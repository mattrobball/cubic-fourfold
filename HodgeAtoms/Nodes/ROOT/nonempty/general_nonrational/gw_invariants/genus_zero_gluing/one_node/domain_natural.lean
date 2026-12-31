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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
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

theorem PrestableTheory.CurveModel.domainValue_natural {D : StackInGroupoids.{0}}
    (a : StackInGroupoids.Hom D T.B)
    {V : Scheme.{0}} {w : ob(twoFibreProductStack T.p a,S)}
    {w' : ob(twoFibreProductStack T.p a,V)}
    (f : CoGrothendieck.mk V w' ⟶ CoGrothendieck.mk S w) :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
      ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p a)).map f)) ≫
        m.domainValue w.fst w.iso.hom = m.domainValue w'.fst w'.iso.hom := by
  have hκinv : ∀ {T₀ : Scheme.{0}} (u : ob(twoFibreProductStack T.p a, T₀)),
      (((twoFibreProductComm T.p a).inv.as.app ⟨op T₀⟩).toNatTrans.app u) = u.iso.inv :=
    fun u => rfl
  have hLWRinv : ∀ {A B' C : SchPseudofunctor.{0}} {f₁ g₁ : A ⟶ B'} (e : f₁ ≅ g₁) (h₁ : B' ⟶ C)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (u : A.obj V),
      (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e h₁).inv.as.app V).toNatTrans.app u) =
        ((h₁.app V).toFunctor.map ((e.inv.as.app V).toNatTrans.app u)) :=
    fun _ _ _ _ => rfl
  have hLAA : ∀ {A B' C D : SchPseudofunctor.{0}} (f₁ : A ⟶ B') (g₁ : B' ⟶ C) (h₁ : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (u : A.obj V),
      (((Bicategory.associator (B := SchPseudofunctor.{0}) f₁ g₁ h₁).hom.as.app V).toNatTrans.app u) =
        𝟙 _ :=
    fun _ _ _ _ _ => rfl
  have hLAAI : ∀ {A B' C D : SchPseudofunctor.{0}} (f₁ : A ⟶ B') (g₁ : B' ⟶ C) (h₁ : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (u : A.obj V),
      (((Bicategory.associator (B := SchPseudofunctor.{0}) f₁ g₁ h₁).inv.as.app V).toNatTrans.app u) =
        𝟙 _ :=
    fun _ _ _ _ _ => rfl
  set Γ : (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a ≫ (a ≫ m.b)) ≅
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a ≫ (T.p ≫ m.b)) :=
    (Bicategory.associator (B := SchPseudofunctor.{0})
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a) a m.b).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm T.p a) m.b).symm ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0})
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a) T.p m.b with hΓdef
  have hΓ : ∀ {T₀ : Scheme.{0}} (u : ob(twoFibreProductStack T.p a, T₀)),
      ((Γ.hom.as.app ⟨op T₀⟩).toNatTrans.app u) =
        (m.b.app ⟨op T₀⟩).toFunctor.map u.iso.inv := by
    intro T₀ u
    rw [hΓdef, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
    rw [show (((Bicategory.associator (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a) a m.b).inv ≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
              (twoFibreProductComm T.p a) m.b).inv ≫
            (Bicategory.associator (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a) T.p m.b).hom).as.app
          ⟨op T₀⟩).toNatTrans.app u =
        ((Bicategory.associator (B := SchPseudofunctor.{0})
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a) a m.b).inv.as.app
          ⟨op T₀⟩).toNatTrans.app u ≫
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
            (twoFibreProductComm T.p a) m.b).inv.as.app ⟨op T₀⟩).toNatTrans.app u ≫
          ((Bicategory.associator (B := SchPseudofunctor.{0})
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a) T.p m.b).hom.as.app
            ⟨op T₀⟩).toNatTrans.app u from rfl]
    rw [hLAAI, hLWRinv, hLAA, hκinv, Category.id_comp, Category.comp_id]
  have hnat := coGrothendieck_map_modification_naturality _ _ Γ.hom f
  simp only [hΓ] at hnat
  have hfam : ∀ {T₀ : Scheme.{0}} {x y : T.B.toSchPseudofunctor.obj ⟨op T₀⟩} (t : x ⟶ y),
      (MarkedCurveSections.familyHom ((m.b.app ⟨op T₀⟩).toFunctor.map t)).left.hom =
        (m.familyMap t).hom :=
    fun t => rfl
  have hfst : (CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a ≫ (a ≫ m.b))).map f =
      (CoGrothendieck.map (a.vcomp m.b)).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a)).map f) :=
    coGrothendieck_map_comp_map _ _ f
  have hsnd : (CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a ≫ (T.p ≫ m.b))).map f =
      (CoGrothendieck.map (T.p.vcomp m.b)).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f) :=
    coGrothendieck_map_comp_map _ _ f
  have key : HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p a)).map f)) ≫
        (m.familyMap w.iso.inv).hom =
      (m.familyMap w'.iso.inv).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (T.p.vcomp m.b)).map
          ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f)) := by
    have h := congrArg HodgeAtoms.markedCurveTotalMap hnat
    rw [HodgeAtoms.markedCurveTotalMap_comp, HodgeAtoms.markedCurveTotalMap_comp,
      HodgeAtoms.markedCurveTotalMap_ι, HodgeAtoms.markedCurveTotalMap_ι] at h
    simp only [hfam] at h
    rw [hfst, hsnd] at h
    exact h
  have step2 : HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (T.p.vcomp m.b)).map
          ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f)) ≫
        (m.total (CoGrothendieck.mk S w.fst)).hom =
      (m.total (CoGrothendieck.mk V w'.fst)).hom ≫
        yoneda.map ((stableMapCurve Y n β).map
          ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f)) :=
    m.total_map _
  have step3 : yoneda.map ((stableMapCurve Y n β).map
          ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f)) ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom) =
      yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk V w'.fst)).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk V w'.fst)).base.hom) := by
    rw [← Functor.map_comp]
    congr 1
    exact (markedMapCurveMap_cartesian
      ((stableMapFamily Y n β).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p a)).map f))).2.2
  have hdomw : m.domainValue w.fst w.iso.hom =
      (m.familyMap (inv w.iso.hom)).hom ≫ (m.total (CoGrothendieck.mk S w.fst)).hom ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom) := rfl
  have hdomw' : m.domainValue w'.fst w'.iso.hom =
      (m.familyMap (inv w'.iso.hom)).hom ≫ (m.total (CoGrothendieck.mk V w'.fst)).hom ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk V w'.fst)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk V w'.fst)).base.hom) := rfl
  have hinv : inv w.iso.hom = w.iso.inv := IsIso.inv_eq_of_hom_inv_id w.iso.hom_inv_id
  have hinv' : inv w'.iso.hom = w'.iso.inv := IsIso.inv_eq_of_hom_inv_id w'.iso.hom_inv_id
  rw [hdomw, hdomw', hinv, hinv']
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ yoneda.map
    (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
      pullback.fst Y.structureMap
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom))
    (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (congrArg (· ≫ (m.total (CoGrothendieck.mk S w.fst)).hom ≫
    yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
      pullback.fst Y.structureMap
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom)) key) ?_
  refine Eq.trans (congrArg (· ≫ yoneda.map
    (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
      pullback.fst Y.structureMap
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom))
    (Category.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (· ≫ yoneda.map
    (((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).fiber.of.obj.map ≫
      pullback.fst Y.structureMap
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S w.fst)).base.hom))
    (congrArg ((m.familyMap w'.iso.inv).hom ≫ ·) step2)) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg ((m.familyMap w'.iso.inv).hom ≫ ·) (Category.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (fun x => (m.familyMap w'.iso.inv).hom ≫
    ((m.total (CoGrothendieck.mk V w'.fst)).hom ≫ x)) step3) ?_
  exact (Category.assoc _ _ _).symm


end One
end HodgeAtoms.Stack
