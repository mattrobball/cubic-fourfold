module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "at(" f "," z ")" => (CoGrothendieck.map f).obj z
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom
/-- The curves of the maps to `Y` of the piece `T`, pulled back to `W ⟶ D` along `z` and `a`, with
their map to `Y`. -/
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β : H₂(Y)} {n₁ k : ℕ}
  {T₁ : PrestableTheory Y n₁ β₁} {T : PrestableTheory Y k β}

/-- **The maps of the pieces are restrictions.** Let `l` map a family of curves over `D` to a second one,
given on points by maps `φ` of the curves that commute with all arrows of `D`. If over each object of `Q` the map `φ` is the inclusion of the
curve of the stable map `x` in the curve of the stable map `g`, and the stable map `g` restricts to `x`,
then the universal map of the first family is the restriction along `l` of the universal map of the second. -/
theorem PrestableTheory.maps_restrict (μ₁ : T₁.CurveModel) (μ : T.CurveModel) {Q P D : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Q P) (p : StackInGroupoids.Hom P D) (x : StackInGroupoids.Hom P M(Y,n₁,β₁).X)
    (g : StackInGroupoids.Hom Q M(Y,k,β).X) (a : StackInGroupoids.Hom D T₁.B) (γ : StackInGroupoids.Hom D T.B)
    (e₁ : Cell(P, T₁.B; x.vcomp T₁.p, p.vcomp a)) (c : Cell(Q, T.B; g.vcomp T.p, (f.vcomp p).vcomp γ))
    (l : StackInGroupoids.Hom (twoFibreProductStack a T₁.q) (twoFibreProductStack γ T.q))
    (over : Cell(twoFibreProductStack a T₁.q, D; pulledCurves a T₁.q, l.vcomp (pulledCurves γ T.q)))
    (φ : ∀ d : CoGrothendieck D.toSchPseudofunctor,
      (μ₁.family (fib[a,⟨op d.base⟩].obj d.fiber)).space.left ⟶ (μ.family (fib[γ,⟨op d.base⟩].obj d.fiber)).space.left)
    (_ : ∀ (S : Scheme.{0}) (w : (twoFibreProductStack a T₁.q).toSchPseudofunctor.obj ⟨op S⟩),
      μ.point γ S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[γ,⟨op S⟩].map ((over.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
        μ₁.point a S w ≫ φ (CoGrothendieck.mk S (fib[(pulledCurves a T₁.q),⟨op S⟩].obj w)))
    (_ : ∀ {d d' : CoGrothendieck D.toSchPseudofunctor} (t : d ⟶ d'),
      (φ d).hom ≫ markedCurveTotalMap ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp γ μ.b)).map t) =
        markedCurveTotalMap ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a μ₁.b)).map t) ≫ (φ d').hom)
    (_ : ∀ z : CoGrothendieck Q.toSchPseudofunctor,
      ∃ h : (stableMapCurve Y n₁ β₁).obj at(x,at(f,z)) ⟶ (stableMapCurve Y k β).obj at(g,z),
        h ≫ target(Y,k,β,at(g,z)) = target(Y,n₁,β₁,at(x,at(f,z))) ∧
        (μ₁.total at(x,at(f,z))).inv ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op z.base⟩).toNatTrans.app at(f,z).fiber)).hom ≫
              (φ at(p,at(f,z))).hom =
          yoneda.map h ≫ (μ.total at(g,z)).inv ≫
            (μ.familyMap ((c.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom) :
    Nonempty (Cell(twoFibreProductStack (f.vcomp p) (pulledCurves a T₁.q), schemeStack Y.scheme;
      (pulledCurveBaseMap (p := p) (q := f.vcomp p) (pulledCurves a T₁.q) f (Iso.refl _)).vcomp maps(T₁,p,x,a,e₁),
      (pulledCurvePiece (f.vcomp p) l over).vcomp maps(T,(f.vcomp p),g,γ,c))) := by
  rename_i hpt hφarr hQ
  have hK : ∀ (S : Scheme.{0})
      (w : (twoFibreProductStack (f.vcomp p) (pulledCurves a T₁.q)).toSchPseudofunctor.obj ⟨op S⟩),
      ((((pulledCurveBaseMap (p := p) (q := f.vcomp p) (pulledCurves a T₁.q) f (Iso.refl _)).vcomp
            maps(T₁,p,x,a,e₁)).app ⟨op S⟩).toFunctor.obj w).down.as =
        ((((pulledCurvePiece (f.vcomp p) l over).vcomp
            maps(T,(f.vcomp p),g,γ,c)).app ⟨op S⟩).toFunctor.obj w).down.as := by
    intro S w
    have hfamcomp : ∀ {n1 : ℕ} {B1 C1 : StackInGroupoids.{0}} {q1 : StackInGroupoids.Hom C1 B1}
        {s1 : StackInGroupoids.Hom B1 (schemeStack (Spec (.of ℂ)))} (m1 : CurveStackModel n1 q1 s1)
        {T : Scheme.{0}} {x y z : B1.toSchPseudofunctor.obj ⟨op T⟩} (u : x ⟶ y) (v : y ⟶ z),
        (m1.familyMap (u ≫ v)).hom = (m1.familyMap u).hom ≫ (m1.familyMap v).hom := by
      intro n1 B1 C1 q1 s1 m1 T x y z u v
      show (familyHom ((fib[m1.b,⟨op T⟩].map (u ≫ v)))).left.hom = _
      rw [Functor.map_comp]
      exact HodgeAtoms.Stack.familyHom_comp_left_hom _ _
    have hfamid : ∀ {n1 : ℕ} {B1 C1 : StackInGroupoids.{0}} {q1 : StackInGroupoids.Hom C1 B1}
        {s1 : StackInGroupoids.Hom B1 (schemeStack (Spec (.of ℂ)))} (m1 : CurveStackModel n1 q1 s1)
        {T : Scheme.{0}} {x : B1.toSchPseudofunctor.obj ⟨op T⟩},
        (m1.familyMap (𝟙 x)).hom = 𝟙 _ := by
      intro n1 B1 C1 q1 s1 m1 T x
      show (familyHom ((fib[m1.b,⟨op T⟩].map (𝟙 x)))).left.hom = _
      rw [CategoryTheory.Functor.map_id]
      exact congrArg (fun F => F.left.hom) (HodgeAtoms.familyHom_id (fib[m1.b,⟨op T⟩].obj x))
    have hhom : ∀ {U V W : AlgSpace.{0}} (f1 : U ⟶ V) (g1 : V ⟶ W), (f1 ≫ g1).hom = f1.hom ≫ g1.hom :=
      fun f1 g1 => rfl
    have hκcomm : ∀ {B1 C1 B0 : StackInGroupoids.{0}} (f1 : StackInGroupoids.Hom B1 B0)
        (g1 : StackInGroupoids.Hom C1 B0) (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (u : (twoFibreProductStack f1 g1).toSchPseudofunctor.obj V),
        (((twoFibreProductComm f1 g1).inv.as.app V).toNatTrans.app u) ≫
            (((twoFibreProductComm f1 g1).hom.as.app V).toNatTrans.app u) = 𝟙 _ ∧
          (((twoFibreProductComm f1 g1).hom.as.app V).toNatTrans.app u) ≫
            (((twoFibreProductComm f1 g1).inv.as.app V).toNatTrans.app u) = 𝟙 _ := by
      intro B1 C1 B0 f1 g1 V u
      constructor
      · have h := congrArg (fun β => (β.as.app V).toNatTrans.app u) (twoFibreProductComm f1 g1).inv_hom_id
        exact h
      · have h := congrArg (fun β => (β.as.app V).toNatTrans.app u) (twoFibreProductComm f1 g1).hom_inv_id
        exact h
    have hκcell : ∀ {A B' : SchPseudofunctor.{0}} {f1 g1 : A ⟶ B'} (α : f1 ≅ g1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((α.hom.as.app V).toNatTrans.app w1) ≫ ((α.inv.as.app V).toNatTrans.app w1) = 𝟙 _) ∧
          (((α.inv.as.app V).toNatTrans.app w1) ≫ ((α.hom.as.app V).toNatTrans.app w1) = 𝟙 _) := by
      intro A B' f1 g1 α V w1
      constructor
      · have h := congrArg (fun β => (β.as.app V).toNatTrans.app w1) α.hom_inv_id
        exact h
      · have h := congrArg (fun β => (β.as.app V).toNatTrans.app w1) α.inv_hom_id
        exact h
    have hQ2 : ∀ {B1 C1 D0 : StackInGroupoids.{0}} (a1 : StackInGroupoids.Hom D0 B1)
        (q1 : StackInGroupoids.Hom C1 B1) (S1 : Scheme.{0})
        (u : (twoFibreProductStack a1 q1).toSchPseudofunctor.obj ⟨op S1⟩),
        (((twoFibreProductComm a1 q1).hom.as.app ⟨op S1⟩).toNatTrans.app u) = u.iso.hom := by
      intro B1 C1 D0 a1 q1 S1 u
      rfl
    have hQ4 : ∀ {n1 : ℕ} {B1 C1 D1 : StackInGroupoids.{0}} {q1 : StackInGroupoids.Hom C1 B1}
        {s1 : StackInGroupoids.Hom B1 (schemeStack (Spec (.of ℂ)))} (m1 : CurveStackModel n1 q1 s1)
        (a1 : StackInGroupoids.Hom D1 B1) (S1 : Scheme.{0})
        {u u' : D1.toSchPseudofunctor.obj ⟨op S1⟩} (t : u ⟶ u'),
        HodgeAtoms.markedCurveTotalMap
            ((Pseudofunctor.CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a1 m1.b)).map
              ((Pseudofunctor.CoGrothendieck.ι D1.toSchPseudofunctor S1).map t)) =
          (m1.familyMap ((fib[a1,⟨op S1⟩].map t))).hom := by
      intro n1 B1 C1 D1 q1 s1 m1 a1 S1 u u' t
      have hdef : ∀ {x y : (markedCurveStack.{0} n1).CoGrothendieck} (f2 : x ⟶ y),
          HodgeAtoms.markedCurveTotalMap f2 =
            (MarkedCurveSections.familyHom (T := x.base) f2.fiber).left.hom ≫
              pullback.fst (MarkedCurveSections.familyOf (T := y.base) y.fiber).space.hom.hom
                (yoneda.map f2.base) := fun f2 => rfl
      have hid := HodgeAtoms.markedCurveTotalMap_id
        (⟨S1, (fib[Pseudofunctor.StrongTrans.vcomp a1 m1.b,⟨op S1⟩].obj u')⟩ :
          (markedCurveStack.{0} n1).CoGrothendieck)
      rw [hdef] at hid
      rw [HodgeAtoms.Stack.coGrothendieck_map_ι_map, hdef]
      refine (congrArg (· ≫ _) (HodgeAtoms.Stack.familyHom_comp_left_hom (T := S1)
        (fib[Pseudofunctor.StrongTrans.vcomp a1 m1.b,⟨op S1⟩].map t) _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg ((MarkedCurveSections.familyHom (T := S1)
        (fib[Pseudofunctor.StrongTrans.vcomp a1 m1.b,⟨op S1⟩].map t)).left.hom ≫ ·) hid).trans
        (Category.comp_id _)
    have hmid : ∀ {U V W2 Z : SchemePresheaf.{0}} (u : W2 ⟶ U) (g1 : U ⟶ V) (f2 : V ⟶ U) (v : U ⟶ Z),
        g1 ≫ f2 = 𝟙 U → u ≫ g1 ≫ f2 ≫ v = u ≫ v := by
      intro U V W2 Z u g1 f2 v h
      rw [← Category.assoc g1 f2 v, h, Category.id_comp]
    have hendi : ∀ {U V W2 : SchemePresheaf.{0}} (u : W2 ⟶ U) (g1 : U ⟶ V) (f2 : V ⟶ U),
        g1 ≫ f2 = 𝟙 U → u ≫ g1 ≫ f2 = u := by
      intro U V W2 u g1 f2 h
      rw [h, Category.comp_id]
    have L1 : ∀ {A B' : SchPseudofunctor.{0}} {f1 g1 h1 : A ⟶ B'} (α : f1 ⟶ g1) (β : g1 ⟶ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((α ≫ β).as.app V).toNatTrans.app w1) =
          ((α.as.app V).toNatTrans.app w1) ≫ ((β.as.app V).toNatTrans.app w1) := by
      intro A B' f1 g1 h1 α β V w1; rfl
    have LWL : ∀ {A B' C : SchPseudofunctor.{0}} (f1 : A ⟶ B') {g1 h1 : B' ⟶ C} (α : g1 ⟶ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((f1 ◁ α).as.app V).toNatTrans.app w1) =
          ((α.as.app V).toNatTrans.app ((f1.app V).toFunctor.obj w1)) := by
      intro A B' C f1 g1 h1 α V w1; rfl
    have LWR : ∀ {A B' C : SchPseudofunctor.{0}} {f1 g1 : A ⟶ B'} (α : f1 ⟶ g1) (h1 : B' ⟶ C)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((α ▷ h1).as.app V).toNatTrans.app w1) =
          ((h1.app V).toFunctor.map ((α.as.app V).toNatTrans.app w1)) := by
      intro A B' C f1 g1 α h1 V w1; rfl
    have LWLI : ∀ {A B' C : SchPseudofunctor.{0}} (f1 : A ⟶ B') {g1 h1 : B' ⟶ C} (e : g1 ≅ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f1 e).hom.as.app V).toNatTrans.app w1) =
          ((e.hom.as.app V).toNatTrans.app ((f1.app V).toFunctor.obj w1)) := by
      intro A B' C f1 g1 h1 e V w1; rfl
    have LWRI : ∀ {A B' C : SchPseudofunctor.{0}} {f1 g1 : A ⟶ B'} (e : f1 ≅ g1) (h1 : B' ⟶ C)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e h1).hom.as.app V).toNatTrans.app w1) =
          ((h1.app V).toFunctor.map ((e.hom.as.app V).toNatTrans.app w1)) := by
      intro A B' C f1 g1 e h1 V w1; rfl
    have LAA : ∀ {A B' C D : SchPseudofunctor.{0}} (f1 : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((Bicategory.associator (B := SchPseudofunctor.{0}) f1 g1 h1).hom.as.app V).toNatTrans.app w1) = 𝟙 _ := by
      intro A B' C D f1 g1 h1 V w1; rfl
    have LAAI : ∀ {A B' C D : SchPseudofunctor.{0}} (f1 : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((Bicategory.associator (B := SchPseudofunctor.{0}) f1 g1 h1).inv.as.app V).toNatTrans.app w1) = 𝟙 _ := by
      intro A B' C D f1 g1 h1 V w1; rfl
    have LAAS : ∀ {A B' C D : SchPseudofunctor.{0}} (f1 : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        ((((Bicategory.associator (B := SchPseudofunctor.{0}) f1 g1 h1).symm.hom).as.app V).toNatTrans.app w1) = 𝟙 _ := by
      intro A B' C D f1 g1 h1 V w1; rfl
    have LID : ∀ {A B' : SchPseudofunctor.{0}} (f1 : A ⟶ B') (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w1 : A.obj V),
        (((Iso.refl f1).hom.as.app V).toNatTrans.app w1) = 𝟙 _ := by
      intro A B' f1 V w1; rfl
    set q₀ := fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)),⟨op S⟩].obj w with hq₀
    set w₁ := fib[pulledCurveBaseMap (p := p) (q := f.vcomp p) (pulledCurves a T₁.q) f (Iso.refl _), ⟨op S⟩].obj w with hw₁
    set w₂ := fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)),⟨op S⟩].obj w with hw₂
    set w₃ := fib[pulledCurvePiece (f.vcomp p) l over, ⟨op S⟩].obj w with hw₃
    set w₁' := fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj w₁ with hw₁'
    set w₃' := fib[pulledFamilyMap T.p T.q (f.vcomp p) g γ c, ⟨op S⟩].obj w₃ with hw₃'
    set zQ := CoGrothendieck.mk S q₀ with hzQ
    have hf1 : fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} p (pulledCurves a T₁.q)),⟨op S⟩].obj w₁ =
        fib[f,⟨op S⟩].obj q₀ :=
      twoFibreProductLift_app_obj_fst p (pulledCurves a T₁.q)
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ f)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
        (Bicategory.associator (B := SchPseudofunctor.{0}) _ f p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (Iso.refl _) ≪≫
          twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q)) ⟨op S⟩ w
    have hs1 : fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} p (pulledCurves a T₁.q)),⟨op S⟩].obj w₁ = w₂ :=
      twoFibreProductLift_app_obj_snd p (pulledCurves a T₁.q)
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ f)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
        (Bicategory.associator (B := SchPseudofunctor.{0}) _ f p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (Iso.refl _) ≪≫
          twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q)) ⟨op S⟩ w
    have hf2 : fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves γ T.q)),⟨op S⟩].obj w₃ = q₀ :=
      twoFibreProductLift_app_obj_fst (f.vcomp p) (pulledCurves γ T.q)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ l)
        (twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ over ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) _ l (pulledCurves γ T.q)).symm) ⟨op S⟩ w
    have hs2 : fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves γ T.q)),⟨op S⟩].obj w₃ =
        fib[l,⟨op S⟩].obj w₂ :=
      twoFibreProductLift_app_obj_snd (f.vcomp p) (pulledCurves γ T.q)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ l)
        (twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ over ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) _ l (pulledCurves γ T.q)).symm) ⟨op S⟩ w
    obtain ⟨h, htgt, htot⟩ := hQ zQ
    have htgt' : h ≫ target(Y,k,β,CoGrothendieck.mk S
          (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃')) =
        target(Y,n₁,β₁,CoGrothendieck.mk S
          (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁')) := htgt
    have htot' : (μ₁.total (CoGrothendieck.mk S
          (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).inv ≫
          (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (φ at(p,at(f,zQ))).hom =
        yoneda.map h ≫ (μ.total (CoGrothendieck.mk S
          (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).inv ≫
          (μ.familyMap ((c.hom.as.app ⟨op S⟩).toNatTrans.app q₀)).hom := htot
    have hval1 : yoneda.map ((((pulledCurveBaseMap (p := p) (q := f.vcomp p)
            (pulledCurves a T₁.q) f (Iso.refl _)).vcomp maps(T₁,p,x,a,e₁)).app ⟨op S⟩).toFunctor.obj w).down.as =
        (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
          yoneda.map target(Y,n₁,β₁,CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁')) :=
      μ₁.value S w₁'
    have hval2 : yoneda.map ((((pulledCurvePiece (f.vcomp p) l over).vcomp
            maps(T,(f.vcomp p),g,γ,c)).app ⟨op S⟩).toFunctor.obj w).down.as =
        (μ.point T.p S w₃').hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom ≫
          yoneda.map target(Y,k,β,CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃')) :=
      μ.value S w₃'
    have hBaseComm : ((twoFibreProductComm p (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₁ =
        w.iso.hom := by
      have h1 : (((Bicategory.associator (B := SchPseudofunctor.{0}) _ f p ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (Iso.refl _) ≪≫
              twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w) =
            ((twoFibreProductComm p (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₁ := by
        have h := congrArg (fun α => (α.as.app ⟨op S⟩).toNatTrans.app w)
          (twoFibreProductLift_comm p (pulledCurves a T₁.q)
            ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ f)
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
            (Bicategory.associator (B := SchPseudofunctor.{0}) _ f p ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (Iso.refl _) ≪≫
              twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q)))
        simp only [L1, LWL, LWR, LAA, LAAI, twoFibreProductLift_fstIso_hom_app,
          twoFibreProductLift_sndIso_hom_app, CategoryTheory.Functor.map_id, Category.id_comp] at h
        try erw [Category.id_comp] at h
        try erw [Category.id_comp] at h
        try erw [Category.comp_id] at h
        try erw [Category.comp_id] at h
        exact h
      have h2 : (((Bicategory.associator (B := SchPseudofunctor.{0}) _ f p ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (Iso.refl _) ≪≫
              twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w) =
            w.iso.hom := by
        simp only [Iso.trans_hom, L1, LWLI, LAA, LID, Category.id_comp, Category.comp_id, hQ2]
        try erw [Category.id_comp]
      exact h1.symm.trans h2
    have hPieceComm : ((twoFibreProductComm (f.vcomp p)
          (pulledCurves γ T.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₃ =
        w.iso.hom ≫ ((over.hom.as.app ⟨op S⟩).toNatTrans.app w₂) := by
      have h1 : (((twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q) ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ over ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) _ l
                (pulledCurves γ T.q)).symm).hom.as.app ⟨op S⟩).toNatTrans.app w) =
            ((twoFibreProductComm (f.vcomp p) (pulledCurves γ T.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₃ := by
        have h := congrArg (fun α => (α.as.app ⟨op S⟩).toNatTrans.app w)
          (twoFibreProductLift_comm (f.vcomp p) (pulledCurves γ T.q)
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (f.vcomp p) (pulledCurves a T₁.q))
            ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (f.vcomp p) (pulledCurves a T₁.q)) ≫ l)
            (twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q) ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ over ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) _ l
                (pulledCurves γ T.q)).symm))
        simp only [L1, LWL, LWR, LAA, LAAI, twoFibreProductLift_fstIso_hom_app,
          twoFibreProductLift_sndIso_hom_app, CategoryTheory.Functor.map_id, Category.id_comp] at h
        try erw [Category.id_comp] at h
        try erw [Category.id_comp] at h
        try erw [Category.comp_id] at h
        try erw [Category.comp_id] at h
        exact h
      have h2 : (((twoFibreProductComm (f.vcomp p) (pulledCurves a T₁.q) ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ over ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) _ l
                (pulledCurves γ T.q)).symm).hom.as.app ⟨op S⟩).toNatTrans.app w) =
            w.iso.hom ≫ ((over.hom.as.app ⟨op S⟩).toNatTrans.app w₂) := by
        simp only [Iso.trans_hom, L1, LWLI, LAAS, Category.id_comp, Category.comp_id, hQ2]
        try erw [Category.comp_id]
      exact h1.symm.trans h2
    have hG : (μ₁.familyMap (fib[a,⟨op S⟩].map
          (((twoFibreProductComm p (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₁))).hom =
        (μ₁.familyMap (fib[a,⟨op S⟩].map w.iso.hom)).hom := by
      rw [hBaseComm]
    have hGγ : (μ.familyMap (fib[γ,⟨op S⟩].map
          (((twoFibreProductComm (f.vcomp p) (pulledCurves γ T.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₃))).hom =
        (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map ((over.hom.as.app ⟨op S⟩).toNatTrans.app w₂))).hom := by
      rw [hPieceComm, CategoryTheory.Functor.map_comp, hfamcomp]
    have hT1 := CurveStackModel.point_pulledFamilyMap_hom μ₁.toCurveStackModel T₁.p p x a e₁ S w₁
    rw [hfamcomp, hfamcomp] at hT1
    have hT1s : (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (μ₁.familyMap (fib[a,⟨op S⟩].map
            (((twoFibreProductComm p (pulledCurves a T₁.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₁))).hom ≫
          (μ₁.familyMap (((twoFibreProductComm a T₁.q).hom.as.app ⟨op S⟩).toNatTrans.app w₂)).hom =
        (μ₁.point a S w₂).hom ≫
          (μ₁.familyMap (((twoFibreProductComm a T₁.q).hom.as.app ⟨op S⟩).toNatTrans.app w₂)).hom := hT1
    have hT2 := CurveStackModel.point_pulledFamilyMap_hom μ.toCurveStackModel T.p (f.vcomp p) g γ c S w₃
    rw [hfamcomp, hfamcomp] at hT2
    have hT2s : (μ.point T.p S w₃').hom ≫
          (μ.familyMap ((c.hom.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map
            (((twoFibreProductComm (f.vcomp p) (pulledCurves γ T.q)).hom.as.app ⟨op S⟩).toNatTrans.app w₃))).hom ≫
          (μ.familyMap (((twoFibreProductComm γ T.q).hom.as.app ⟨op S⟩).toNatTrans.app
            (fib[l,⟨op S⟩].obj w₂))).hom =
        (μ.point γ S (fib[l,⟨op S⟩].obj w₂)).hom ≫
          (μ.familyMap (((twoFibreProductComm γ T.q).hom.as.app ⟨op S⟩).toNatTrans.app
            (fib[l,⟨op S⟩].obj w₂))).hom := hT2
    have hFiso1 : IsIso (μ₁.familyMap (((twoFibreProductComm a T₁.q).hom.as.app ⟨op S⟩).toNatTrans.app w₂)).hom :=
      ⟨(μ₁.familyMap (((twoFibreProductComm a T₁.q).inv.as.app ⟨op S⟩).toNatTrans.app w₂)).hom,
        by rw [← hfamcomp, (hκcomm a T₁.q ⟨op S⟩ w₂).2, hfamid],
        by rw [← hfamcomp, (hκcomm a T₁.q ⟨op S⟩ w₂).1, hfamid]⟩
    have hFiso2 : IsIso (μ.familyMap (((twoFibreProductComm γ T.q).hom.as.app ⟨op S⟩).toNatTrans.app
        (fib[l,⟨op S⟩].obj w₂))).hom :=
      ⟨(μ.familyMap (((twoFibreProductComm γ T.q).inv.as.app ⟨op S⟩).toNatTrans.app
          (fib[l,⟨op S⟩].obj w₂))).hom,
        by rw [← hfamcomp, (hκcomm γ T.q ⟨op S⟩ (fib[l,⟨op S⟩].obj w₂)).2, hfamid],
        by rw [← hfamcomp, (hκcomm γ T.q ⟨op S⟩ (fib[l,⟨op S⟩].obj w₂)).1, hfamid]⟩
    have h1 : (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (μ₁.familyMap (fib[a,⟨op S⟩].map w.iso.hom)).hom =
        (μ₁.point a S w₂).hom := by
      haveI := hFiso1
      rw [hG] at hT1s
      exact (cancel_mono _).mp (by simpa only [Category.assoc] using hT1s)
    have h2 : (μ.point T.p S w₃').hom ≫
          (μ.familyMap ((c.hom.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map ((over.hom.as.app ⟨op S⟩).toNatTrans.app w₂))).hom =
        (μ.point γ S (fib[l,⟨op S⟩].obj w₂)).hom := by
      haveI := hFiso2
      rw [hGγ] at hT2s
      exact (cancel_mono _).mp (by simpa only [Category.assoc] using hT2s)
    have h3 : (μ.point γ S (fib[l,⟨op S⟩].obj w₂)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map ((over.inv.as.app ⟨op S⟩).toNatTrans.app w₂))).hom =
        (μ₁.point a S w₂).hom ≫
          (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom := by
      have h := congrArg (fun u => u.hom) (hpt S w₂)
      simp only [hhom] at h
      exact h
    have hφt : (φ at(p,at(f,zQ))).hom ≫ (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom =
        (μ₁.familyMap (fib[a,⟨op S⟩].map w.iso.hom)).hom ≫
          (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom := by
      have h := hφarr ((CoGrothendieck.ι D.toSchPseudofunctor S).map w.iso.hom)
      rw [hQ4, hQ4] at h
      exact h
    have h5 : (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (φ at(p,at(f,zQ))).hom =
        (μ₁.total (CoGrothendieck.mk S (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
          yoneda.map h ≫
          (μ.total (CoGrothendieck.mk S (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).inv ≫
          (μ.familyMap ((c.hom.as.app ⟨op S⟩).toNatTrans.app q₀)).hom := by
      have h5' := congrArg (fun u => (μ₁.total (CoGrothendieck.mk S
        (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫ u) htot'
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h5'
      simpa only [Category.assoc] using h5'
    have hCinv1 : (μ.familyMap ((c.hom.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom = 𝟙 _ := by
      rw [← hfamcomp, (hκcell c ⟨op S⟩ q₀).1, hfamid]
    have hGγinv1 : (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom = 𝟙 _ := by
      rw [← hfamcomp, ← CategoryTheory.Functor.map_comp, w.iso.hom_inv_id,
        CategoryTheory.Functor.map_id, hfamid]
    have hFover1 : (μ.familyMap (fib[γ,⟨op S⟩].map ((over.hom.as.app ⟨op S⟩).toNatTrans.app w₂))).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map ((over.inv.as.app ⟨op S⟩).toNatTrans.app w₂))).hom = 𝟙 _ := by
      rw [← hfamcomp, ← CategoryTheory.Functor.map_comp, (hκcell over ⟨op S⟩ w₂).1,
        CategoryTheory.Functor.map_id, hfamid]
    have hPg : (μ.point T.p S w₃').hom =
        (μ.point γ S (fib[l,⟨op S⟩].obj w₂)).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map ((over.inv.as.app ⟨op S⟩).toNatTrans.app w₂))).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom := by
      have h := congrArg (· ≫ ((μ.familyMap (fib[γ,⟨op S⟩].map
          ((over.inv.as.app ⟨op S⟩).toNatTrans.app w₂))).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom)) h2
      simp only [Category.assoc] at h
      rw [hmid _ _ _ _ hFover1, hmid _ _ _ _ hGγinv1, hendi _ _ _ hCinv1] at h
      exact h
    have step1 : (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
          yoneda.map h =
        (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (φ at(p,at(f,zQ))).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
      have h5' := congrArg (· ≫ ((μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom)) h5
      simp only [Category.assoc] at h5'
      rw [hmid _ _ _ _ hCinv1,
        hendi _ _ _ (μ.total (CoGrothendieck.mk S
          (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).inv_hom_id] at h5'
      rw [← h5']
    have step2 : (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
          (φ at(p,at(f,zQ))).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
        (μ₁.point a S w₂).hom ≫
          (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
      have ins : (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
            (φ at(p,at(f,zQ))).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
          (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
            (φ at(p,at(f,zQ))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
        rw [hmid _ _ _ _ hGγinv1]
      rw [ins]
      have h2' : (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
            (φ at(p,at(f,zQ))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.hom)).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
          (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
            (μ₁.familyMap (fib[a,⟨op S⟩].map w.iso.hom)).hom ≫
            (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
        have h := congrArg (fun u => ((μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom) ≫
            u ≫ ((μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
              (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
              (μ.total (CoGrothendieck.mk S
                (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom)) hφt
        simpa only [Category.assoc] using h
      rw [h2']
      have h1' : (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.familyMap ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app (fib[f,⟨op S⟩].obj q₀))).hom ≫
            (μ₁.familyMap (fib[a,⟨op S⟩].map w.iso.hom)).hom ≫
            (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
          (μ₁.point a S w₂).hom ≫
            (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
        have h := congrArg (· ≫ ((φ (CoGrothendieck.mk S
            (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom)) h1
        simpa only [Category.assoc] using h
      exact h1'
    have step3 : (μ₁.point a S w₂).hom ≫
          (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
          (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
          (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
        (μ.point T.p S w₃').hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
      rw [hPg]
      simp only [Category.assoc]
      have h3' : (μ.point γ S (fib[l,⟨op S⟩].obj w₂)).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map ((over.inv.as.app ⟨op S⟩).toNatTrans.app w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom =
          (μ₁.point a S w₂).hom ≫
            (φ (CoGrothendieck.mk S (fib[pulledCurves a T₁.q,⟨op S⟩].obj w₂))).hom ≫
            (μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom := by
        have h := congrArg (· ≫ ((μ.familyMap (fib[γ,⟨op S⟩].map w.iso.inv)).hom ≫
            (μ.familyMap ((c.inv.as.app ⟨op S⟩).toNatTrans.app q₀)).hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom)) h3
        simpa only [Category.assoc] using h
      rw [h3']
    have keyEq : (μ₁.point T₁.p S w₁').hom ≫
          (μ₁.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
          yoneda.map h =
        (μ.point T.p S w₃').hom ≫
          (μ.total (CoGrothendieck.mk S
            (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom :=
      step1.trans (step2.trans step3)
    apply yoneda.map_injective
    calc yoneda.map ((((pulledCurveBaseMap (p := p) (q := f.vcomp p)
              (pulledCurves a T₁.q) f (Iso.refl _)).vcomp maps(T₁,p,x,a,e₁)).app ⟨op S⟩).toFunctor.obj w).down.as =
          (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
            yoneda.map target(Y,n₁,β₁,CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁')) := hval1
      _ = (μ₁.point T₁.p S w₁').hom ≫
            (μ₁.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
            (yoneda.map h ≫ yoneda.map target(Y,k,β,CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))) := by
          rw [← htgt', CategoryTheory.Functor.map_comp]
      _ = ((μ₁.point T₁.p S w₁').hom ≫
            (μ₁.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T₁.p T₁.q),⟨op S⟩].obj w₁'))).hom ≫
            yoneda.map h) ≫
            yoneda.map target(Y,k,β,CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃')) := by
          simp only [Category.assoc]
      _ = ((μ.point T.p S w₃').hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom) ≫
            yoneda.map target(Y,k,β,CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃')) := by
          rw [keyEq]
      _ = (μ.point T.p S w₃').hom ≫
            (μ.total (CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃'))).hom ≫
            yoneda.map target(Y,k,β,CoGrothendieck.mk S
              (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w₃')) := by
          simp only [Category.assoc]
      _ = yoneda.map ((((pulledCurvePiece (f.vcomp p) l over).vcomp
              maps(T,(f.vcomp p),g,γ,c)).app ⟨op S⟩).toFunctor.obj w).down.as := hval2.symm
  have key : ∀ {X : StackInGroupoids.{0}} {S0 : Scheme.{0}}
      {F G : StackInGroupoids.Hom X (schemeStack S0)}
      (h : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : X.toSchPseudofunctor.obj V),
        ((F.app V).toFunctor.obj w).down.as = ((G.app V).toFunctor.obj w).down.as), F = G := by
    intro X S0 F G h
    have sub : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (a b : (schemeStack S0).toSchPseudofunctor.obj V) (u v : a ⟶ b), u = v :=
      fun V a b u v => Discrete.hom_eq (X := a.down) (Y := b.down)
    cases F with
    | mk app nat nn nid ncomp =>
    cases G with
    | mk app' nat' nn' nid' ncomp' =>
    have happ : app = app' := by
      funext T
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y u => sub _ _ _ _ _)
      exact ULift.ext (Discrete.ext (h T x))
    subst happ
    have hnat : @nat = @nat' := by
      funext a b g
      apply Iso.ext
      apply Cat.Hom₂.ext
      ext x
      exact sub _ _ _ _ _
    subst hnat
    rfl
  refine ⟨?_⟩
  have heq := key (fun V w => hK V.as.unop w)
  rw [heq]

/-- **The value at a mark.** Let `s` be a section of the curves over `D` that is the mark `i` of each curve.
Then the universal map at this section is the value of the stable maps at the mark `i`. -/
theorem PrestableTheory.maps_mark (μ₁ : T₁.CurveModel) {P D : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P D) (x : StackInGroupoids.Hom P M(Y,n₁,β₁).X) (a : StackInGroupoids.Hom D T₁.B)
    (e₁ : Cell(P, T₁.B; x.vcomp T₁.p, p.vcomp a)) (i : Fin n₁)
    (s : StackInGroupoids.Hom D (twoFibreProductStack a T₁.q))
    (sec : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp (pulledCurves a T₁.q)))
    (_ : ∀ (S : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op S⟩),
      μ₁.point a S (fib[s,⟨op S⟩].obj d) ≫
          μ₁.familyMap (fib[a,⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
        (μ₁.family (fib[a,⟨op S⟩].obj d)).marking i) :
    Nonempty (Cell(P, schemeStack Y.scheme; (pulledCurveSection p s sec).vcomp maps(T₁,p,x,a,e₁),
      x.vcomp ((evaluationProductMorphism Y n₁ β₁).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i))))) := by
  have h : ∀ (S : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op S⟩),
      μ₁.point a S (fib[s, ⟨op S⟩].obj d) ≫
          μ₁.familyMap (fib[a, ⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
        (μ₁.family (fib[a, ⟨op S⟩].obj d)).marking i := by
    assumption
  have pointwise : ∀ (S : Scheme.{0}) (u : P.toSchPseudofunctor.obj ⟨op S⟩),
      (fib[(pulledCurveSection p s sec).vcomp maps(T₁, p, x, a, e₁), ⟨op S⟩].obj u).down.as =
        (fib[x.vcomp ((evaluationProductMorphism Y n₁ β₁).left.vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i))), ⟨op S⟩].obj
          u).down.as := by
    intro S u
    have hRHS : (fib[x.vcomp ((evaluationProductMorphism Y n₁ β₁).left.vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i))), ⟨op S⟩].obj
          u).down.as =
        (stableMapCurveMark i (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).1 ≫
          target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) := by
      letI := degreeStableMapProperty_isClosed Y n₁ β₁
      obtain ⟨g, η, hη⟩ := exists_inclFibre_obj_eq
        (F := (degreeStableMapProperty Y n₁ β₁).fullsubcategory) (fib[x, ⟨op S⟩].obj u)
      change (fib[schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i), ⟨op S⟩].obj
          (fib[(evaluationProductMorphism Y n₁ β₁).left, ⟨op S⟩].obj
            (fib[x, ⟨op S⟩].obj u))).down.as = _
      rw [schemeStackMap_point_down_as, ← hη]
      change pt (yoneda.obj (schemePower Y.over n₁).left)
          (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op S⟩).toFunctor.obj
            ((inclFibre S g).obj η)) ≫
          WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i = _
      rw [evaluationProductMorphism_onFamily Y n₁ β₁ S g η,
        show (schemePowerLift Y.over n₁
            (fun j => degreeEvaluationOver Y n₁ β₁ (Over.mk g) j η)).left ≫
            WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i =
          (degreeEvaluationOver Y n₁ β₁ (Over.mk g) i η).left from
          congrArg Over.Hom.left (schemePowerLift_proj Y.over n₁ _ i),
        degreeEvaluationOver_eq_markedMapMark Y n₁ β₁ (Over.mk g) i η, markedMapMark_left]
      rfl
    have hkc : (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u).iso.hom =
        (sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u) := by
      rw [twoFibreProductLift_app_obj_iso_hom]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom, Iso.symm_hom]
      simp
      exact (congrArg (fun f => 𝟙 _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)
    have hw' : (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
          (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.hom =
        (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫
          fib[a, ⟨op S⟩].map ((sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) ≫
          (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.hom := by
      have hkc' : (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u).iso.hom =
          (sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u) := hkc
      rw [twoFibreProductLift_app_obj_iso_hom]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      simp [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        hkc']
      change (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫ 𝟙 _ ≫
            fib[a, ⟨op S⟩].map ((sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) ≫
            (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.hom =
          (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫
            fib[a, ⟨op S⟩].map ((sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) ≫
            (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.hom
      rw [Category.id_comp]
    have hsec : (sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u) ≫
        (sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u) = 𝟙 _ :=
      congrArg (fun k => (k.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) sec.hom_inv_id
    have hεε : (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫
        (e₁.inv.as.app ⟨op S⟩).toNatTrans.app u = 𝟙 _ :=
      congrArg (fun k => (k.as.app ⟨op S⟩).toNatTrans.app u) e₁.hom_inv_id
    have hκ : (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
          (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.inv ≫
        (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u =
      (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv ≫
        fib[a, ⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) := by
      have key : (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫
          fib[a, ⟨op S⟩].map ((sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) =
        (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.hom ≫
          (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv := by
        rw [hw']
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      calc (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.inv ≫
          (e₁.hom.as.app ⟨op S⟩).toNatTrans.app u
          = (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
              (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.inv ≫
            (((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u ≫
              fib[a, ⟨op S⟩].map ((sec.hom.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))) ≫
              fib[a, ⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))) := by
            simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hsec]
            rw [show fib[a, ⟨op S⟩].map
                  (𝟙 (fib[Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, ⟨op S⟩].obj
                    (fib[p, ⟨op S⟩].obj u))) = 𝟙 _ from
                  CategoryTheory.Functor.map_id _ _]
            exact (congrArg (fun f => _ ≫ f) (Category.comp_id _)).symm
        _ = (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
              (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.inv ≫
            ((fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.hom ≫
              (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv ≫
              fib[a, ⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))) := by
            rw [key, Category.assoc]
        _ = (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv ≫
              fib[a, ⟨op S⟩].map ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u)) := by
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have e1 : (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
          (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom =
        (fib[μ₁.c, ⟨op S⟩].obj
            (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
              (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)))).val.section_.hom ≫
          (MarkedCurveSections.familyHom
            ((μ₁.comm.inv.as.app ⟨op S⟩).toNatTrans.app
              (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                  (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))))).left.hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            (((twoFibreProductComm T₁.p T₁.q).inv.as.app ⟨op S⟩).toNatTrans.app
              (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))))).left.hom :=
      congrArg (fun f => f.hom) (μ₁.point_eq T₁.p S
        (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
          (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)))
    have e2 : (μ₁.point a S (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))).hom =
        (fib[μ₁.c, ⟨op S⟩].obj
            (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a T₁.q, ⟨op S⟩].obj
              (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)))).val.section_.hom ≫
          (MarkedCurveSections.familyHom
            ((μ₁.comm.inv.as.app ⟨op S⟩).toNatTrans.app
              (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a T₁.q, ⟨op S⟩].obj
                (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))))).left.hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            (((twoFibreProductComm a T₁.q).inv.as.app ⟨op S⟩).toNatTrans.app
              (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))))).left.hom :=
      congrArg (fun f => f.hom) (μ₁.point_eq a S (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)))
    simp only [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      at e1 e2
    have hh : ((μ₁.family (fib[a, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))).marking i).hom =
        (μ₁.point a S (fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))).hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            (fib[a, ⟨op S⟩].map
              ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))))).left.hom :=
      congrArg (fun f => f.hom) (h S (fib[p, ⟨op S⟩].obj u)).symm
    have hε : ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom =
        ((μ₁.family (fib[a, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))).marking i).hom :=
      familyHom_marking_hom _ _
    have famcomp : ∀ {S' : Scheme.{0}} {X Y Z : MarkedCurveSections.Family n₁ S'}
        (φ : X ⟶ Y) (ψ : Y ⟶ Z),
        (MarkedCurveSections.familyHom (φ ≫ ψ)).left.hom =
          (MarkedCurveSections.familyHom φ).left.hom ≫
            (MarkedCurveSections.familyHom ψ).left.hom :=
      fun φ ψ => congrArg (fun f => f.left.hom) (familyHom_comp φ ψ)
    have hFFinv : (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            ((e₁.inv.as.app ⟨op S⟩).toNatTrans.app u))).left.hom = 𝟙 _ := by
      rw [← famcomp, ← CategoryTheory.Functor.map_comp, hεε,
        show fib[μ₁.b, ⟨op S⟩].map (𝟙 (fib[x.vcomp T₁.p, ⟨op S⟩].obj u)) = 𝟙 _ from
          CategoryTheory.Functor.map_id _ _, familyHom_id]
      rfl
    have hpointF : (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom =
        ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom ≫
          (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
            ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom := by
      calc (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
              (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom ≫
            (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
              ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom
          = (fib[μ₁.c, ⟨op S⟩].obj
                (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                  (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                    (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)))).val.section_.hom ≫
              (MarkedCurveSections.familyHom
                ((μ₁.comm.inv.as.app ⟨op S⟩).toNatTrans.app
                  (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                    (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                      (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                    (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)).iso.inv))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom := by
            rw [e1]
            simp only [Category.assoc]
        _ = (fib[μ₁.c, ⟨op S⟩].obj
                (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                  (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                    (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)))).val.section_.hom ≫
              (MarkedCurveSections.familyHom
                ((μ₁.comm.inv.as.app ⟨op S⟩).toNatTrans.app
                  (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                    (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                      (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv ≫
                  fib[a, ⟨op S⟩].map
                    ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))))).left.hom := by
            simp only [← famcomp, ← CategoryTheory.Functor.map_comp, hκ]
        _ = (fib[μ₁.c, ⟨op S⟩].obj
                (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                  (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                    (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u)))).val.section_.hom ≫
              (MarkedCurveSections.familyHom
                ((μ₁.comm.inv.as.app ⟨op S⟩).toNatTrans.app
                  (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} T₁.p T₁.q, ⟨op S⟩].obj
                    (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                      (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((fib[s, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u)).iso.inv))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                (fib[a, ⟨op S⟩].map
                  ((sec.inv.as.app ⟨op S⟩).toNatTrans.app (fib[p, ⟨op S⟩].obj u))))).left.hom := by
            rw [CategoryTheory.Functor.map_comp, famcomp]
        _ = ((μ₁.family (fib[a, ⟨op S⟩].obj (fib[p, ⟨op S⟩].obj u))).marking i).hom := by
            rw [hh, e2]
            simp only [Category.assoc]
            rfl
        _ = ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom := hε.symm
    have hpoint : (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom =
        ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom := by
      calc (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
              (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom
          = (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.inv.as.app ⟨op S⟩).toNatTrans.app u))).left.hom := by
            rw [hFFinv]
            exact (Category.comp_id _).symm
        _ = ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app u))).left.hom ≫
              (MarkedCurveSections.familyHom (fib[μ₁.b, ⟨op S⟩].map
                ((e₁.inv.as.app ⟨op S⟩).toNatTrans.app u))).left.hom := by
            rw [← Category.assoc, hpointF, Category.assoc]
        _ = ((μ₁.family (fib[T₁.p, ⟨op S⟩].obj (fib[x, ⟨op S⟩].obj u))).marking i).hom := by
            rw [hFFinv]
            exact Category.comp_id _
    have hvalue : yoneda.map (fib[T₁.theory.F, ⟨op S⟩].obj
          (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).down.as =
        (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
            (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom ≫
          (μ₁.total (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).hom ≫
          yoneda.map target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) :=
      μ₁.value S _
    have hL : yoneda.map (fib[(pulledCurveSection p s sec).vcomp
            maps(T₁, p, x, a, e₁), ⟨op S⟩].obj u).down.as =
        yoneda.map (stableMapCurveMark i (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).1 ≫
          yoneda.map target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) := by
      have hdef : (fib[(pulledCurveSection p s sec).vcomp
              maps(T₁, p, x, a, e₁), ⟨op S⟩].obj u).down.as =
          (fib[T₁.theory.F, ⟨op S⟩].obj
            (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
              (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).down.as := rfl
      calc yoneda.map (fib[(pulledCurveSection p s sec).vcomp
              maps(T₁, p, x, a, e₁), ⟨op S⟩].obj u).down.as
          = (μ₁.point T₁.p S (fib[pulledFamilyMap T₁.p T₁.q p x a e₁, ⟨op S⟩].obj
                (fib[pulledCurveSection p s sec, ⟨op S⟩].obj u))).hom ≫
              (μ₁.total (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).hom ≫
              yoneda.map target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) := by
            rw [hdef, hvalue]
        _ = yoneda.map (stableMapCurveMark i (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).1 ≫
              yoneda.map target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) := by
            rw [← Category.assoc, hpoint]
            exact congrArg
              (fun f => f ≫ yoneda.map target(Y, n₁, β₁,
                CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)))
              (μ₁.total_mark (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) i)
    have hR : yoneda.map (fib[x.vcomp ((evaluationProductMorphism Y n₁ β₁).left.vcomp
            (schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i))), ⟨op S⟩].obj
            u).down.as =
        yoneda.map (stableMapCurveMark i (CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u))).1 ≫
          yoneda.map target(Y, n₁, β₁, CoGrothendieck.mk S (fib[x, ⟨op S⟩].obj u)) := by
      rw [hRHS, CategoryTheory.Functor.map_comp]
    exact Functor.Faithful.map_injective (F := yoneda) (by rw [hL, hR])
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun u => HodgeAtoms.Stack.schemeStack_iso_mk (pointwise a.as.unop u))
      (fun φ => Discrete.hom_eq)))
    (by intro a b f; ext k; exact Discrete.hom_eq)⟩

end HodgeAtoms.Stack
