module
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_locally_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.def.stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing

section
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
/-- The object `z` of `Q`, sent along `f`. -/
local notation "at(" f "," z ")" => (CoGrothendieck.map (Over.Hom.left f)).obj z

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {Q D : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

private theorem gluedCurveOfPoint
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (S : Scheme.{0})
    (a : M(Y,n₁,β₁).X.toSchPseudofunctor.obj ⟨op S⟩)
    (b : M(Y,n₂,β₂).X.toSchPseudofunctor.obj ⟨op S⟩)
    (c : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op S⟩)
    (J : OneNodeGlued i₁ i₂ e ((stableMapFamily Y n₁ β₁).obj ⟨S,a⟩)
      ((stableMapFamily Y n₂ β₂).obj ⟨S,b⟩) ((stableMapFamily Y k β).obj ⟨S,c⟩))
    (hl : ∃ h, J.baseLeft.hom.left = eqToHom h) (hr : ∃ h, J.baseRight.hom.left = eqToHom h) :
    ∃ K : OneNodeCurveGlued i₁ i₂ e
      (μ₁.family (fib[T₁.p,⟨op S⟩].obj a))
      (μ₂.family (fib[T₂.p,⟨op S⟩].obj b))
      (μ.family (fib[T.p,⟨op S⟩].obj c)),
      K.left.left.hom = (μ₁.total ⟨S,a⟩).hom ≫ yoneda.map J.left ≫ (μ.total ⟨S,c⟩).inv ∧
      K.right.left.hom = (μ₂.total ⟨S,b⟩).hom ≫ yoneda.map J.right ≫ (μ.total ⟨S,c⟩).inv := by
  exact J.curveData hl hr
    (stableMapFamily_base ⟨S,a⟩) (stableMapFamily_base ⟨S,b⟩) (stableMapFamily_base ⟨S,c⟩)
    _ _ _ (μ₁.total ⟨S,a⟩) (μ₂.total ⟨S,b⟩) (μ.total ⟨S,c⟩) (μ₁.total_base ⟨S,a⟩) (μ₂.total_base ⟨S,b⟩) (μ.total_base ⟨S,c⟩)
    (μ₁.total_mark ⟨S,a⟩) (μ₂.total_mark ⟨S,b⟩) (μ.total_mark ⟨S,c⟩)

open Bicategory

private theorem gluedCurveSquare {A B A' B' : Scheme.{0}}
    {X X' Y Y' : Scheme.{0}ᵒᵖ ⥤ Type}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {a : A ⟶ A'} {b : B ⟶ B'}
    {s : X ≅ yoneda.obj A} {s' : X' ≅ yoneda.obj A'}
    {t : Y ≅ yoneda.obj B} {t' : Y' ≅ yoneda.obj B'}
    {l : A ⟶ B} {l' : A' ⟶ B'} {i : X ⟶ Y} {i' : X' ⟶ Y'}
    (hi : i = s.hom ≫ yoneda.map l ≫ t.inv) (hi' : i' = s'.hom ≫ yoneda.map l' ≫ t'.inv)
    (hf : f ≫ s'.hom = s.hom ≫ yoneda.map a)
    (hg : g ≫ t'.hom = t.hom ≫ yoneda.map b) (hl : l ≫ b = a ≫ l') :
    i ≫ g = f ≫ i' := by
  apply (cancel_mono t'.hom).mp
  simp only [hi, hi', Category.assoc, hg, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc f, hf, Category.assoc, ← yoneda.map_comp, hl, yoneda.map_comp]

public theorem gluedCellOfMaps
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    ∃ J : OneNodeCurveCutGluing (F := Q.X.toSchPseudofunctor) i₁ i₂ e
      ((show Q.X.toSchPseudofunctor ⟶ M(Y,n₁,β₁).X.toSchPseudofunctor from x.left) ≫ (T₁.p.vcomp μ₁.b)) ((show Q.X.toSchPseudofunctor ⟶ M(Y,n₂,β₂).X.toSchPseudofunctor from y.left) ≫ (T₂.p.vcomp μ₂.b))
      ((show Q.X.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor from g.left) ≫ (T.p.vcomp μ.b)), ∀ z,
      (J.glue z).left.left.hom = (μ₁.total at(x,z)).hom ≫ yoneda.map (G.glue z).left ≫ (μ.total at(g,z)).inv ∧
      (J.glue z).right.left.hom = (μ₂.total at(y,z)).hom ≫ yoneda.map (G.glue z).right ≫ (μ.total at(g,z)).inv := by
  choose j jl jr using fun (z : CoGrothendieck Q.X.toSchPseudofunctor) => gluedCurveOfPoint μ μ₁ μ₂ z.base at(x,z).fiber at(y,z).fiber
    at(g,z).fiber (G.glue z) (G.baseLeft z) (G.baseRight z)
  refine ⟨⟨j, fun {z w} f => ?_, fun {z w} f => ?_⟩, fun z => ⟨jl z,jr z⟩⟩
  · rw [coGrothendieck_map_comp_map, coGrothendieck_map_comp_map]
    exact gluedCurveSquare (jl z) (jl w) (μ₁.total_map ((CoGrothendieck.map x.left).map f))
      (μ.total_map ((CoGrothendieck.map g.left).map f)) (G.left_comm f)
  · rw [coGrothendieck_map_comp_map, coGrothendieck_map_comp_map]
    exact gluedCurveSquare (jr z) (jr w) (μ₂.total_map ((CoGrothendieck.map y.left).map f))
      (μ.total_map ((CoGrothendieck.map g.left).map f)) (G.right_comm f)

public theorem gluedCellTransport {F D : SchPseudofunctor.{0}} (q : F ⟶ D)
    {a : D ⟶ markedCurveStack.{0} n₁} {b : D ⟶ markedCurveStack.{0} n₂}
    {c : D ⟶ markedCurveStack.{0} k}
    {u : F ⟶ markedCurveStack.{0} n₁} {v : F ⟶ markedCurveStack.{0} n₂}
    (H : OneNodeCurveCutGluing i₁ i₂ e a b c) (α : u ⟶ q ≫ a) (β : v ⟶ q ≫ b) :
    ∃ J : OneNodeCurveCutGluing i₁ i₂ e u v (q ≫ c), ∀ z,
      (J.glue z).left = familyHom ((α.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) ≫
        (H.glue ((CoGrothendieck.map q).obj z)).left ∧
      (J.glue z).right = familyHom ((β.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) ≫
        (H.glue ((CoGrothendieck.map q).obj z)).right := by
  choose j jl jr using fun (z : CoGrothendieck F) =>
    (H.glue ((CoGrothendieck.map q).obj z)).transportPieces
      (((ShrinkHoms.inverse _).map ((α.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom.iso)
      (((ShrinkHoms.inverse _).map ((β.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom.iso)
  refine ⟨⟨j, fun {z w} f => ?_, fun {z w} f => ?_⟩, fun z => ⟨jl z,jr z⟩⟩
  · rw [jl z, jl w, coGrothendieck_map_comp_map]
    have h := HodgeAtoms.markedCurveTotalMap_cell α f
    rw [coGrothendieck_map_comp_map q, Stack.markedCurveTotalMap_def, Stack.markedCurveTotalMap_def] at h
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (H.left_comm ((CoGrothendieck.map q).map f))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (H.glue ((CoGrothendieck.map q).obj w)).left.left.hom) h.symm).trans (Category.assoc _ _ _))))
  · rw [jr z, jr w, coGrothendieck_map_comp_map]
    have h := HodgeAtoms.markedCurveTotalMap_cell β f
    rw [coGrothendieck_map_comp_map q, Stack.markedCurveTotalMap_def, Stack.markedCurveTotalMap_def] at h
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (H.right_comm ((CoGrothendieck.map q).map f))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (H.glue ((CoGrothendieck.map q).obj w)).right.left.hom) h.symm).trans (Category.assoc _ _ _))))

public theorem gluedCellLift {K U V B : SchPseudofunctor.{0}}
    {S : Scheme.{0}} (b : B ⟶ markedCurveStack.{0} k) (s : B ⟶ (schemeStack S).toSchPseudofunctor)
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (g : K ⟶ U) (p : U ⟶ B) (q : K ⟶ V) (r : V ⟶ B)
    (ε : g ≫ p ≫ b ≅ q ≫ r ≫ b) (hs : Nonempty ((g ≫ p) ≫ s ≅ (q ≫ r) ≫ s)) :
    ∃ c : g ≫ p ≅ q ≫ r, ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : K.obj T),
      fib[b,T].map ((c.hom.as.app T).toNatTrans.app z) = (ε.hom.as.app T).toNatTrans.app z := by
  obtain ⟨c,hc⟩ := exists_iso_of_product_over_scheme b s h (g ≫ p) (q ≫ r)
    (α_ g p b ≪≫ ε ≪≫ (α_ q r b).symm) hs
  exact ⟨c, fun T z => (hc T z).trans ((Category.id_comp _).trans (Category.comp_id _))⟩

public theorem gluedCellCompare {S : Scheme.{0}} {n k : ℕ}
    {X X' : Family n S} {A B : Family k S} {P Q : Scheme.{0}}
    (l : (familyOf X).space ⟶ (familyOf A).space)
    (l' : (familyOf X').space ⟶ (familyOf B).space)
    (s : (familyOf X).space.left.obj ≅ yoneda.obj P)
    (t : (familyOf A).space.left.obj ≅ yoneda.obj Q) (f : P ⟶ Q)
    (u v : X ⟶ X') (a b : A ⟶ B)
    (hl : l.left.hom = s.hom ≫ yoneda.map f ≫ t.inv)
    (he : l ≫ familyHom b = familyHom v ≫ l') (hu : v = u) (ha : a = b) :
    s.inv ≫ (familyHom u).left.hom ≫ l'.left.hom =
      yoneda.map f ≫ t.inv ≫ (familyHom a).left.hom := by
  subst v a
  have h : l.left.hom ≫ (familyHom b).left.hom = (familyHom u).left.hom ≫ l'.left.hom :=
    congrArg (fun m => m.left.hom) he
  rw [← h, hl, ← Category.assoc, s.inv_hom_id_assoc, Category.assoc]

end HodgeAtoms.Stack
