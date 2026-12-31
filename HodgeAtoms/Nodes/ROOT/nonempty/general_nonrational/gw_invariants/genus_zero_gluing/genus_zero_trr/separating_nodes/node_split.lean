module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_singular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»

/-! # The singular points of a stable map over an algebraically closed field are nodes -/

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
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)
/-- The point of a map from `Spec K` to the universal curve is a smooth point of its curve. -/
local notation "Smooth(" A "," V "," W "," r "," μ "," t ")" =>
  (SectionStack.point A (CoGrothendieck.mk W val(μ,W,idt(W,r)))).1 t ∈
    (stableMapCurveBase ((CoGrothendieck.map (StableMapMarkedCotangentPresentation.π V)).obj
      (CoGrothendieck.mk W val(μ,W,idt(W,r))))).smoothLocus

/-- Smooth points do not depend on the identification of the base. -/
theorem mem_smoothLocus_comp_iso {X S T : Scheme.{0}} (f : X ⟶ S) (i : S ⟶ T) [IsIso i]
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ i)] (x : X) :
    x ∈ (f ≫ i).smoothLocus ↔ x ∈ f.smoothLocus := by
  have sq : IsPullback (𝟙 X) f (f ≫ i) i := IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inr inferInstance)]
  rfl

/-- A point of a base change is smooth if its image is a smooth point. -/
theorem mem_smoothLocus_pullback {X S T Z P : Scheme.{0}} (f : X ⟶ S) (s : T ⟶ S) [LocallyOfFinitePresentation f]
    [Flat f] (m : Z ⟶ P) (l : P ⟶ pullback f s) (q : Z ⟶ X) (h : (m ≫ l) ≫ pullback.fst f s = q) (t : Z)
    (ht : q t ∈ f.smoothLocus) : l (m t) ∈ (pullback.snd f s).smoothLocus := by
  subst h
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (IsPullback.of_hasPullback f s)
    (.inl inferInstance)]
  exact ht

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k}

/-- **The point where two families are glued is singular**: over a geometric point of the base it is not a smooth point
of the glued curve. -/
theorem OneNodeGlued.glued_notMem_smoothLocus {P : Fam(Y,n₁)} {Q : Fam(Y,n₂)} {D : Fam(Y,k)}
    (g : OneNodeGlued i₁ i₂ e P Q D) {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ D.base.left)
    (t : Spec (.of K)) :
    (s ≫ g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking i₁ ≫ g.left) t ∉
      D.fiber.of.obj.curve.toBase.smoothLocus := by
  obtain ⟨l, r, c, -, -, h⟩ := qrrFibreLift Y g (𝟙 D) s
  have ns := qrrNodeNotSmooth c t
  have h0 : l ≫ pullback.fst D.fiber.of.obj.curve.toBase s = pullback.fst _ _ ≫ g.left := by
    rw [markedMapCurveMap_id, Category.comp_id] at h
    exact h
  have m := P.fiber.of.obj.curve.pullback_marking_fst ((s ≫ (𝟙 D : D ⟶ D).base.left) ≫ g.baseLeft.inv.left) i₁
  have hid : (𝟙 D : D ⟶ D).base.left = 𝟙 _ := rfl
  have eq : ((P.fiber.of.obj.pullback ((s ≫ (𝟙 D : D ⟶ D).base.left) ≫ g.baseLeft.inv.left)).curve.marking i₁ ≫ l) ≫
      pullback.fst D.fiber.of.obj.curve.toBase s =
      s ≫ g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking i₁ ≫ g.left := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h0).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.left) m).trans ?_)))
    rw [hid, Category.comp_id]
    simp only [Category.assoc]
  exact fun hx => ns (mem_smoothLocus_pullback D.fiber.of.obj.curve.toBase s _ l _ eq t hx)

/-- **The singular points of a stable map are nodes.** Let `μ` be a point of the universal curve over an algebraically
closed field that is not a smooth point of its curve. Then `μ` is the node of a gluing. The marks are distributed over the
two pieces by a set `J`; the two pieces can be taken in either order and their marks numbered in any way. -/
theorem exists_isNode_of_notMem_smoothLocus {K : Type} [Field K] [IsAlgClosed K] {r : Spec (.of K) ⟶ S₀}
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (μ : StackOver.Hom (schemeOverStack (Over.mk r)) U(V,M(Y,k,β))) (t : Spec (.of K))
    (ht : ¬ Smooth(A,V,(Spec (.of K)),r,μ.left,t)) :
    ∃ J : Set (Fin k), ∀ J' : Set (Fin k), J' = J ∨ J' = Jᶜ → ∀ {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
      (e : OneNodeMarks i₁ i₂ ≃ Fin k), (∀ j, e (.inl j) ∈ J') → (∀ j, e (.inr j) ∉ J') →
      ∃ (δ₁ δ₂ : H₂(Y)) (x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁))
        (y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂))
        (g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)) (G : OneNodeCutGluing Y i₁ i₂ e x y g),
        G.IsNode V μ.left := by
  let W : Scheme.{0} := Spec (.of K)
  let o : V.U.toSchPseudofunctor.obj ⟨op W⟩ := val(μ.left,W,idt(W,r))
  let d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op W⟩ := val(V.π,W,o)
  let D := (stableMapFamily Y k β).obj at(W,d)
  have hD : D.base.left = W := stableMapFamily_base at(W,d)
  let x : D.fiber.of.obj.curve.total := (A.point at(W,o)).1 t
  have hx : x ∉ D.fiber.of.obj.curve.toBase.smoothLocus := fun h =>
    ht ((mem_smoothLocus_comp_iso D.fiber.of.obj.curve.toBase (eqToHom hD) x).2 h)
  obtain ⟨J, hJ⟩ := exists_split_of_family D hD (degreeStableMapProperty_stable d.1.fiber.property) x hx
  refine ⟨J, fun J' h n₁ n₂ i₁ i₂ e a b => ?_⟩
  obtain ⟨P₁, P₂, gl, s₁, s₂, node⟩ := hJ J' h i₁ i₂ e a b
  have hr : M(Y,k,β).str d = r := (StackOver.Hom.str_app μ W idt(W,r)).trans (Category.id_comp r)
  refine exists_isNode_of_glued V A hA μ.left hr P₁ P₂ s₁ s₂ gl ?_
  have gen {A B C E : Scheme.{0}} (e₁ : W ⟶ A) (j : A ⟶ B) (m : B ⟶ C) (l : C ⟶ E) (q : E ⟶ A) (e₂ : A ⟶ W)
      (j' : B ⟶ A) (h₁ : (m ≫ l) ≫ q = j') (h₂ : j ≫ j' = 𝟙 A) (h₃ : e₁ ≫ e₂ = 𝟙 W) :
      ((e₁ ≫ j) ≫ m ≫ l) ≫ q ≫ e₂ = 𝟙 W := by
    have h₄ : ((e₁ ≫ j) ≫ m ≫ l) ≫ q ≫ e₂ = e₁ ≫ (j ≫ ((m ≫ l) ≫ q)) ≫ e₂ := by simp only [Category.assoc]
    rw [h₄, h₁, h₂, Category.id_comp, h₃]
  refine eq_of_apply_closedPoint_eq_of_comp_eq_id (p := stableMapCurveBase at(W,d)) (A.point at(W,o)).2
    (gen (eqToHom hD.symm) gl.baseLeft.inv.left (P₁.fiber.of.obj.curve.marking i₁) gl.left
      D.fiber.of.obj.curve.toBase (eqToHom hD) gl.baseLeft.hom.left ?_
      (congrArg (·.left) gl.baseLeft.inv_hom_id) (by rw [eqToHom_trans, eqToHom_refl])) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) gl.left_base).trans ((Category.assoc _ _ _).symm.trans ?_))
    rw [PointedPrestableFamily.marking_comp_toBase, Category.id_comp]
  · refine (congrArg (fun z => (A.point at(W,o)).1 z) (Subsingleton.elim _ t)).trans
      ((node (eqToHom hD.symm (IsLocalRing.closedPoint K))).symm.trans ?_)
    exact (Scheme.Hom.comp_apply (eqToHom hD.symm) (gl.baseLeft.inv.left ≫ P₁.fiber.of.obj.curve.marking i₁ ≫ gl.left)
      (IsLocalRing.closedPoint K)).symm.trans (congrArg (fun m : W ⟶ D.fiber.of.obj.curve.total =>
        m (IsLocalRing.closedPoint K)) (Category.assoc _ _ _).symm)

/-- **Nodes are singular points.** A point of the universal curve over an algebraically closed field that is the node of a
gluing is not a smooth point of its curve. -/
theorem OneNodeCutGluing.IsNode.notMem_smoothLocus {K : Type} [Field K] [IsAlgClosed K] {r : Spec (.of K) ⟶ S₀}
    {δ₁ δ₂ : H₂(Y)} {x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁)}
    {y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂)}
    {g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)} {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {V : StableMapMarkedCotangentPresentation Y k β hM}
    {μ : StackInGroupoids.Hom (schemeOverStack (Over.mk r)).X V.U} (h : G.IsNode V μ)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1) (t : Spec (.of K)) :
    ¬ Smooth(A,V,(Spec (.of K)),r,μ,t) := by
  let W : Scheme.{0} := Spec (.of K)
  obtain ⟨-, P₁, P₂, gl, -, -, node⟩ := h.exists_glued A hA
  let d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op W⟩ := val(V.π,W,val(μ,W,idt(W,r)))
  let D := (stableMapFamily Y k β).obj at(W,d)
  have hD : D.base.left = W := stableMapFamily_base at(W,d)
  intro hx
  have hx' := (mem_smoothLocus_comp_iso D.fiber.of.obj.curve.toBase (eqToHom hD) _).1 hx
  refine gl.glued_notMem_smoothLocus (eqToHom hD.symm) t ?_
  exact (congrArg (fun m : W ⟶ D.fiber.of.obj.curve.total => m t ∈ D.fiber.of.obj.curve.toBase.smoothLocus)
    (node.trans (Category.assoc _ _ _))).mp hx'

end HodgeAtoms
