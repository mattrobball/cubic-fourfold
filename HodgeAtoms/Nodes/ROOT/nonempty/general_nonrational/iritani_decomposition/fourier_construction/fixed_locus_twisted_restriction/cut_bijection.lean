module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_induction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.has_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_step_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.real_value
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
set_option cleanup.letToHave false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))


open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ j p

/-- Retain the bijection on the initial marks of the ordered
gluing after pullback. This strengthens cut induction so the initial
curve can be relabelled over its actual prestable base. -/
theorem bigJFixed_cut_bijection {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [AlgebraicGeometry.IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
  {Z : StackOver S} (ι : StackOver.Hom Z (OnBase X))
  (law :
    ∀ (n k : ℕ) (m : Fin (n+1) → ℕ) {W : Fin (n+1) → SmoothProjectiveComplexVariety}
      {f : ∀ i, (W i).over ⟶ Y.over} (β : ∀ i, H₂(W i)) (_u : Fin n ↪ Fin (m 0))
      (_v : ∀ j : Fin n, Fin (m j.succ)) (c : Fin k → Fin (n+1)) (_a : ∀ i, Fin (m (c i)))
      (_x : ∀ i, StackOver.Hom Z M(W i,m i,β i)) {δ₀ : H₂(Y)} (_g : StackOver.Hom Z M(Y,k,δ₀)), Prop)
  (seed :
    ∀ (k : ℕ) (m : Fin 1 → ℕ),
    let W := Fin.cons (n := 0) (α := fun _ : Fin 1 => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := 0) (α := fun i => (W i).over ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin 0 ↪ Fin (m 0)) (v : ∀ w : Fin 0, Fin (m w.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (x : ∀ i, StackOver.Hom Z M(W i,m i,β i)) {d : H₂(Y)} (g : StackOver.Hom Z M(Y,k,d))
    (ρ : Fin k ≃ Fin (m 0))
    (_hρ : ∀ l, (⟨c l,a l⟩ : Σ i, Fin (m i)) = ⟨0,ρ l⟩),
    let x₁ := g
    let x₂ := x 0
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    (∃ u : L ⋙ stableMapCurve Y k d ≅ R ⋙ stableMapCurve (W 0) (m 0) (β 0),
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily (W 0) (m 0) (β 0)).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ (f 0).left =
        ((stableMapFamily Y k d).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1)) →
    law 0 k m (W := W) (f := f) β u v c a x g)
  (append :
    ∀ (n k h : ℕ) (m : Fin (n+2) → ℕ)
      {d d' : H₂(Y)} (g : StackOver.Hom Z M(Y,k,d)) (g' : StackOver.Hom Z M(Y,h,d')),
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F
      (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    ∀ (β : ∀ i, H₂(W i)) (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
      (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
      (x : ∀ i, StackOver.Hom Z M(W i,m i,β i)),
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∀ (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      -- the node of the prefix is the last node of the centre
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ →
      -- the other marks of the prefix and of the last piece are the marks of the whole
      (∀ t : {t // t ≠ l},
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩) →
      (∀ t : {t // t ≠ v (Fin.last n)},
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩) →
      -- the one-node gluing of the prefix with the last piece
      OneNodeCutGluing Y (β₂ := β (Fin.last (n+1))) l (v (Fin.last n)) e g'
        (x (Fin.last (n+1))) g →
      (∀ j, Nonempty Cell(Z.X,schemeStack Y.scheme;
          g'.left.vcomp ev(Y,h,d',𝟙 Y.over,j),
          (x (C j).castSucc).left.vcomp
            ev(W (C j).castSucc,m (C j).castSucc,β (C j).castSucc,f (C j).castSucc,A j))) →
      law n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
        (fun i => β i.castSucc) U V C A (fun i => x i.castSucc) g' →
      law (n+1) k m (W := W) (f := f) β u v c a x g) :
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ i, i ∉ Set.range u → (marks i).card = 1) →
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    let slots : Fin n ↪ Fin (N 0) := ⟨fun j => (u j).castSucc,
      fun _ _ h => u.injective (Fin.castSucc_injective _ h)⟩
    let tips : ∀ j : Fin n, Fin (N j.succ) := fun j => Fin.last (k j)
    let h := h₀+1
    ∃ (part : Fin h → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code ((marks (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    law n h N (W := W) (f := inc) δ slots tips part lab
      (fun i => atQ(ι,real(X,W i,N i,δ i,proj i))) atQ(ι,real(X,Y,h,total,α)) := by
  -- Follow bigJFixed_cut_induction, retaining the equivalence supplied by the single piece.
  intro marks k free W inc N δ Q hQQ proj slots tips h
  let Motive :
    ∀ (n k : ℕ) (m : Fin (n+1) → ℕ),
    ∀ {W : Fin (n+1) → SmoothProjectiveComplexVariety} {f : ∀ i, (W i).over ⟶ Y.over},
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (_u : Fin n ↪ Fin (m 0)) (_v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (_a : ∀ j, Fin (m (c j))),
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X.val ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    let totalDeg := ∑ i, d i
    let R := degreeStableMapProperty Y k totalDeg
    let _hR := degreeStableMapProperty_isClosed Y k totalDeg
    ∀ αG : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map αG
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ _b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      Prop := fun l k m {W f} β u v c a p α _ =>
        law l k m (W := W) (f := f) β u v c a
          (fun i => atQ(ι,real(X,W i,m i,β i,p i))) atQ(ι,real(X,Y,k,_,α))

  refine And.elim ?_ (bigJFixed_ordered_induction f u σ d β total X p q α tag lift glued eq
    Motive ?_ ?_ free)
  rotate_left
  · intro k m W f' β u v c a _ _ _ _ Q p L pieces r d _ totalDeg R hR αG J G b _ h hsingle
    obtain ⟨ρ,e,hρ,he,_,_,hm,hn⟩ := hsingle
    refine seed k m β u v c a (fun i => atQ(ι,real(X,W i,m i,β i,p i)))
      atQ(ι,real(X,Y,k,totalDeg,αG)) ρ hρ ?_
    refine bigJFixed_family_test (Y := Y) (F := W 0) (δ := totalDeg) (β := β 0)
      (f' 0) X αG (p 0) ρ e hn ?_ ?_ hm ι
    · intro x
      rw [he]
      exact (h x).2.1 0
    · intro x
      rw [he]
      exact (h x).2.2.1 0

  · intro n k m W fs β u v c a _ha _hu _hv _full Q p L pieces r d hnode totalDeg R _hR αG J G b
      bnat bprop M U V h C A l e hinj hUne hVne hfull hl hinl hinr B δ Rpre _hP α J' G' b' b'nat
      b'prop cut hgL hgR ih
    obtain ⟨cutQ,-⟩ := cut.exists_pull ι atQ(ι,real(X,Y,h,δ,α))
      atQ(ι,real(X,W (Fin.last (n+1)),m (Fin.last (n+1)),β (Fin.last (n+1)),p (Fin.last (n+1))))
      atQ(ι,real(X,Y,k,totalDeg,αG)) rfl rfl rfl
    refine append n k h m atQ(ι,real(X,Y,k,totalDeg,αG)) atQ(ι,real(X,Y,h,δ,α))
      β u v c a (fun i => atQ(ι,real(X,W i,m i,β i,p i))) C A l e hl hinl hinr cutQ ?_ ih
    have vals : (∀ (t : Fin h) (T : Scheme.{0}) (q : (OnBase X).X.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj Y.scheme) (fib[(real(X,Y,h,δ,α)).left.vcomp ev(Y,h,δ,𝟙 Y.over,t),⟨op T⟩].obj q) =
        pt (yoneda.obj Y.scheme) (fib[(real(X,W (C t).castSucc,m (C t).castSucc,β (C t).castSucc,p (C t).castSucc)).left.vcomp
          ev(W (C t).castSucc,m (C t).castSucc,β (C t).castSucc,fs (C t).castSucc,A t),
            ⟨op T⟩].obj q)) := by
      intro t T q
      obtain ⟨s, ξ, rfl⟩ := Stack.exists_inclFibre_obj_eq q
      obtain ⟨-, -, hmap, -, hmark, -⟩ := b'prop ⟨Over.mk s, ξ⟩
      refine (Stack.bigJFixed_real_value Y Y (𝟙 Y.over) h δ t X α T s ξ).trans (Eq.trans ?_
        (Stack.bigJFixed_real_value Y (W (C t).castSucc) (fs (C t).castSucc) (m (C t).castSucc)
          (β (C t).castSucc) (A t) X (p (C t).castSucc) T s ξ).symm)
      have e1 := hmark t
      have e2 := hmap (C t)
      have e3 : (G' ⟨Over.mk s, ξ⟩).curve.marking t ≫ (G' ⟨Over.mk s, ξ⟩).map ≫
            pullback.fst Y.structureMap s =
          (B ⟨Over.mk s, ξ⟩ (C t)).curve.marking (A t) ≫ (B ⟨Over.mk s, ξ⟩ (C t)).map ≫
            pullback.fst (W (C t).castSucc).structureMap s ≫ (fs (C t).castSucc).left :=
        (congrArg (fun φ => φ ≫ (G' ⟨Over.mk s, ξ⟩).map ≫ pullback.fst Y.structureMap s)
          e1.symm).trans ((Category.assoc _ _ _).trans
            (congrArg (fun φ => (B ⟨Over.mk s, ξ⟩ (C t)).curve.marking (A t) ≫ φ) e2))
      exact (congrArg (fun φ => (G' ⟨Over.mk s, ξ⟩).curve.marking t ≫ (G' ⟨Over.mk s, ξ⟩).map ≫ φ)
        (Category.comp_id (pullback.fst Y.structureMap s))).trans e3
    exact fun t => bigJFixed_cell_of_values _ _
      (fun T z => vals t T (fib[ι.left,⟨op T⟩].obj z))
  · intro he rest
    obtain ⟨αG,hα,part,lab,ho,hf,ha,b,ht⟩ := rest
    clear eq glued
    subst total
    obtain rfl := eq_of_heq hα
    exact ⟨part,lab,ho,hf,ha,ht⟩

end HodgeAtoms.Stack
