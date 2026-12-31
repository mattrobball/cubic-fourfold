module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_induction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_marks_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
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

/-- Induct on the actual family on the ordered matching. The induction
keeps the inclusion maps of the prefix and the last arm and all surviving
markings, so a motive can compare the restrictions along each cut. -/
theorem bigJFixed_ordered_induction {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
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
    (Motive :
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
      Prop)
    (single :
    ∀ (k : ℕ) (m : Fin 1 → ℕ),
    let W := Fin.cons (n := 0) (α := fun _ : Fin 1 => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := 0) (α := fun i => (W i).over ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin 0 ↪ Fin (m 0)) (v : ∀ w : Fin 0, Fin (m w.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (_ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (_hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (_hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (_full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin 0, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩),
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X.val ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    (∀ x w, (pieces x 0).curve.marking (u w) ≫ (pieces x 0).map ≫ pullback.fst _ _ ≫ (f 0).left =
      (pieces x w.succ).curve.marking (v w) ≫ (pieces x w.succ).map ≫ pullback.fst _ _ ≫ (f w.succ).left) →
    let totalDeg := ∑ i, d i
    let R := degreeStableMapProperty Y k totalDeg
    let _hR := degreeStableMapProperty_isClosed Y k totalDeg
    ∀ αG : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map αG
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap R (J.map h) = r h i ≫ b y i) →
      (∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (pieces x 0).curve.marking (u w) ≫ b x 0 =
          (pieces x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (pieces x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (u w) ≫ f 0 =
          (pieces x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i) →
    (∃ (e : Fin k ≃ Fin (m 0)) (i : ∀ x, (pieces x 0).curve.total ≅ (G x).curve.total),
      (∀ j, (⟨c j,a j⟩ : Σ w, Fin (m w)) = ⟨0,e j⟩) ∧
      (∀ x, (i x).hom = b x 0) ∧ (∀ x, IsIso (b x 0)) ∧
      (∀ x j, (pieces x 0).curve.marking (e j) ≫ (i x).hom = (G x).curve.marking j) ∧
      (∀ x j, (G x).curve.marking j ≫ (i x).inv = (pieces x 0).curve.marking (e j)) ∧
      (∀ {x y} (h : x ⟶ y), (i x).inv ≫ r h 0 =
        markedMapTotalCurveMap R (J.map h) ≫ (i y).inv)) →
    Motive 0 k m (W := W) (f := f) β u v c a p αG b)
    (step :
    ∀ (n k : ℕ) (m : Fin (n+2) → ℕ),
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (_ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (_hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (_hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (_full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin (n+1), (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩),
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X.val ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.val.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    (∀ x w, (pieces x 0).curve.marking (u w) ≫ (pieces x 0).map ≫ pullback.fst _ _ ≫ (f 0).left =
      (pieces x w.succ).curve.marking (v w) ≫ (pieces x w.succ).map ≫ pullback.fst _ _ ≫ (f w.succ).left) →
    let totalDeg := ∑ i, d i
    let R := degreeStableMapProperty Y k totalDeg
    let _hR := degreeStableMapProperty_isClosed Y k totalDeg
    ∀ αG : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map αG
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap R (J.map h) = r h i ≫ b y i) →
      (∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (pieces x 0).curve.marking (u w) ≫ b x 0 =
          (pieces x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (pieces x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (u w) ≫ f 0 =
          (pieces x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i) →
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∀ (h : ℕ) (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      Function.Injective (fun j => (⟨C j,A j⟩ : Σ i, Fin (M i))) →
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨0,U w⟩) →
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨w.succ,V w⟩) →
      (∀ i (y : Fin (M i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨C j,A j⟩) ∨
        (∃ w, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨0,U w⟩) ∨
        ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨w.succ,V w⟩) →
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ →
      (∀ t : {t // t ≠ l}, let w := e (.inl t)
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) →
      (∀ t : {t // t ≠ v (Fin.last n)}, let w := e (.inr t)
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) →
    let B := fun x (i : Fin (n+1)) => pieces x i.castSucc
    let δ := ∑ i : Fin (n+1), d i.castSucc
    let Rpre := degreeStableMapProperty Y h δ
    let _hP := degreeStableMapProperty_isClosed Y h δ
    ∀ α : X.val ⟶ Rpre.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ b' : ∀ x i, (B x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b' x i ≫ markedMapTotalCurveMap Rpre (J.map h) = r h i.castSucc ≫ b' y i) →
      (∀ x, (∀ i, IsClosedImmersion (b' x i)) ∧
        (∀ i, b' x i ≫ (G x).curve.toBase = (B x i).curve.toBase) ∧
        (∀ i, b' x i ≫ (G x).map ≫ pullback.fst _ _ = (B x i).map ≫ pullback.fst _ _ ≫ (f i.castSucc).left) ∧
        (∀ w, (B x 0).curve.marking (U w) ≫ b' x 0 =
          (B x w.succ).curve.marking (V w) ≫ b' x w.succ) ∧
        (∀ j, (B x (C j)).curve.marking (A j) ≫ b' x (C j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (B x i).curve.total ⟶ Z),
        (∀ w, (B x 0).curve.marking (U w) ≫ f 0 =
          (B x w.succ).curve.marking (V w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b' x i ≫ l = f i) →
      ∀ (cut : OneNodeCutGluing Y (Q := OnBase X)
        (β₁ := δ) (β₂ := β (Fin.last (n+1))) (β := totalDeg) l (v (Fin.last n)) e
        real(X,Y,h,δ,α) real(X,Y,m (Fin.last (n+1)),β (Fin.last (n+1)),p (Fin.last (n+1)))
        real(X,Y,k,totalDeg,αG)),
      (∀ z, ∃ a : ((Pseudofunctor.CoGrothendieck.map α).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total ⟶
          ((Pseudofunctor.CoGrothendieck.map αG).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total,
        HEq (cut.glue z).left a ∧ ∀ i, b' ((sliceExtensionTotalComparison X.val).obj z) i ≫ a =
          b ((sliceExtensionTotalComparison X.val).obj z) i.castSucc) →
      (∀ z, HEq (cut.glue z).right (b ((sliceExtensionTotalComparison X.val).obj z) (Fin.last (n+1)))) →
    Motive n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
      (fun i => β i.castSucc) U V C A (fun i => p i.castSucc) α b' →
    Motive (n+1) k m (W := W) (f := f) β u v c a p αG b) :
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
    let L := fun i => Pseudofunctor.CoGrothendieck.map (proj i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
    let P := degreeStableMapProperty Y h (∑ i : Fin (n+1), ds i)
    let _hYY := degreeStableMapProperty_isClosed Y h (∑ i : Fin (n+1), ds i)
    (∑ i : Fin (n+1), ds i) = total ∧
    ∃ αG : X.val ⟶ P.fullsubcategory, HEq αG α ∧
    let J := Pseudofunctor.CoGrothendieck.map αG
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∃ (part : Fin h → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code ((marks (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    ∃ b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      Motive n h N (W := W) (f := inc) δ slots tips part lab proj αG b := by
  intro marks k free W inc N δ Q hQQ proj slots tips h L pieces ds P hYY
  have sum : ∑ i : Fin (n+1), ds i = total := by
    rw [← eq,Fin.sum_univ_succ]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun j _ => ?_
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (𝟙 Y.over))
      (β j) = β j
    rw [complexAnalytification.map_id, IntegralKronecker.integralHomologyMap_id]
    rfl
  clear eq
  subst total
  obtain ⟨part,lab,ho,hm,ha,hj,hu,hv,full⟩ := bigJFixed_ordered_marks u σ free
  refine ⟨rfl,α,HEq.rfl,part,lab,ho,hm,ha,?_⟩
  have H := (bigJFixed_isOrderedGluing_iff f u σ d β _ X p q α tag lift).mp glued
  extract_lets -descend at H
  obtain ⟨A,a,objects,_,_,_,_,_,nat⟩ := H
  extract_lets -descend at nat
  obtain ⟨proj',e₀,e₁,b',eb,hb⟩ := nat
  have ep : proj' = proj := by
    funext j
    cases j using Fin.cases with
    | zero => exact eq_of_heq e₀
    | succ j => exact eq_of_heq (e₁ j)
  subst proj'
  let J := Pseudofunctor.CoGrothendieck.map α
  let G := fun x => (J.obj x).fiber.obj.of.obj
  let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
  let t := Fin.cons (α := fun j => V j ⟶ Y.over) f (fun _ => 𝟙 Y.over)
  let z := fun j => (⟨V j,t j⟩ : Σ D : Over S, D ⟶ Y.over)
  let z' := fun j => (⟨(W j).over,inc j⟩ : Σ D : Over S, D ⟶ Y.over)
  have ez : z = z' := by funext j; cases j using Fin.cases <;> rfl
  let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
  have gl (x : X.val.CoGrothendieck) :
      (∀ i, IsClosedImmersion (b' x i)) ∧
        (∀ i, b' x i ≫ (G x).curve.toBase = (pieces x i).curve.toBase) ∧
        (∀ i, b' x i ≫ (G x).map ≫ pullback.fst _ _ = (pieces x i).map ≫ pullback.fst _ _ ≫ (inc i).left) ∧
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ b' x 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ b' x w.succ) ∧
        (∀ j, (pieces x (part j)).curve.marking (lab j) ≫ b' x (part j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (pieces x i).curve.total ⟶ Z),
        (∀ w, (pieces x 0).curve.marking (slots w) ≫ f 0 =
          (pieces x w.succ).curve.marking (tips w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b' x i ≫ l = f i := by
    obtain ⟨e,ej,part',lab',ho',hm',ha',_,cl,base,target,node,mark,push,_⟩ := objects x
    let code' := fun a => (⟨part' a,lab' a⟩ : Σ j, Fin (N j))
    have ec : code' = code := bigJFixed_ordered_marks_unique u σ code' code
      (ho'.trans ho.symm) (fun a h => (hm' a h).trans (hm a h).symm)
      (fun j a => (ha' j a).trans (ha j a).symm)
    refine bigJFixed_ordered_reindex Y N slots tips x.base (J.obj x).fiber.obj
      z z' code' code (A x) (fun j => ((L j).obj x).fiber.obj) (a x) (b' x)
      ez ec ?_ (eb x) ⟨cl,base,target,node,mark,push⟩
    intro j
    cases j using Fin.cases with
    | zero => exact heq_of_eq e
    | succ j => exact heq_of_eq (ej j)
  have hit (x : X.val.CoGrothendieck) (j : Fin n) :
      (pieces x 0).curve.marking (slots j) ≫ (pieces x 0).map ≫ pullback.fst _ _ ≫ (inc 0).left =
      (pieces x j.succ).curve.marking (tips j) ≫ (pieces x j.succ).map ≫ pullback.fst _ _ ≫
        (inc j.succ).left := by
    have he := (gl x).2.2.1
    rw [← he,← he,← Category.assoc,← Category.assoc,(gl x).2.2.2.1 j]
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  exact ⟨b',bigJFixed_projected_deck_elim F Y X f Motive single step n h N δ slots tips
    part lab hj hu hv full proj hit α b' hb gl⟩

end HodgeAtoms
