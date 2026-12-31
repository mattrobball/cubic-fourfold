module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_binary_deck_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_induction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_induction
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open AlgebraicTopology.Singular
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p


/-- The successor case retains the prefix labels, their gluing and the actual one-node cut. -/
def bigJFixed_ProjectedDeckStep (F Y : SmoothProjectiveComplexVariety)
    (X : FppfSliceStack S) (inc : F.over ⟶ Y.over)
    (P : bigJFixed_ProjectedMotive Y X) : Prop :=
    ∀ (n k : ℕ) (m : Fin (n+2) → ℕ),
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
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
    let Δ := ∑ i, d i
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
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
        (β₁ := δ) (β₂ := β (Fin.last (n+1))) (β := Δ) l (v (Fin.last n)) e
        real(X,Y,h,δ,α) real(X,Y,m (Fin.last (n+1)),β (Fin.last (n+1)),p (Fin.last (n+1)))
        real(X,Y,k,Δ,γ)),
      (∀ z, ∃ a : ((Pseudofunctor.CoGrothendieck.map α).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total ⟶
          ((Pseudofunctor.CoGrothendieck.map γ).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total,
        HEq (cut.glue z).left a ∧ ∀ i, b' ((sliceExtensionTotalComparison X.val).obj z) i ≫ a =
          b ((sliceExtensionTotalComparison X.val).obj z) i.castSucc) →
      (∀ z, HEq (cut.glue z).right (b ((sliceExtensionTotalComparison X.val).obj z) (Fin.last (n+1)))) →
    P n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
      (fun i => β i.castSucc) U V C A (fun i => p i.castSucc) α b' →
    P (n+1) k m (W := W) (f := f) β u v c a p γ b

/-- Induct on the ordered branches of a projected gluing, keeping the
actual one-node gluing and the correspondence of all surviving markings. -/
theorem bigJFixed_projected_deck_induction (F Y : SmoothProjectiveComplexVariety)
    (X : FppfSliceStack S) (inc : F.over ⟶ Y.over) [IsClosedImmersion inc.left]
    (P : bigJFixed_ProjectedMotive Y X)
    (single : bigJFixed_ProjectedBase F Y X inc P)
    (step : bigJFixed_ProjectedDeckStep F Y X inc P) :
    ∀ n : ℕ,
    let W := Fin.cons (n := n) (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := n) (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
    bigJFixed_ProjectedAll Y X P n W f := by
  intro n
  induction n using Nat.recAux with
  | zero =>
    intro W f k m β u v c a ha hu hv full Q p L pieces r d he Δ R hR γ J G b hb gl
    exact single k m β u v c a ha hu hv full p he γ b hb gl
      (bigJFixed_projected_single F Y X (m := m) inc β u v c a ha full p Δ γ b hb gl)
  | succ n ih =>
    intro W f k m β u v c a ha hu hv full Q p L pieces r d he Δ R hR γ J G b hb gl
    have pre := bigJFixed_prefix_transport F Y inc n (bigJFixed_ProjectedAll Y X P n) ih
    obtain ⟨h,C,A,l,e,hi,hU,hV,hall,hl,he₁,he₂,α,b',hb',gl',cut,h₁,h₂⟩ :=
      bigJFixed_projected_binary_deck_step F Y X (n := n) (m := m) inc β u v c a ha hu hv full p he γ b hb gl
    exact step n k m β u v c a ha hu hv full p he γ b hb gl h C A l e hi hU hV hall hl he₁ he₂
      α b' hb' gl' cut h₁ h₂
      (pre h (fun i => m i.castSucc) (fun i => β i.castSucc)
        ⟨fun w => u w.castSucc, fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
        (fun w => v w.castSucc) C A hi hU hV hall (fun i => p i.castSucc)
        (fun x w => he x w.castSucc) α b' hb' gl')

/-- Use the induction principle with a directly supplied predicate on ordered families.
The cases and conclusion are explicit so that callers need no access to sealed definitions. -/
theorem bigJFixed_projected_deck_elim (F Y : SmoothProjectiveComplexVariety)
    (X : FppfSliceStack S) (inc : F.over ⟶ Y.over) [IsClosedImmersion inc.left]
    (P : 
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
    let Δ := ∑ i, d i
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ _b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      Prop)
    (single : 
    ∀ (k : ℕ) (m : Fin 1 → ℕ),
    let W := Fin.cons (n := 0) (α := fun _ : Fin 1 => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := 0) (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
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
    let Δ := ∑ i, d i
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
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
    P 0 k m (W := W) (f := f) β u v c a p γ b)
    (step : 
    ∀ (n k : ℕ) (m : Fin (n+2) → ℕ),
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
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
    let Δ := ∑ i, d i
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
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
        (β₁ := δ) (β₂ := β (Fin.last (n+1))) (β := Δ) l (v (Fin.last n)) e
        real(X,Y,h,δ,α) real(X,Y,m (Fin.last (n+1)),β (Fin.last (n+1)),p (Fin.last (n+1)))
        real(X,Y,k,Δ,γ)),
      (∀ z, ∃ a : ((Pseudofunctor.CoGrothendieck.map α).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total ⟶
          ((Pseudofunctor.CoGrothendieck.map γ).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total,
        HEq (cut.glue z).left a ∧ ∀ i, b' ((sliceExtensionTotalComparison X.val).obj z) i ≫ a =
          b ((sliceExtensionTotalComparison X.val).obj z) i.castSucc) →
      (∀ z, HEq (cut.glue z).right (b ((sliceExtensionTotalComparison X.val).obj z) (Fin.last (n+1)))) →
    P n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
      (fun i => β i.castSucc) U V C A (fun i => p i.castSucc) α b' →
    P (n+1) k m (W := W) (f := f) β u v c a p γ b) :
    ∀ n : ℕ,
    let W := Fin.cons (n := n) (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (n := n) (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
    
    ∀ (k : ℕ) (m : Fin (n+1) → ℕ),
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (_ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (_hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (_hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (_full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩),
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
    let Δ := ∑ i, d i
    let R := degreeStableMapProperty Y k Δ
    let _hR := degreeStableMapProperty_isClosed Y k Δ
    ∀ γ : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map γ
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
    P n k m (W := W) (f := f) β u v c a p γ b := by
  exact bigJFixed_projected_deck_induction F Y X inc P single step

end HodgeAtoms
