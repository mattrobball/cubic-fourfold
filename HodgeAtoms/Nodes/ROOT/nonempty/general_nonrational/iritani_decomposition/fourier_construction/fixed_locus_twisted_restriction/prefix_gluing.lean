module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_labels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_star
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_pieces
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open AlgebraicTopology.Singular
/-- Removing the last branch gives a projected gluing natural on all
arrows of the same slice stack, with its original component labels. -/
theorem bigJFixed_prefix_gluing (Y : SmoothProjectiveComplexVariety)
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) {n k : ℕ} {m : Fin (n+2) → ℕ}
    (W : Fin (n+2) → SmoothProjectiveComplexVariety)
    (f : ∀ i, (W i).over ⟶ Y.over) [∀ i, IsClosedImmersion (f i).left]
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin (n+1), (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) :
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    (∀ x w, (pieces x 0).curve.marking (u w) ≫ (pieces x 0).map ≫ pullback.fst _ _ ≫ (f 0).left =
      (pieces x w.succ).curve.marking (v w) ≫ (pieces x w.succ).map ≫ pullback.fst _ _ ≫ (f w.succ).left) →
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∃ (h : ℕ) (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      Function.Injective (fun j => (⟨C j,A j⟩ : Σ i, Fin (M i))) ∧
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨0,U w⟩) ∧
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨w.succ,V w⟩) ∧
      (∀ i (y : Fin (M i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨C j,A j⟩) ∨
        (∃ w, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨0,U w⟩) ∨
        ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨w.succ,V w⟩) ∧
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ ∧
      (∀ t : {t // t ≠ l}, let w := e (.inl t)
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) ∧
      (∀ t : {t // t ≠ v (Fin.last n)}, let w := e (.inr t)
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) ∧
    let B := fun x (i : Fin (n+1)) => pieces x i.castSucc
    let δ := ∑ i : Fin (n+1), d i.castSucc
    let P := degreeStableMapProperty Y h δ
    let _hP := degreeStableMapProperty_isClosed Y h δ
    ∃ α : X ⟶ P.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∃ b : ∀ x i, (B x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap P (J.map h) = r h i.castSucc ≫ b y i) ∧
      ∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (B x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (B x i).map ≫ pullback.fst _ _ ≫ (f i.castSucc).left) ∧
        (∀ w, (B x 0).curve.marking (U w) ≫ b x 0 =
          (B x w.succ).curve.marking (V w) ≫ b x w.succ) ∧
        (∀ j, (B x (C j)).curve.marking (A j) ≫ b x (C j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (B x i).curve.total ⟶ Z),
        (∀ w, (B x 0).curve.marking (U w) ≫ f 0 =
          (B x w.succ).curve.marking (V w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i := by
  intro Q p L pieces r d he M U V
  obtain ⟨h,C,A,l,e,hi,hu',hv',hall,hl,he₁,he₂⟩ :=
    bigJFixed_prefix_labels (m := m) u v c a ha hu hv full
  refine ⟨h,C,A,l,e,hi,hu',hv',hall,hl,he₁,he₂,?_⟩
  intro B δ P _hP
  let W' := fun i : Fin (n+1) => W i.castSucc
  let f' := fun i : Fin (n+1) => f i.castSucc
  let β' := fun i : Fin (n+1) => β i.castSucc
  let p' := fun i : Fin (n+1) => p i.castSucc
  letI : ∀ i, IsClosedImmersion (f' i).left := fun i => inferInstanceAs (IsClosedImmersion (f i.castSucc).left)
  obtain ⟨α,N,b,t,tid,tc,iso,eb,ht,gl⟩ :=
    bigJFixed_slice_star Y X (m := M) W' f' β' U V C A hi hu' hv' hall p'
      (fun x w => he x w.castSucc)
  exact ⟨α,bigJFixed_projected_pieces Y X (m := M) W' f' β' U V C A δ p'
    α N b t tid tc iso eb ht gl⟩

end HodgeAtoms
