module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_deck_binary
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


/-- The full ordered projection is obtained by a one-node cut from the
projected prefix and the final branch on the same stack. -/
theorem bigJFixed_projected_binary_deck_step (F Y : SmoothProjectiveComplexVariety)
    (X : FppfSliceStack S) {n k : ℕ} {m : Fin (n+2) → ℕ}
    (inc : F.over ⟶ Y.over) [IsClosedImmersion inc.left] :
    let W := Fin.cons (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let f := Fin.cons (α := fun i => (W i).over ⟶ Y.over) inc (fun _ => 𝟙 Y.over)
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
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
    ∃ α : X.val ⟶ P.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∃ b' : ∀ x i, (B x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b' x i ≫ markedMapTotalCurveMap P (J.map h) = r h i.castSucc ≫ b' y i) ∧
      (∀ x, (∀ i, IsClosedImmersion (b' x i)) ∧
        (∀ i, b' x i ≫ (G x).curve.toBase = (B x i).curve.toBase) ∧
        (∀ i, b' x i ≫ (G x).map ≫ pullback.fst _ _ = (B x i).map ≫ pullback.fst _ _ ≫ (f i.castSucc).left) ∧
        (∀ w, (B x 0).curve.marking (U w) ≫ b' x 0 =
          (B x w.succ).curve.marking (V w) ≫ b' x w.succ) ∧
        (∀ j, (B x (C j)).curve.marking (A j) ≫ b' x (C j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (B x i).curve.total ⟶ Z),
        (∀ w, (B x 0).curve.marking (U w) ≫ f 0 =
          (B x w.succ).curve.marking (V w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b' x i ≫ l = f i) ∧
      ∃ cut : OneNodeCutGluing Y (Q := OnBase X)
        (β₁ := δ) (β₂ := β (Fin.last (n+1))) (β := Δ) l (v (Fin.last n)) e
        real(X,Y,h,δ,α) real(X,Y,m (Fin.last (n+1)),β (Fin.last (n+1)),p (Fin.last (n+1)))
        real(X,Y,k,Δ,γ),
      (∀ z, ∃ a : ((Pseudofunctor.CoGrothendieck.map α).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total ⟶
          ((Pseudofunctor.CoGrothendieck.map γ).obj
          ((sliceExtensionTotalComparison X.val).obj z)).fiber.obj.of.obj.curve.total,
        HEq (cut.glue z).left a ∧ ∀ i, b' ((sliceExtensionTotalComparison X.val).obj z) i ≫ a =
          b ((sliceExtensionTotalComparison X.val).obj z) i.castSucc) ∧
      (∀ z, HEq (cut.glue z).right (b ((sliceExtensionTotalComparison X.val).obj z) (Fin.last (n+1)))) := by
  intro W f β u v c a ha hu hv full Q p L pieces r d he Δ R hR γ J G b hb gl M U V
  have cl : ∀ i, IsClosedImmersion (f i).left := by
    intro i
    cases i using Fin.cases with
    | zero => exact inferInstanceAs (IsClosedImmersion inc.left)
    | succ j => exact inferInstanceAs (IsClosedImmersion (𝟙 Y.scheme))
  obtain ⟨h,C,A,l,e,hi,hU,hV,hall,hl,he₁,he₂,α,b',hb',gl'⟩ :=
    bigJFixed_prefix_gluing Y X.val (m := m) W f β u v c a ha hu hv full p he
  refine ⟨h,C,A,l,e,hi,hU,hV,hall,hl,he₁,he₂,α,b',hb',gl',?_⟩
  as_aux_lemma =>
    let last := Fin.last (n+1)
    let δ := ∑ i : Fin (n+1), d i.castSucc
    let mark (z : X.val.CoGrothendieck) (w : Σ i, Fin (m i)) : z.base.left ⟶ (G z).curve.total :=
      (pieces z w.1).curve.marking w.2 ≫ b z w.1
    let pre (z : X.val.CoGrothendieck) (w : Σ i, Fin (M i)) :
        z.base.left ⟶ ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.obj.of.obj.curve.total :=
      (pieces z w.1.castSucc).curve.marking w.2 ≫ b' z w.1
    refine (bigJFixed_sliceDeckBinary X Y (β₁ := δ) (β₂ := β last) (β := Δ)
      (n := n) l (v (Fin.last n)) e α (p last) γ
      (fun z i => (pieces z i).curve.total)
      (fun z w => (pieces z 0).curve.marking (u w))
      (fun z w => (pieces z w.succ).curve.marking (v w)) b' b
      (fun z => (gl' z).2.2.2.1) (fun z => (gl z).2.2.2.1)
      (fun z => (gl' z).2.2.2.2.2) (fun z => (gl z).2.2.2.2.2)
      (fun _ => Iso.refl _) ?_ (fun _ => Category.comp_id _)
      (fun z j => ((gl z).2.1 j.castSucc).trans ((gl' z).2.1 j).symm)
      (fun z j => ((gl z).2.2.1 j.castSucc).trans ((gl' z).2.2.1 j).symm)
      ?_ (fun _ _ a j => ⟨r a j.castSucc,hb' a j,hb a j.castSucc⟩) ?_ ?_ ?_ ?_).imp ?_
    · intro z
      have inj : Function.Injective (Sigma.map (β₂ := fun i => Fin (m i)) Fin.castSucc
          (fun i => (id : Fin (M i) → Fin (m i.castSucc)))) :=
        (Fin.castSucc_injective _).sigma_map (fun _ => Function.injective_id)
      have eq : (⟨C l,A l⟩ : Σ i, Fin (M i)) = ⟨0,u (Fin.last n)⟩ := inj hl
      exact (congrArg (pre z) eq.symm).trans ((gl' z).2.2.2.2.1 l)
    · intro z t
      exact ⟨C t.val,(pieces z (C t.val).castSucc).curve.marking (A t.val),
        (gl' z).2.2.2.2.1 t.val,(congrArg (mark z) (he₁ t)).trans ((gl z).2.2.2.2.1 (e (.inl t)))⟩
    · intro z
      exact (congrArg (· ≫ _) (Category.id_comp (b z last))).trans ((gl z).2.1 last)
    · intro z
      exact (congrArg (· ≫ _) (Category.id_comp (b z last))).trans
        (((gl z).2.2.1 last).trans (congrArg (_ ≫ ·) (Category.comp_id _)))
    · intro z t
      exact (congrArg (_ ≫ ·) (Category.id_comp (b z last))).trans
        ((congrArg (mark z) (he₂ t)).trans ((gl z).2.2.2.2.1 (e (.inr t))))
    · intro z w a
      exact (congrArg (· ≫ _) (Category.id_comp (b z last))).trans
        ((hb a last).trans (congrArg (r a last ≫ ·) (Category.id_comp (b w last)).symm))
  
    · intro cut hcut
      exact ⟨hcut.1,fun z => (hcut.2 z).trans (heq_of_eq (Category.id_comp _))⟩
end HodgeAtoms
