module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.power_projection
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- Isomorphic maps to a scheme have the same points. -/
private theorem qrrPointIso {A : SchPseudofunctor.{0}} {S : Scheme.{0}}
    {F₁ F₂ : A ⟶ (schemeStack S).toSchPseudofunctor} (e : F₁ ≅ F₂) (T : Scheme.{0})
    (z : A.obj ⟨op T⟩) :
    pt (yoneda.obj S) ((F₁.app ⟨op T⟩).toFunctor.obj z) =
      pt (yoneda.obj S) ((F₂.app ⟨op T⟩).toFunctor.obj z) :=
  congrArg (pt (yoneda.obj S))
    (eq_of_hom_schemeFibre ((e.hom.as.app ⟨op T⟩).toNatTrans.app z))

/-- The value of a map on the matched locus, read off from the matching. -/
private theorem qrrFlowGRRMatchedValue {S : Scheme.{0}} {P X : StackOver S} {T W : Over S} {L : Scheme.{0}}
    {test : StackOver.Hom P (schemeOverStack T)}
    {ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T)} {inc : W.left ⟶ T.left}
    (hι : ι.left = schemeStackMap inc) {x : StackOver.Hom P X}
    {ev : X.X.toSchPseudofunctor ⟶ (schemeStack L).toSchPseudofunctor} {r : T.left ⟶ L}
    (e : (test.left ≫ schemeStackMap r :
      P.X.toSchPseudofunctor ⟶ (schemeStack L).toSchPseudofunctor) ≅ x.left ≫ ev)
    {l : W.left ⟶ L} (h : inc ≫ r = l) (V : Scheme.{0})
    (z : (StackOver.twoFibreProduct test ι).X.toSchPseudofunctor.obj ⟨op V⟩) :
    pt (yoneda.obj L) ((ev.app ⟨op V⟩).toFunctor.obj ((x.left.app ⟨op V⟩).toFunctor.obj
        (((StackOver.twoFibreProductFst test ι).left.app ⟨op V⟩).toFunctor.obj z))) =
      pt (yoneda.obj W.left)
        (((StackOver.twoFibreProductSnd test ι).left.app ⟨op V⟩).toFunctor.obj z) ≫ l := by
  have h₁ := qrrPointIso (twoFibreProductComm test.left ι.left) V z
  have h₂ := pt_schemeStackMap_apply inc
    (((StackOver.twoFibreProductSnd test ι).left.app ⟨op V⟩).toFunctor.obj z)
  rw [← hι] at h₂
  refine (qrrPointIso e V _).symm.trans ((pt_schemeStackMap_apply r _).trans ?_)
  refine (congrArg (· ≫ r) (h₁.trans h₂)).trans ?_
  rw [Category.assoc, h]

/-- Construct the matching and proper gluing map once, before choosing any decorations. -/
theorem qrrFlowGRRBoundaryCycle_exists (Y : SmoothProjectiveComplexVariety)
    (β δ δ₂ : H₂(Y)) (hsum : δ + δ₂ = β) {s : ℕ} (I : Finset (Fin s)) :
    ∀ (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
      (hr : ∀ x t, (E.pullback x).rank t = rE) (l a₁ a₂ : ℕ),
      ∃ z, qrrFlowGRRBoundaryCycle Y β δ δ₂ I E rE hr l a₁ a₂ z := by
  let c (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let a : L ⟶ Y.over := c _ (Fin.last I.card)
  let b : R ⟶ Y.over := c (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift (pullback.fst a.left b.left)
    (pullback.snd a.left b.left) (by
      rw [← Over.w a, ← Over.w b, ← Category.assoc, pullback.condition, Category.assoc])
  have hX := stableMapDMRealization_dm Y (I.card + 1) δ
  have hX' := stableMapDMRealization_dm Y (Iᶜ.card + 2) δ₂
  have hM := stableMapDMRealization_dm Y (s + 1) β
  obtain ⟨-, -, jL, lL, sL, qL⟩ := schemePower_projective_integral Y (I.card + 1)
  obtain ⟨-, -, jR, lR, sR, qR⟩ := schemePower_projective_integral Y (Iᶜ.card + 2)
  have fa : Flat a.left := powerProjection_flat Y.over.hom _ _
  have fb : Flat b.left := powerProjection_flat Y.over.hom _ _
  have pL : IsProper L.hom := AlgebraicGeometry.IsProjective.isProper
  have pR : IsProper R.hom := AlgebraicGeometry.IsProjective.isProper
  have pY : IsProper Y.over.hom := AlgebraicGeometry.IsProjective.isProper (h := Y.projective)
  have pb : IsProper b.left := by
    have h : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w b]; exact pR
    exact IsProper.of_comp _ Y.over.hom
  have pW : IsProper W.hom := by
    have h : IsProper (pullback.fst a.left b.left ≫ L.hom) := inferInstance
    rw [← Over.w a] at h
    exact h
  obtain ⟨hW, hT, ι, hι, reg⟩ := flatMatching_isRegularClosedImmersion Y a b inc
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨P, hP, x, y, prod, test, ht, ⟨ex⟩, ⟨ey⟩⟩ :=
    stableMapProduct_evaluation Y (I.card + 1) (Iᶜ.card + 2) δ δ₂ hT
  let Q := StackOver.twoFibreProduct test ι
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let u := StackOver.twoFibreProductFst test ι
  let v := StackOver.twoFibreProductSnd test ι
  let f : StackOver.Hom Q (stableMapDMRealization Y (I.card + 1) δ) :=
    show Q.toOver ⟶ (stableMapDMRealization Y (I.card + 1) δ).toOver from u ≫ x
  let f' : StackOver.Hom Q (stableMapDMRealization Y (Iᶜ.card + 2) δ₂) :=
    show Q.toOver ⟶ (stableMapDMRealization Y (Iᶜ.card + 2) δ₂).toOver from u ≫ y
  have hQp := matchedStack_isProper hP hT hW test ht ι
  obtain ⟨e, el, er⟩ := qrrFlowGRRBoundaryMarks I
  -- the point of the matched locus under an object of `Q`
  let w (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ W.left :=
    pt (yoneda.obj W.left) ((v.left.app ⟨op V⟩).toFunctor.obj z)
  have hl (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj L.left)
        (((evaluationProductMorphism Y (I.card + 1) δ).left.app ⟨op V⟩).toFunctor.obj
          ((f.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.fst a.left b.left :=
    qrrFlowGRRMatchedValue hι ex (pullback.lift_fst _ _ _) V z
  have hr (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj R.left)
        (((evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left.app ⟨op V⟩).toFunctor.obj
          ((f'.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.snd a.left b.left :=
    qrrFlowGRRMatchedValue hι ey (pullback.lift_snd _ _ _) V z
  obtain ⟨p, hp, ⟨G⟩⟩ := oneNode_cutMap Y δ δ₂ β hsum
    (Fin.last I.card) (0 : Fin (Iᶜ.card + 2)) e hQ hQp hM f f' (fun V z => by
      rw [hl, hr, Category.assoc, Category.assoc]
      exact congrArg (w V z ≫ ·) pullback.condition)
  intro E rE hrank l a₁ a₂
  exact ⟨_, hX, hX', hM, P, hP, x, y, prod, hT, hW, test, ι, reg, hι, ht,
    ⟨ex⟩, ⟨ey⟩, p, hp, e, el, er, ⟨G⟩, rfl⟩

theorem qrrMatchCell (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    :
  letI : ∀ N, IsLocallyNoetherian (schemePower Y.over N).left :=
    fun N => (schemePower_projective_integral Y N).2.1
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let a := π _ (Fin.last I.card)
  let b := π (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let wl : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift wl.left r.left (by rw [Over.w, Over.w])
  let X := stableMapDMRealization Y (I.card + 1) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 2) δ₂
  let M := stableMapDMRealization Y (s + 1) (δ+δ₂)
  let N := TopologicalSpace.dim Y.over.left
  let i := descendantCycleDim Y (I.card + 1) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 2) (fun _ => 0) δ₂
  let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∀ (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hM : IsSeparatedDMFiniteType M)
    (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P X')
    (prod : IsTwoCartesian x.left y.left X.toBase X'.toBase)
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W))
    (test : StackOver.Hom P (schemeOverStack T))
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    ι.left = schemeStackMap inc → IsProperMorphismDMStacks hP hT test →
    Nonempty ((test.left ≫ schemeStackMap (pullback.fst L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
        x.left ≫ (evaluationProductMorphism Y (I.card + 1) δ).left) →
    Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left) →
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let v := StackOver.twoFibreProductSnd test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    ∀ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p)
      (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1)),
      (∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) →
      (∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) →
      Nonempty (OneNodeCutGluing Y (Fin.last I.card) 0 e f g p) →
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then wl ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
  let q := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
  Nonempty ((p.left ≫ (evaluationProductMorphism Y (s + 1) (δ+δ₂)).left :
    Q.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over (s + 1)).left).toSchPseudofunctor) ≅
    v.left ≫ schemeStackMap q.left) := by
  intro π L R a b W wl r T inc X X' M N _i _j leftLabel rightLabel hX hX' hM P hP x y prod hT hW
    test ι reg hι htest cell₁ cell₂ Q hQ u v f g p hp e el er cut tail q
  obtain ⟨ex⟩ := cell₁
  obtain ⟨ey⟩ := cell₂
  obtain ⟨G⟩ := cut
  -- the point of the matched locus under an object of `Q`
  let w (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ W.left :=
    pt (yoneda.obj W.left) ((v.left.app ⟨op V⟩).toFunctor.obj z)
  have hl (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj L.left)
        (((evaluationProductMorphism Y (I.card + 1) δ).left.app ⟨op V⟩).toFunctor.obj
          ((f.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.fst a.left b.left :=
    qrrFlowGRRMatchedValue hι ex (pullback.lift_fst _ _ _) V z
  have hr (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj R.left)
        (((evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left.app ⟨op V⟩).toFunctor.obj
          ((g.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.snd a.left b.left :=
    qrrFlowGRRMatchedValue hι ey (pullback.lift_snd _ _ _) V z
  let labels := Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _))
  have vl (t : Fin I.card) : labels (leftLabel t) = wl ≫ π _ t.castSucc := by
    simp only [labels, leftLabel, Fin.snoc_castSucc]
    let z := I.orderIsoOfFin rfl t
    change tail z.val = _
    unfold tail
    rw [dite_eq_left z.property]
    change wl ≫ π _ (((I.orderIsoOfFin rfl).symm z).castSucc) = _
    rw [show (I.orderIsoOfFin rfl).symm z = t from (I.orderIsoOfFin rfl).symm_apply_apply t]
  have vr (t : Fin (Iᶜ.card+1)) : labels (rightLabel t) = r ≫ π _ t.succ := by
    induction t using Fin.lastCases with
    | last => simp only [labels, rightLabel, Fin.snoc_last]; rfl
    | cast t =>
      simp only [labels, rightLabel, Fin.snoc_castSucc]
      let z := Iᶜ.orderIsoOfFin rfl t
      change tail z.val = _
      unfold tail
      rw [dite_eq_right (Finset.mem_compl.mp z.property)]
      change r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm z).castSucc.succ) = _
      rw [show (Iᶜ.orderIsoOfFin rfl).symm z = t from (Iᶜ.orderIsoOfFin rfl).symm_apply_apply t]
  refine ⟨strongTransIsoSchemeStackOfObjEq fun V z => Eq.trans ?_
    (pt_schemeStackMap_apply q.left ((v.left.app ⟨op V⟩).toFunctor.obj z)).symm⟩
  have proj {S X V : Scheme.{0}} {f : X ⟶ S} {n : ℕ}
      {p q : V ⟶ widePullback S (fun _ : Fin (n + 1) => X) (fun _ => f)}
      (h : ∀ j, p ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j =
        q ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j) : p = q := by
    apply WidePullback.hom_ext _ _ _ h
    rw [← WidePullback.π_arrow (fun _ : Fin (n + 1) => f) 0, ← Category.assoc, h, Category.assoc]
  apply proj
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    refine (G.eval_left ⟨t.castSucc, hj⟩ V z).trans ?_
    rw [el t]
    refine (congrArg (· ≫ (π _ t.castSucc).left) (hl V z)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (w V z ≫ ·) (congrArg (fun h => h.left) ((vl t).symm.trans
      (schemePowerLift_proj Y.over _ _ _).symm))
  · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hj
    refine (G.eval_right ⟨t.succ, hj⟩ V z).trans ?_
    rw [er t]
    refine (congrArg (· ≫ (π _ t.succ).left) (hr V z)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (w V z ≫ ·) (congrArg (fun h => h.left) ((vr t).symm.trans
      (schemePowerLift_proj Y.over _ _ _).symm))

end HodgeAtoms
