module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.trr_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.power_projection
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Isomorphic maps to a scheme have the same points. -/
private theorem pt_eq_of_iso {A : SchPseudofunctor.{0}} {S : Scheme.{0}}
    {F₁ F₂ : A ⟶ (schemeStack S).toSchPseudofunctor} (e : F₁ ≅ F₂) (T : Scheme.{0})
    (z : A.obj ⟨op T⟩) :
    pt (yoneda.obj S) ((F₁.app ⟨op T⟩).toFunctor.obj z) =
      pt (yoneda.obj S) ((F₂.app ⟨op T⟩).toFunctor.obj z) :=
  congrArg (pt (yoneda.obj S))
    (eq_of_hom_schemeFibre ((e.hom.as.app ⟨op T⟩).toNatTrans.app z))

/-- The value of a map on the matched locus, read off from the matching. -/
private theorem matched_value {S : Scheme.{0}} {P X : StackOver S} {T W : Over S} {L : Scheme.{0}}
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
  have h₁ := pt_eq_of_iso (twoFibreProductComm test.left ι.left) V z
  have h₂ := pt_schemeStackMap_apply inc
    (((StackOver.twoFibreProductSnd test ι).left.app ⟨op V⟩).toFunctor.obj z)
  rw [← hι] at h₂
  refine (pt_eq_of_iso e V _).symm.trans ((pt_schemeStackMap_apply r _).trans ?_)
  refine (congrArg (· ≫ r) (h₁.trans h₂)).trans ?_
  rw [Category.assoc, h]

/-- Maps to a nonempty power of a scheme are equal if all their coordinates are. -/
private theorem eq_of_powerProjections {S X V : Scheme.{0}} {f : X ⟶ S} {n : ℕ}
    {p q : V ⟶ widePullback S (fun _ : Fin (n + 1) => X) (fun _ => f)}
    (h : ∀ j, p ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j =
      q ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j) : p = q := by
  apply WidePullback.hom_ext _ _ _ h
  rw [← WidePullback.π_arrow (fun _ : Fin (n + 1) => f) 0, ← Category.assoc, h, Category.assoc]

set_option quotPrecheck false in
local notation "coord(" Y "," n "," r ")" => (Over.homMk (WidePullback.π (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) (WidePullback.π_arrow (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) :
    schemePower (SmoothProjectiveComplexVariety.over Y) n ⟶ SmoothProjectiveComplexVariety.over Y)

/-- The evaluation of the glued curve, in terms of the values of the two pieces. -/
private theorem glued_evaluation (Y : SmoothProjectiveComplexVariety)
    {β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s : ℕ} (I : Finset (Fin s))
    (e : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ t : Fin (I.card + 1), e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
      (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
        Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ t : Fin (Iᶜ.card + 2), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
        Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    {Q : StackOver (Spec (.of ℂ))}
    {f : StackOver.Hom Q (stableMapDMRealization Y (I.card + 2) β₁)}
    {f' : StackOver.Hom Q (stableMapDMRealization Y (Iᶜ.card + 3) β₂)}
    {p : StackOver.Hom Q (stableMapDMRealization Y (s + 3) β)}
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) e f f' p)
    {W : Over (Spec (.of ℂ))} (l : W ⟶ schemePower Y.over (I.card + 2))
    (r : W ⟶ schemePower Y.over (Iᶜ.card + 3)) (V : Scheme.{0})
    (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) (w : V ⟶ W.left)
    (hl : pt (yoneda.obj (schemePower Y.over (I.card + 2)).left)
      (((evaluationProductMorphism Y (I.card + 2) β₁).left.app ⟨op V⟩).toFunctor.obj
        ((f.left.app ⟨op V⟩).toFunctor.obj z)) = w ≫ l.left)
    (hr : pt (yoneda.obj (schemePower Y.over (Iᶜ.card + 3)).left)
      (((evaluationProductMorphism Y (Iᶜ.card + 3) β₂).left.app ⟨op V⟩).toFunctor.obj
        ((f'.left.app ⟨op V⟩).toFunctor.obj z)) = w ≫ r.left)
    (tail : Fin s → (W ⟶ Y.over))
    (tl : ∀ (t : Fin s) (h : t ∈ I), tail t =
      l ≫ coord(Y,_,((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc))
    (tr : ∀ (t : Fin s) (h : t ∉ I), tail t =
      r ≫ coord(Y,_,((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)) :
    pt (yoneda.obj (schemePower Y.over (s + 3)).left)
      (((evaluationProductMorphism Y (s + 3) β).left.app ⟨op V⟩).toFunctor.obj
        ((p.left.app ⟨op V⟩).toFunctor.obj z)) =
      w ≫ (schemePowerLift Y.over _ (Fin.cons (l ≫ coord(Y,_,0))
        (Fin.cons (r ≫ coord(Y,_,1)) (Fin.cons (r ≫ coord(Y,_,2)) tail)))).left := by
  obtain ⟨vl, vr⟩ := trrMarks_value I (fun j => l ≫ coord(Y,_,j)) (fun j => r ≫ coord(Y,_,j))
    tail tl tr
  apply eq_of_powerProjections
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    refine (G.eval_left ⟨t.castSucc, hj⟩ V z).trans ?_
    rw [el t]
    refine (congrArg (· ≫ (coord(Y,_,t.castSucc)).left) hl).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (w ≫ ·) (congrArg (fun h => h.left) ((vl t).symm.trans
      (schemePowerLift_proj Y.over _ _ _).symm))
  · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hj
    refine (G.eval_right ⟨t.succ, hj⟩ V z).trans ?_
    rw [er t]
    refine (congrArg (· ≫ (coord(Y,_,t.succ)).left) hr).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (w ≫ ·) (congrArg (fun h => h.left) ((vr t).symm.trans
      (schemePowerLift_proj Y.over _ _ _).symm))

/-- The evaluation map of the glued curve factors through the matched locus. -/
private theorem glued_evaluation_iso (Y : SmoothProjectiveComplexVariety)
    {β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s : ℕ} (I : Finset (Fin s))
    (e : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ t : Fin (I.card + 1), e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
      (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
        Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ t : Fin (Iᶜ.card + 2), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
        Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    {Q : StackOver (Spec (.of ℂ))}
    {f : StackOver.Hom Q (stableMapDMRealization Y (I.card + 2) β₁)}
    {f' : StackOver.Hom Q (stableMapDMRealization Y (Iᶜ.card + 3) β₂)}
    {p : StackOver.Hom Q (stableMapDMRealization Y (s + 3) β)}
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) e f f' p)
    {W : Over (Spec (.of ℂ))} (l : W ⟶ schemePower Y.over (I.card + 2))
    (r : W ⟶ schemePower Y.over (Iᶜ.card + 3))
    (v : Q.X.toSchPseudofunctor ⟶ (schemeStack W.left).toSchPseudofunctor)
    (hl : ∀ (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩),
      pt (yoneda.obj (schemePower Y.over (I.card + 2)).left)
        (((evaluationProductMorphism Y (I.card + 2) β₁).left.app ⟨op V⟩).toFunctor.obj
          ((f.left.app ⟨op V⟩).toFunctor.obj z)) =
        pt (yoneda.obj W.left) ((v.app ⟨op V⟩).toFunctor.obj z) ≫ l.left)
    (hr : ∀ (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩),
      pt (yoneda.obj (schemePower Y.over (Iᶜ.card + 3)).left)
        (((evaluationProductMorphism Y (Iᶜ.card + 3) β₂).left.app ⟨op V⟩).toFunctor.obj
          ((f'.left.app ⟨op V⟩).toFunctor.obj z)) =
        pt (yoneda.obj W.left) ((v.app ⟨op V⟩).toFunctor.obj z) ≫ r.left)
    (tail : Fin s → (W ⟶ Y.over))
    (tl : ∀ (t : Fin s) (h : t ∈ I), tail t =
      l ≫ coord(Y,_,((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc))
    (tr : ∀ (t : Fin s) (h : t ∉ I), tail t =
      r ≫ coord(Y,_,((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)) :
    Nonempty ((p.left ≫ (evaluationProductMorphism Y (s + 3) β).left :
      Q.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over (s + 3)).left).toSchPseudofunctor) ≅
      v ≫ schemeStackMap (schemePowerLift Y.over _ (Fin.cons (l ≫ coord(Y,_,0))
        (Fin.cons (r ≫ coord(Y,_,1)) (Fin.cons (r ≫ coord(Y,_,2)) tail)))).left) :=
  ⟨strongTransIsoSchemeStackOfObjEq fun V z =>
    (glued_evaluation Y I e el er G l r V z _ (hl V z) (hr V z) tail tl tr).trans
      (pt_schemeStackMap_apply _ ((v.app ⟨op V⟩).toFunctor.obj z)).symm⟩

set_option quotPrecheck false in
local notation "line(" Y "," n "," β "," h "," t ")" => stableMapPsiPowerCotangentModule Y n β h
  (chosenStableMapMarkedCotangentPresentation Y n β h) t

set_option quotPrecheck false in
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- The cotangent lines of the glued curve at the marks of the first piece, with the numbering of the
boundary term. -/
private theorem glued_lines_left {Y : SmoothProjectiveComplexVariety}
    {β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {n₁ n₂ k : ℕ} {P T W : StackOver (Spec (.of ℂ))} {test : StackOver.Hom P T}
    {ι : StackOver.Hom W T} {x : StackOver.Hom P (stableMapDMRealization Y (n₁ + 2) β₁)}
    {p : StackOver.Hom (StackOver.twoFibreProduct test ι) (stableMapDMRealization Y k β)}
    (hQ : IsDeligneMumford (StackOver.twoFibreProduct test ι).X)
    (hX : IsDeligneMumford (stableMapDMRealization Y (n₁ + 2) β₁).X)
    (hM : IsDeligneMumford (stableMapDMRealization Y k β).X) {leftLabel : Fin (n₁ + 1) → Fin k}
    {e : OneNodeMarks (Fin.last (n₁ + 1)) (0 : Fin (n₂ + 3)) ≃ Fin k}
    {f' : StackOver.Hom (StackOver.twoFibreProduct test ι) (stableMapDMRealization Y (n₂ + 3) β₂)}
    (G : OneNodeCutGluing Y (Fin.last (n₁ + 1)) (0 : Fin (n₂ + 3)) e
      matched(test,ι,x,(stableMapDMRealization Y (n₁ + 2) β₁)) f' p)
    (el : ∀ t, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) (t : Fin (n₁ + 1)) :
    Nonempty (rationalSectionPullbackTarget p.left hQ hM (line(Y,k,β,hM,(leftLabel t))) ≅
      rationalSectionPullbackTarget
        (matched(test,ι,x,(stableMapDMRealization Y (n₁ + 2) β₁))).left hQ hX
        (line(Y,(n₁ + 2),β₁,hX,t.castSucc))) :=
  el t ▸ G.line_left hQ hX hM ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩

/-- The cotangent lines of the glued curve at the marks of the second piece. -/
private theorem glued_lines_right {Y : SmoothProjectiveComplexVariety}
    {β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {n₁ n₂ k : ℕ} {P T W : StackOver (Spec (.of ℂ))} {test : StackOver.Hom P T}
    {ι : StackOver.Hom W T} {y : StackOver.Hom P (stableMapDMRealization Y (n₂ + 3) β₂)}
    {p : StackOver.Hom (StackOver.twoFibreProduct test ι) (stableMapDMRealization Y k β)}
    (hQ : IsDeligneMumford (StackOver.twoFibreProduct test ι).X)
    (hX' : IsDeligneMumford (stableMapDMRealization Y (n₂ + 3) β₂).X)
    (hM : IsDeligneMumford (stableMapDMRealization Y k β).X) {rightLabel : Fin (n₂ + 2) → Fin k}
    {e : OneNodeMarks (Fin.last (n₁ + 1)) (0 : Fin (n₂ + 3)) ≃ Fin k}
    {f : StackOver.Hom (StackOver.twoFibreProduct test ι) (stableMapDMRealization Y (n₁ + 2) β₁)}
    (G : OneNodeCutGluing Y (Fin.last (n₁ + 1)) (0 : Fin (n₂ + 3)) e f
      matched(test,ι,y,(stableMapDMRealization Y (n₂ + 3) β₂)) p)
    (er : ∀ t, e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) (t : Fin (n₂ + 2)) :
    Nonempty (rationalSectionPullbackTarget p.left hQ hM (line(Y,k,β,hM,(rightLabel t))) ≅
      rationalSectionPullbackTarget
        (matched(test,ι,y,(stableMapDMRealization Y (n₂ + 3) β₂))).left hQ hX'
        (line(Y,(n₂ + 3),β₂,hX',t.succ))) :=
  er t ▸ G.line_right hQ hX' hM ⟨t.succ, Fin.succ_ne_zero t⟩

set_option quotPrecheck false in
/-- The value of the first piece at its last mark. -/
local notation "nodeL(" Y "," I ")" => coord(Y,(Finset.card I + 2),(Fin.last (Finset.card I + 1)))
set_option quotPrecheck false in
/-- The value of the second piece at its first mark. -/
local notation "nodeR(" Y "," I ")" => coord(Y,(Finset.card Iᶜ + 3),(0 : Fin (Finset.card Iᶜ + 3)))
set_option quotPrecheck false in
/-- The values of the two pieces. -/
local notation "values(" Y "," I ")" =>
  Over.mk (pullback.fst (schemePower (SmoothProjectiveComplexVariety.over Y) (Finset.card I + 2)).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) (Finset.card Iᶜ + 3)).hom ≫
      (schemePower (SmoothProjectiveComplexVariety.over Y) (Finset.card I + 2)).hom)
set_option quotPrecheck false in
/-- The values that agree at the node. -/
local notation "matching(" Y "," I ")" =>
  Over.mk (pullback.fst (nodeL(Y,I)).left (nodeR(Y,I)).left ≫
    ((nodeL(Y,I)).left ≫ (SmoothProjectiveComplexVariety.over Y).hom))

/-- The matched class pushed forward along a one-node gluing map is the boundary term. -/
theorem trrBoundaryCycle_of_cutGluing (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s))
    (hX : IsSeparatedDMFiniteType (stableMapDMRealization Y (I.card + 2) δ))
    (hX' : IsSeparatedDMFiniteType (stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y (s + 3) β))
    (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P (stableMapDMRealization Y (I.card + 2) δ))
    (y : StackOver.Hom P (stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)))
    (prod : IsTwoCartesian x.left y.left (stableMapDMRealization Y (I.card + 2) δ).toBase
      (stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)).toBase)
    (hT : IsSeparatedDMFiniteType (schemeOverStack values(Y,I)))
    (hW : IsSeparatedDMFiniteType (schemeOverStack matching(Y,I)))
    (test : StackOver.Hom P (schemeOverStack values(Y,I)))
    (ι : StackOver.Hom (schemeOverStack matching(Y,I)) (schemeOverStack values(Y,I)))
    (reg : IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.over.left) ι.left)
    (hι : ι.left = schemeStackMap (pullback.lift (pullback.fst (nodeL(Y,I)).left (nodeR(Y,I)).left)
      (pullback.snd (nodeL(Y,I)).left (nodeR(Y,I)).left) (by
        rw [← Over.w (nodeL(Y,I)), ← Over.w (nodeR(Y,I)), ← Category.assoc, pullback.condition,
          Category.assoc])))
    (ht : IsProperMorphismDMStacks hP hT test)
    (ex : (test.left ≫ schemeStackMap (pullback.fst (schemePower Y.over (I.card + 2)).hom
        (schemePower Y.over (Iᶜ.card + 3)).hom) :
      P.X.toSchPseudofunctor ⟶
        (schemeStack (schemePower Y.over (I.card + 2)).left).toSchPseudofunctor) ≅
          x.left ≫ (evaluationProductMorphism Y (I.card + 2) δ).left)
    (ey : (test.left ≫ schemeStackMap (pullback.snd (schemePower Y.over (I.card + 2)).hom
        (schemePower Y.over (Iᶜ.card + 3)).hom) :
      P.X.toSchPseudofunctor ⟶
        (schemeStack (schemePower Y.over (Iᶜ.card + 3)).left).toSchPseudofunctor) ≅
          y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 3) (β - δ)).left)
    (e : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ t : Fin (I.card + 1), e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
      (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
        Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ t : Fin (Iᶜ.card + 2), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
        Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (p : StackOver.Hom (StackOver.twoFibreProduct test ι) (stableMapDMRealization Y (s + 3) β))
    (hp : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP ι test) hM p)
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) e
      matched(test,ι,x,(stableMapDMRealization Y (I.card + 2) δ))
      matched(test,ι,y,(stableMapDMRealization Y (Iᶜ.card + 3) (β - δ))) p) :
    let i := descendantCycleDim Y (I.card + 2) (fun _ => 0) δ
    let j := descendantCycleDim Y (Iᶜ.card + 3) (fun _ => 0) (β - δ)
    trrBoundaryCycle Y β δ I (Pi.single (i + j - (TopologicalSpace.dim Y.over.left : ℤ))
      (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hW hT hP ι test) hM p hp
        (refinedGysin hW hT hP ι test (TopologicalSpace.dim Y.over.left) reg (i + j)
          ((bigJFixed_chow_product hX hX' hP x y prod i j).exists.choose
            (virtualFundamentalClass Y (I.card + 2) δ i)
            (virtualFundamentalClass Y (Iᶜ.card + 3) (β - δ) j))))) := by
  intro i j
  refine ⟨hX, hX', hM, P, hP, x, y, prod, hT, hW, test, ι, reg, hι, ht, ⟨ex⟩, ⟨ey⟩, p, hp, ?_,
    ?_, ?_, rfl⟩
  · exact glued_evaluation_iso Y I e el er G _ _ (StackOver.twoFibreProductSnd test ι).left
      (matched_value hι ex (pullback.lift_fst _ _ _)) (matched_value hι ey (pullback.lift_snd _ _ _))
      _ (fun t h => dite_eq_left h) (fun t h => dite_eq_right h)
  · intro t
    apply glued_lines_left
    · exact G
    · exact el
  · intro t
    apply glued_lines_right
    · exact G
    · exact er

/-- The boundary term given by a cut of the stable maps at one node. -/
theorem OneNodeCut.trrBoundaryCycle (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s))
    (e : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ t : Fin (I.card + 1), e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
      (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
        Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ t : Fin (Iᶜ.card + 2), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
        Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (C : OneNodeCut Y δ (β - δ) β (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) e) :
    HodgeAtoms.trrBoundaryCycle Y β δ I (C.push C.splitClass) :=
  trrBoundaryCycle_of_cutGluing Y β δ I C.left_dm C.right_dm C.target_dm C.P C.product_dm C.x C.y
    C.product C.values_dm C.matching_dm C.test C.ι C.regular C.inclusion C.test_proper C.value_left
    C.value_right e el er C.p C.proper C.glue

/-- The stable maps of every splitting of the class can be cut at every pair of marks. -/
theorem oneNodeCut_exists (Y : SmoothProjectiveComplexVariety)
    (β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β₁ + β₂ = β) {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) :
    Nonempty (OneNodeCut Y β₁ β₂ β i₁ i₂ e) := by
  let c (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over n₁
  let R := schemePower Y.over n₂
  let a : L ⟶ Y.over := c n₁ i₁
  let b : R ⟶ Y.over := c n₂ i₂
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift (pullback.fst a.left b.left)
    (pullback.snd a.left b.left) (by
      rw [← Over.w a, ← Over.w b, ← Category.assoc, pullback.condition, Category.assoc])
  have hX := stableMapDMRealization_dm Y n₁ β₁
  have hX' := stableMapDMRealization_dm Y n₂ β₂
  have hM := stableMapDMRealization_dm Y k β
  obtain ⟨-, -, jL, lL, sL, qL⟩ := schemePower_projective_integral Y n₁
  obtain ⟨-, -, jR, lR, sR, qR⟩ := schemePower_projective_integral Y n₂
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
    stableMapProduct_evaluation Y n₁ n₂ β₁ β₂ hT
  let Q := StackOver.twoFibreProduct test ι
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let u := StackOver.twoFibreProductFst test ι
  let v := StackOver.twoFibreProductSnd test ι
  let f : StackOver.Hom Q (stableMapDMRealization Y n₁ β₁) :=
    show Q.toOver ⟶ (stableMapDMRealization Y n₁ β₁).toOver from u ≫ x
  let f' : StackOver.Hom Q (stableMapDMRealization Y n₂ β₂) :=
    show Q.toOver ⟶ (stableMapDMRealization Y n₂ β₂).toOver from u ≫ y
  have hQp := matchedStack_isProper hP hT hW test ht ι
  -- the point of the matched locus under an object of `Q`
  let w (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ W.left :=
    pt (yoneda.obj W.left) ((v.left.app ⟨op V⟩).toFunctor.obj z)
  have hl (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj L.left)
        (((evaluationProductMorphism Y n₁ β₁).left.app ⟨op V⟩).toFunctor.obj
          ((f.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.fst a.left b.left :=
    matched_value hι ex (pullback.lift_fst _ _ _) V z
  have hr (V : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
      pt (yoneda.obj R.left)
        (((evaluationProductMorphism Y n₂ β₂).left.app ⟨op V⟩).toFunctor.obj
          ((f'.left.app ⟨op V⟩).toFunctor.obj z)) = w V z ≫ pullback.snd a.left b.left :=
    matched_value hι ey (pullback.lift_snd _ _ _) V z
  obtain ⟨p, hp, ⟨G⟩⟩ := oneNode_cutMap Y β₁ β₂ β hβ
    i₁ i₂ e hQ hQp hM f f' (fun V z => by
      rw [hl, hr, Category.assoc, Category.assoc]
      exact congrArg (w V z ≫ ·) pullback.condition)
  exact ⟨⟨hX, hX', hM, P, hP, x, y, prod, hT, hW, test, ι, reg, hι, ht, ex, ey, p, hp, G⟩⟩

/-- The boundary term of every splitting of the class and of the tail marks exists. -/
theorem trrBoundaryCycle_exists (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s)) : ∃ z, trrBoundaryCycle Y β δ I z := by
  obtain ⟨e, el, er⟩ := trrMarks_exists I
  obtain ⟨C⟩ := oneNodeCut_exists Y δ (β - δ) β (add_sub_cancel δ β) (Fin.last (I.card + 1))
    (0 : Fin (Iᶜ.card + 3)) e
  exact ⟨_, C.trrBoundaryCycle Y β δ I e el er⟩

end HodgeAtoms
