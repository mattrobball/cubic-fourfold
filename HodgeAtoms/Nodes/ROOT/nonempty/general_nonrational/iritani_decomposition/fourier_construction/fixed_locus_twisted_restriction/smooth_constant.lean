module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Tactic.Choose
public section
open AlgebraicGeometry CategoryTheory Limits
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Smooth-local constancy on rational points implies constancy on a connected base. -/
theorem bigJFixed_smooth_constant {K : Type} [Field K] [IsAlgClosed K]
    (U : Over (Spec (.of K))) [LocallyOfFiniteType U.hom] [PreconnectedSpace U.left]
    (P : (Over.mk (𝟙 (Spec (.of K))) ⟶ U) → Prop)
    (h : ∀ r, ∃ (V : Over (Spec (.of K))) (v : V ⟶ U), Smooth v.left ∧
      ∃ s : Over.mk (𝟙 (Spec (.of K))) ⟶ V, s ≫ v = r ∧ ∀ t, P (t ≫ v) ↔ P r)
    (r t : Over.mk (𝟙 (Spec (.of K))) ⟶ U) : P r → P t := by
  classical
  let S := Spec (.of K)
  let B := Over.mk (𝟙 S)
  let y := IsLocalRing.closedPoint K
  choose V v sm s eq c using h
  let W (p : Prop) : Set U.left :=
    {x | ∃ a : B ⟶ U, (P a ↔ p) ∧ x ∈ Set.range (v a).left}
  have opn (p : Prop) : IsOpen (W p) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨a,ha,hx⟩
    have := sm a
    exact ⟨_,fun z hz => ⟨a,ha,hz⟩,(v a).left.isOpenMap.isOpen_range,hx⟩
  have mem (a : B ⟶ U) : a.left y ∈ W (P a) :=
    ⟨a,Iff.rfl,(s a).left y,congrArg (fun f : B ⟶ U => f.left y) (eq a)⟩
  have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  have cov : Set.univ ⊆ W True ∪ W False := by
    let Z := (W True ∪ W False)ᶜ
    have nz : Z ∩ closedPoints U.left = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,hc⟩
      let a : B ⟶ U := Over.homMk (pointOfClosedPoint U.hom x hc)
        (pointOfClosedPoint_comp U.hom x hc)
      have ha : x ∈ W (P a) := (pointOfClosedPoint_apply U.hom x hc y) ▸
        (show pointOfClosedPoint U.hom x hc y ∈ W (P a) from mem a)
      apply hx
      by_cases hp : P a
      · exact Or.inl (by simpa only [hp] using ha)
      · exact Or.inr (by simpa only [hp] using ha)
    have hz : IsClosed Z := ((opn True).union (opn False)).isClosed_compl
    have e := JacobsonSpace.closure_inter_closedPoints hz
    rw [nz,closure_empty] at e
    exact fun x _ => Classical.byContradiction fun hn => (show x ∈ Z from hn) |>
      fun hx => Set.notMem_empty x (e.symm ▸ hx)
  intro hr
  by_contra ht
  obtain ⟨x,_,⟨a,ha,xa⟩,b,hb,xb⟩ := PreconnectedSpace.isPreconnected_univ _ _
    (opn True) (opn False) cov ⟨_,Set.mem_univ _,by simpa only [hr] using mem r⟩
      ⟨_,Set.mem_univ _,by simpa only [ht] using mem t⟩
  let f := (v a).left
  let g := (v b).left
  have : Smooth f := sm a
  have : Smooth g := sm b
  let X := pullback f g
  have : Nonempty X := by
    have hx : x ∈ Set.range (pullback.fst f g ≫ f) := by
      rw [Scheme.Pullback.range_fst_comp]
      exact ⟨xa,xb⟩
    exact ⟨hx.choose⟩
  let l := pullback.fst f g ≫ f ≫ U.hom
  have : LocallyOfFiniteType l := by unfold l; infer_instance
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace l
  obtain ⟨z,hz⟩ : (closedPoints X).Nonempty := Set.ne_empty_iff_nonempty.mp fun hn =>
    Set.empty_ne_univ (by rw [← closure_empty (X := X), ← hn, closure_closedPoints])
  let u := pointOfClosedPoint l z hz
  have hu : u ≫ l = 𝟙 S := pointOfClosedPoint_comp l z hz
  let i : B ⟶ V a := Over.homMk (u ≫ pullback.fst f g) (by
    rw [← Over.w (v a),Category.assoc]; exact hu)
  let j : B ⟶ V b := Over.homMk (u ≫ pullback.snd f g) (by
    rw [← Over.w (v b),Category.assoc,← pullback.condition_assoc]; exact hu)
  have same : i ≫ v a = j ≫ v b := by
    apply Over.OverMorphism.ext
    change (u ≫ pullback.fst f g) ≫ f = (u ≫ pullback.snd f g) ≫ g
    rw [Category.assoc,pullback.condition,Category.assoc]
  exact hb.mp ((c b j).mp (same ▸ (c a i).mpr (ha.mpr trivial)))
end HodgeAtoms
