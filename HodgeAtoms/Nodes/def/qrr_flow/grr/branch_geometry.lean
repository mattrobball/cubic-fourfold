module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_assembly
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_glue_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
local notation "z(" A "," n "," b ";" Z "," w ")" =>
  (⟨Z, w⟩ : Pseudofunctor.CoGrothendieck M(A,n,b).X.toSchPseudofunctor)
/-- A curve pulled back to a test scheme is a pushout of two given branches along their sections, with the common section mapping to the prescribed point. -/
def qrrSchemeBranchSquare {X V Z L R : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    (g₁ : L ⟶ Z) (g₂ : R ⟶ Z) (s₁ : Z ⟶ L) (s₂ : Z ⟶ R) : Prop :=
    ∃ (C : Scheme.{0}) (a : C ⟶ X) (g : C ⟶ Z) (l : L ⟶ C) (r : R ⟶ C),
      IsPullback a g p (inc ≫ p) ∧ IsPushout s₁ s₂ l r ∧
      l ≫ g = g₁ ∧ r ≫ g = g₂ ∧ s₁ ≫ l ≫ a = inc

/-- The branch square condition is equivalent to the existence of a common scheme giving both the pullback and the pushout, with the specified projections and node. -/
theorem qrrSchemeBranchSquare_iff {X V Z L R : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    (g₁ : L ⟶ Z) (g₂ : R ⟶ Z) (s₁ : Z ⟶ L) (s₂ : Z ⟶ R) :
    qrrSchemeBranchSquare p inc g₁ g₂ s₁ s₂ ↔
    ∃ (C : Scheme.{0}) (a : C ⟶ X) (g : C ⟶ Z) (l : L ⟶ C) (r : R ⟶ C),
      IsPullback a g p (inc ≫ p) ∧ IsPushout s₁ s₂ l r ∧
      l ≫ g = g₁ ∧ r ≫ g = g₂ ∧ s₁ ≫ l ≫ a = inc := Iff.rfl

/-- The pointed pullback of a curve is the pushout along the specified marks of the two given families of stable maps. -/
def qrrStableBranchSquare {X V Z : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    {A : SmoothProjectiveComplexVariety} {n m : ℕ} {d₁ d₂ : H₂(A)} (i : Fin n) (j : Fin m)
    (v : (schemeStack Z).toSchPseudofunctor ⟶ M(A,n,d₁).X.toSchPseudofunctor)
    (w : (schemeStack Z).toSchPseudofunctor ⟶ M(A,m,d₂).X.toSchPseudofunctor) : Prop :=
    let x := (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
    let y := (w.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
    qrrSchemeBranchSquare p inc (stableMapCurveBase z(A,n,d₁;Z,x))
      (stableMapCurveBase z(A,m,d₂;Z,y)) (stableMapCurveMark i z(A,n,d₁;Z,x)).1
      (stableMapCurveMark j z(A,m,d₂;Z,y)).1

/-- The stable map branch square condition is the scheme branch square condition for the two curves and marks evaluated at the identity of the test scheme. -/
theorem qrrStableBranchSquare_iff {X V Z : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    {A : SmoothProjectiveComplexVariety} {n m : ℕ} {d₁ d₂ : H₂(A)} (i : Fin n) (j : Fin m)
    (v : (schemeStack Z).toSchPseudofunctor ⟶ M(A,n,d₁).X.toSchPseudofunctor)
    (w : (schemeStack Z).toSchPseudofunctor ⟶ M(A,m,d₂).X.toSchPseudofunctor) :
    qrrStableBranchSquare p inc i j v w ↔
    let x := (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
    let y := (w.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
    qrrSchemeBranchSquare p inc (stableMapCurveBase z(A,n,d₁;Z,x))
      (stableMapCurveBase z(A,m,d₂;Z,y)) (stableMapCurveMark i z(A,n,d₁;Z,x)).1
      (stableMapCurveMark j z(A,m,d₂;Z,y)).1 := Iff.rfl

/-- If two families glue after an extra marking is placed at the gluing mark of the first family, the original families glue with the induced numbering after that extra marking is forgotten and the curve stabilized. -/
theorem qrrBranchForget (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n,β)) (y : StackOver.Hom Q M(Y,m,γ))
    (g : StackOver.Hom Q M(Y,k+1,δ)) (sec : ForgettingMarkedSection Y n β h i)
    (P : OneNodeCutGluing Y i.succ j p (show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom) y g) :
    ∃ w : StackOver.Hom Q M(Y,k,δ), Nonempty (OneNodeCutGluing Y i j e x y w) := by
  let a := show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom
  obtain ⟨G⟩ := qrrForgetAssembly Y p0 pl pr h s a y g sec
    (fun z => ⟨(x.left.app ⟨op z.base⟩).toFunctor.obj z.fiber, ⟨Iso.refl _⟩⟩) P
  let w := show Q.toOver ⟶ M(Y,k,δ).toOver from g ≫
    (actualStabilizationStableRange Y k δ s).2.val.2.1
  obtain ⟨l⟩ := forgettingSection_retraction_iso Y n β h i sec
  let t := (actualStabilizationStableRange Y n β h).2.val.2.1
  refine ⟨w,cutGluingTransport (Q := Q) (Q' := Q) (𝟙 Q.toOver)
    (x := show Q.toOver ⟶ M(Y,n,β).toOver from a ≫ t) (y := y) (g := w)
    (x' := x) (y' := y) (g' := w) ?_ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) y.left)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) w.left) G⟩
  exact (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (a.left ≫ t.left)) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) x.left sec.hom.left t.left) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left l ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left

/-- Over an empty test scheme the two branches form a pushout presenting the pulled back curve. -/
theorem qrrBranchEmpty {X V Z L R : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    (g₁ : L ⟶ Z) (g₂ : R ⟶ Z) (s₁ : Z ⟶ L) (s₂ : Z ⟶ R) (h : IsEmpty ↥Z) :
    qrrSchemeBranchSquare p inc g₁ g₂ s₁ s₂ := by
  have : IsEmpty ↥L := ⟨fun l => h.false (g₁ l)⟩
  have : IsEmpty ↥R := ⟨fun r => h.false (g₂ r)⟩
  refine ⟨Z,inc,𝟙 Z,g₁,g₂,?_,?_,Category.comp_id _,Category.comp_id _,isInitialOfIsEmpty.hom_ext _ _⟩
  · refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd) ?_ (fun c => Category.comp_id _) ?_⟩⟩
    · intro c
      have : IsEmpty ↥c.pt := ⟨fun x => h.false (c.snd x)⟩
      exact isInitialOfIsEmpty.hom_ext _ _
    · intro c m _ hm
      exact (Category.comp_id _).symm.trans hm
  · refine ⟨⟨isInitialOfIsEmpty.hom_ext _ _⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun c => s₁ ≫ c.inl) (fun c => isInitialOfIsEmpty.hom_ext _ _)
      (fun c => isInitialOfIsEmpty.hom_ext _ _) (fun c m _ _ => isInitialOfIsEmpty.hom_ext _ _)⟩⟩

/-- When the ambient degree is zero and there are fewer than three markings the ambient base of a scheme cover is empty. -/
theorem qrrCoverBaseEmpty {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {d : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable d) (hs : ¬ (d ≠ 0 ∨ 3 ≤ n + 1))
    (hne : Nonempty ↥c.ambientBase.left) : False := by
    push Not at hs
    obtain ⟨hd,hn⟩ := hs
    subst d
    obtain ⟨H, hH⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety A
    obtain ⟨N, j, hj, -⟩ := HodgeAtoms.isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
    have : AlgebraicGeometry.IsClosedImmersion j.left := hj
    have hempty := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} A (n + 1) 0
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A (n + 1) 0)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} A (n + 1) 0) N j
      (by dsimp only; simp; omega)).1
    have hobj := (c.ambientChart.left.app ⟨op c.ambientBase.left⟩).toFunctor.obj
      ⟨⟨𝟙 c.ambientBase.left⟩⟩
    obtain ⟨⟨U, x⟩, hx⟩ := hobj
    have hx' : U.left = c.ambientBase.left := hx
    exact (hempty U (by rw [hx']; exact hne)).false x

end HodgeAtoms
