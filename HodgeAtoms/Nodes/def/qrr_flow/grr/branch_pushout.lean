module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_geometry
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.chosen_point
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_assembly
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.cut_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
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
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

set_option quotPrecheck false
open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

/-- In the stable range, the pullback of a chart of the universal curve to a node obtained by gluing with an extra marking is the pushout of the original branches at their distinguished marks. -/
theorem qrrCoverBranchStable (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n,β)) (y : StackOver.Hom Q M(Y,m,γ))
    (g : StackOver.Hom Q M(Y,k+1,δ)) (sec : ForgettingMarkedSection Y n β h i)
    (P : OneNodeCutGluing Y i.succ j p (show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom) y g)
    {X S Z : Scheme.{0}} (q : X ⟶ S) (inc : Z ⟶ X)
    {a : StackInGroupoids.Hom (schemeStack X) M(Y,k+1,δ).X}
    {b : StackInGroupoids.Hom (schemeStack S) M(Y,k,δ).X}
    (cart : IsTwoCartesian a (schemeStackMap q)
      (actualStabilizationStableRange Y k δ s).2.val.2.1.left b)
    (u : (schemeStack Z).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) g.left a) :
    qrrStableBranchSquare q inc i j (u ≫ x.left) (u ≫ y.left) := by
  have := degreeStableMapProperty_isClosed Y k δ
  let W := chosenStableMapMarkedCotangentPresentation Y k δ (stableMapDMRealization_dm Y k δ).1
  obtain ⟨K,hK,⟨eK⟩,hk⟩ := qrrMarkedPointEquiv Y k δ s W
  obtain ⟨w,⟨G⟩⟩ := qrrBranchForget Y p0 pl pr h s x y g sec P
  obtain ⟨ν,hν⟩ := G.exists_isNode W
  obtain ⟨A,hA⟩ := exists_presentation_sections_iff W
  let z := val(u,Z,⟨⟨𝟙 Z⟩⟩)
  obtain ⟨θ,hθ⟩ := hν.exists_value_iso A hA Z z
  obtain ⟨ψ⟩ := qrrChosenPoint Y p0 pl pr h s W K.left hk sec G P hν Z z
  let t := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.twoCell.some ⟨op Z⟩)).app ⟨⟨𝟙 Z⟩⟩
  have eq : 𝟙 Z ≫ inc = inc := Category.id_comp _
  have eps : val(g.left,Z,z) ≅ val(a,Z,⟨⟨inc⟩⟩) :=
    t ≪≫ eqToIso (congrArg (fun f : Z ⟶ X => val(a,Z,⟨⟨f⟩⟩)) eq)
  obtain ⟨a',pb,he⟩ := qrrSchemeSectionPoint q inc A cart K.left hK eK _ _ _ θ hθ
    (ψ ≪≫ (K.left.app ⟨op Z⟩).toFunctor.mapIso eps)
  obtain ⟨L,R,⟨l,r⟩,⟨hl,hr⟩,_,po,_⟩ := exists_glued_curve_maps_app
    (CoGrothendieck.map x.left) (CoGrothendieck.map y.left) (CoGrothendieck.map w.left)
    (stableMapFamily Y n β) (stableMapFamily Y m γ) (stableMapFamily Y k δ)
    G.glue G.baseLeft G.baseRight G.left_comm G.right_comm (fun z => z.base)
    (fun z => stableMapFamily_base ((CoGrothendieck.map x.left).obj z))
    (fun z => stableMapFamily_base ((CoGrothendieck.map y.left).obj z))
    (fun z => stableMapFamily_base ((CoGrothendieck.map w.left).obj z))
  let o : CoGrothendieck Q.X.toSchPseudofunctor := ⟨Z,z⟩
  rw [qrrStableBranchSquare_iff]
  apply (qrrSchemeBranchSquare_iff _ _ _ _ _ _).mpr
  refine ⟨_,a',_,L.app o,R.app o,pb,po o,hl o,hr o,?_⟩
  rw [l o, ← Category.assoc]
  exact he

/-- The ambient curve pulled back to the scheme of nodes of a splitting type is the pushout of the two stable map families at their gluing sections, with common section mapping to the given node. -/
theorem qrrCoverBranchPushout {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (h : d₁ + d₂ = δ) {Z : Scheme.{0}}
    (inc : Z ⟶ c.ambientCurve.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (u : (schemeStack Z).toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) D.node.left
      (cast (by rw [h]) c.ambientMap : StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left)
    : qrrStableBranchSquare c.ambientProj.left inc (Fin.last I.card) 0 (u ≫ D.left.left)
      (u ≫ D.right.left) := by
  subst δ
  by_cases hs : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1
  · obtain ⟨e,el,er⟩ := qrrFlowGRRBoundaryMarks I
    obtain ⟨P⟩ := cutGluingTransport (Q := D.W) (Q' := D.U) D.toWide
      (x := D.wideLeft) (y := D.wideRight) (g := D.glue)
      (x' := show D.U.toOver ⟶ M(A,I.card+2,d₁).toOver from D.left ≫ D.sec.hom)
      (y' := D.right) (g' := D.node) D.toWide_left.some D.toWide_right.some D.node_eq.some D.gluing
    have pl : ∀ t : {t // t ≠ Fin.last I.card}, ∀ h,
        D.marks (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ := by
      rintro ⟨t,ht⟩
      induction t using Fin.lastCases with
      | last => exact (ht rfl).elim
      | cast t =>
        intro v
        rw [el]
        exact D.marks_left t v
    have pr : ∀ t : {t : Fin (Iᶜ.card+2) // t ≠ 0},
        D.marks (.inr t) = (e (.inr t)).succ := by
      rintro ⟨t,ht⟩
      induction t using Fin.cases with
      | zero => exact (ht rfl).elim
      | succ t => rw [er]; exact D.marks_right t ht
    exact qrrCoverBranchStable A (i := Fin.last I.card) (e := e) (p := D.marks)
      D.marks_extra pl pr D.stableLeft hs D.left D.right D.node D.sec P
      c.ambientProj.left inc (c.ambientSquare hs) u sq
  · rw [qrrStableBranchSquare_iff]
    refine qrrBranchEmpty _ _ _ _ _ _ ⟨fun z => ?_⟩
    have hne : Nonempty ↥c.ambientBase.left := ⟨c.ambientProj.left (inc z)⟩
    exact qrrCoverBaseEmpty c hs hne

end HodgeAtoms
