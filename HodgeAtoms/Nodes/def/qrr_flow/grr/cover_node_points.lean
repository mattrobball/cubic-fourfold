module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.sides
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.common_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.cut_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cover
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_geometric_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_pieces
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».qrr_flow.grr.chosen_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_splitting
import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_chart
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "Fam(" Y "," m ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) m)

-- Orient at the last (right) mark, even when the left component has no old mark.
private theorem qrrRightBranchRanges {K : Type} [Field K] [IsAlgClosed K] {n m n' m' k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n} {Q : PointedPrestableFamily (Spec (.of K)) m}
    {P' : PointedPrestableFamily (Spec (.of K)) n'} {Q' : PointedPrestableFamily (Spec (.of K)) m'}
    {D : PointedPrestableFamily (Spec (.of K)) k} {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total} {l' : P'.total ⟶ D.total} {r' : Q'.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) (c' : QrrFibreCut P' Q' D a' b' e' l' r')
    (node : P.marking a ≫ l = P'.marking a' ≫ l') (v : {i // i ≠ b}) (v' : {i // i ≠ b'})
    (hv : e (.inr v) = e' (.inr v')) :
    Set.range l = Set.range l' ∧ Set.range r = Set.range r' := by
  obtain ⟨il, ir, _, cov⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po
  obtain ⟨il', ir', _, cov'⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c'.po
  obtain ⟨al, ar, x, ix⟩ := qrrFibreSeparation c
  obtain ⟨al', ar', y, iy⟩ := qrrFibreSeparation c'
  obtain ⟨cl, dl⟩ := qrrBranchPuncture P a l _ al
  obtain ⟨cr, dr⟩ := qrrBranchPuncture Q b r _ ar
  obtain ⟨ca, da⟩ := qrrBranchPuncture P' a' l' _ al'
  obtain ⟨cb, db⟩ := qrrBranchPuncture Q' b' r' _ ar'
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  have hx : (P.marking a ≫ l) o = x := by
    have : (P.marking a ≫ l) o ∈ Set.range l ∩ Set.range r :=
      ⟨⟨_, rfl⟩, ⟨Q.marking b o, by rw [c.po.w]; rfl⟩⟩
    simpa [ix] using this
  have hy : (P'.marking a' ≫ l') o = y := by
    have : (P'.marking a' ≫ l') o ∈ Set.range l' ∩ Set.range r' :=
      ⟨⟨_, rfl⟩, ⟨Q'.marking b' o, by rw [c'.po.w]; rfl⟩⟩
    simpa [iy] using this
  have hxy : y = x := by rw [← hx, ← hy, node]
  rw [hxy] at iy
  have mark : ∀ {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n} {a : Fin n} {l : P.total ⟶ D.total} {Q : PointedPrestableFamily (Spec (.of K)) m}
      {b : Fin m} {e : OneNodeMarks a b ≃ Fin k} {r : Q.total ⟶ D.total},
      QrrFibreCut P Q D a b e l r → r ⁻¹' Set.range l = Set.range (Q.marking b) →
      ∀ w, D.marking (e (.inr w)) o ∈ Set.range r \ Set.range l := by
    intro n m P a l Q b e r c ar w
    rw [← c.rm w, Scheme.Hom.comp_apply]
    refine ⟨⟨_, rfl⟩, fun h => ?_⟩
    have h : Q.marking w.val o ∈ r ⁻¹' Set.range l := h
    rw [ar] at h
    exact Set.disjoint_left.mp (Q.pairwise_disjoint_range w.property) ⟨o, rfl⟩ h
  exact And.symm (closed_cut_eq r.isClosedEmbedding.isClosed_range l.isClosedEmbedding.isClosed_range
    r'.isClosedEmbedding.isClosed_range l'.isClosedEmbedding.isClosed_range
    (by rw [Set.union_comm]; exact Set.eq_univ_of_forall cov)
    (by rw [Set.union_comm]; exact Set.eq_univ_of_forall cov')
    ((Set.inter_comm _ _).trans ix) ((Set.inter_comm _ _).trans iy) (mark c ar v)
    (by rw [hv]; exact mark c' ar' v') cr cb dr dl db da)

private theorem qrrRightFamilyRanges {Y : SmoothProjectiveComplexVariety} {n m n' m' k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {P : Fam(Y,n)} {Q : Fam(Y,m)} {P' : Fam(Y,n')} {Q' : Fam(Y,m')} {D D' : Fam(Y,k)}
    (g : OneNodeGlued a b e P Q D) (g' : OneNodeGlued a' b' e' P' Q' D') (f : D ≅ D')
    (node : g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking a ≫ g.left ≫ markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ P'.fiber.of.obj.curve.marking a' ≫ g'.left)
    (v : {i // i ≠ b}) (v' : {i // i ≠ b'}) (hv : e (.inr v) = e' (.inr v'))
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ D.base.left) :
    let π := pullback.fst D.fiber.of.obj.curve.toBase s
    (π ⁻¹' Set.range g.left = π ⁻¹' ((markedMapCurveMap f.hom) ⁻¹' Set.range g'.left)) ∧
    (π ⁻¹' Set.range g.right = π ⁻¹' ((markedMapCurveMap f.hom) ⁻¹' Set.range g'.right)) := by
  obtain ⟨l, r, c, el, er, h⟩ := qrrFibreLift Y g (𝟙 D) s
  obtain ⟨l', r', c', el', er', h'⟩ := qrrFibreLift Y g' f.hom s
  have hf : markedMapCurveMap f.hom ≫ markedMapCurveMap f.inv = 𝟙 _ := by
    rw [← markedMapCurveMap_comp, f.hom_inv_id, markedMapCurveMap_id]
  have hn : ((P.fiber.of.obj.pullback ((s ≫ (𝟙 D : D ⟶ D).base.left) ≫ g.baseLeft.inv.left)).curve.marking a) ≫ l =
      ((P'.fiber.of.obj.pullback ((s ≫ f.hom.base.left) ≫ g'.baseLeft.inv.left)).curve.marking a') ≫ l' := by
    apply pullback.hom_ext
    · have h0 : l ≫ pullback.fst D.fiber.of.obj.curve.toBase s = pullback.fst _ _ ≫ g.left := by
        rw [markedMapCurveMap_id, Category.comp_id] at h
        exact h
      have m₁ := P.fiber.of.obj.curve.pullback_marking_fst
        ((s ≫ (𝟙 D : D ⟶ D).base.left) ≫ g.baseLeft.inv.left) a
      have m₂ := P'.fiber.of.obj.curve.pullback_marking_fst
        ((s ≫ f.hom.base.left) ≫ g'.baseLeft.inv.left) a'
      have hf' : markedMapCurveMap f.inv ≫ markedMapCurveMap f.hom = 𝟙 _ := by
        rw [← markedMapCurveMap_comp, f.inv_hom_id, markedMapCurveMap_id]
      have : IsIso (markedMapCurveMap f.hom) := ⟨markedMapCurveMap f.inv, hf, hf'⟩
      have hid : (𝟙 D : D ⟶ D).base.left = 𝟙 _ := rfl
      apply (cancel_mono (markedMapCurveMap f.hom)).mp
      refine (congrArg (· ≫ markedMapCurveMap f.hom) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h0).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) m₁))))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h').trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g'.left) m₂))))).symm)
      rw [hid, Category.comp_id]
      simp only [Category.assoc]
      exact congrArg (s ≫ ·) node
    · exact (Category.assoc _ _ _).trans ((congrArg _ c.left).trans
        ((PointedPrestableFamily.marking_comp_toBase _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg _ c'.left).trans
            (PointedPrestableFamily.marking_comp_toBase _ _))).symm))
  obtain ⟨le, re⟩ := qrrRightBranchRanges c c' hn v v' hv
  rw [markedMapCurveMap_id, Category.comp_id] at el er
  exact ⟨el.symm.trans (le.trans el'), er.symm.trans (re.trans er')⟩

private theorem qrrRightNodeDegree {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n m k : ℕ}
    {a₀ : Fin n} {b : Fin m} {e : OneNodeMarks a₀ b ≃ Fin k} (v : {i // i ≠ b})
    {δ δ₂ δ' δ₂' : H₂(Y)} {Q Q' : StackOver S₀}
    {x : StackOver.Hom Q M(Y,n,δ)} {y : StackOver.Hom Q M(Y,m,δ₂)} {g : StackOver.Hom Q M(Y,k,β)}
    {x' : StackOver.Hom Q' M(Y,n,δ')} {y' : StackOver.Hom Q' M(Y,m,δ₂')} {g' : StackOver.Hom Q' M(Y,k,β)}
    {G : OneNodeCutGluing Y a₀ b e x y g} {G' : OneNodeCutGluing Y a₀ b e x' y' g'}
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} {ν' : StackInGroupoids.Hom Q'.X U.U} (h : G.IsNode U ν)
    (h' : G'.IsNode U ν') (K : Type) [Field K] [IsAlgClosed K]
    (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) (z' : Q'.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (i : Nonempty (at(ν,(Spec (.of K))).obj z ≅ at(ν',(Spec (.of K))).obj z')) : δ = δ' := by
  obtain ⟨θ, hθ⟩ := (h.nonempty_iso_iff h' (Spec (.of K)) z z').1 i
  let f : fam(g,Y,k,β).obj ⟨Spec (.of K), z⟩ ≅ fam(g',Y,k,β).obj ⟨Spec (.of K), z'⟩ :=
    (stableMapFamily Y k β).mapIso ((Pseudofunctor.CoGrothendieck.ι
      (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,k,β))) (Spec (.of K))).mapIso θ)
  obtain ⟨b, hb⟩ := G.baseLeft ⟨Spec (.of K), z⟩
  obtain ⟨b', hb'⟩ := G'.baseLeft ⟨Spec (.of K), z'⟩
  obtain ⟨a, ha⟩ := G.node_toBase (Spec (.of K)) z
  obtain ⟨a', ha'⟩ := G'.node_toBase (Spec (.of K)) z'
  have hf : f.hom.base.left = eqToHom (a.symm.trans a') := by
    have h₁ := congrArg (· ≫ (fam(g',Y,k,β).obj ⟨Spec (.of K), z'⟩).fiber.of.obj.curve.toBase) hθ
    have h₃ := (markedMapCurveMap_cartesian f.hom).1.w
    have h₄ := (congrArg (· ≫ f.hom.base.left) ha).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₃.symm).trans ((Category.assoc _ _ _).symm.trans (h₁.trans ha'))))
    rw [← cancel_epi (eqToHom a), eqToHom_trans]
    exact h₄
  let L := G.glue ⟨Spec (.of K), z⟩
  let R := G'.glue ⟨Spec (.of K), z'⟩
  have node : L.baseLeft.inv.left ≫ (fam(x,Y,n,δ).obj ⟨Spec (.of K), z⟩).fiber.of.obj.curve.marking a₀ ≫
      L.left ≫ markedMapCurveMap f.hom = f.hom.base.left ≫ R.baseLeft.inv.left ≫
      (fam(x',Y,n,δ').obj ⟨Spec (.of K), z'⟩).fiber.of.obj.curve.marking a₀ ≫ R.left := by
    have h₅ := congrArg (eqToHom a.symm ≫ ·) hθ
    dsimp only [L, R]
    rw [over_inv_left_eq_eqToHom _ hb, over_inv_left_eq_eqToHom _ hb', hf]
    simp only [Category.assoc, eqToHom_trans_assoc] at h₅ ⊢
    exact h₅
  obtain ⟨l, r, hl, hr⟩ := L.exists_iso_of_range R f
    (qrrGeometricCover _ _ _ fun K _ _ p => (qrrRightFamilyRanges L R f node v v rfl K p).1)
    (qrrGeometricCover _ _ _ fun K _ _ p => (qrrRightFamilyRanges L R f node v v rfl K p).2)
  obtain ⟨⟨u, -, -⟩, -⟩ := qrrGluedLeftArrow L R f l r hl hr node
  have : Nonempty (fam(x,Y,n,δ).obj ⟨Spec (.of K), z⟩).base.left :=
    ⟨L.baseLeft.inv.left (eqToHom a (IsLocalRing.closedPoint K))⟩
  exact degree_eq_of_family_hom u (stableMapFamily_degree x _) (stableMapFamily_degree x' _)

private theorem qrrCoverCutRange {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {δ : H₂(A)} (hδ : d₁+d₂ = δ) (s : δ ≠ 0 ∨ 3 ≤ n+1)
    {hM : IsDeligneMumford M(A,n+1,δ).X} (W : StableMapMarkedCotangentPresentation A (n+1) δ hM)
    (f : StackInGroupoids.Hom M(A,n+2,δ).X W.U) (he : f.IsFiberwiseEquiv)
    (hf : QrrMarkedPointLaw A (n+1) δ s W f)
    {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (el : ∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
      (I.orderEmbOfFin rfl t).castSucc)
    (er : ∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last n) t)
    (C : OneNodeCut A d₁ d₂ δ (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)
    {ν : StackInGroupoids.Hom C.stack.X W.U} (hν : C.glue.IsNode W ν)
    (r : StackPoints M(A,n+2,δ).X) :
    (cast (by rw [hδ]) r : StackPoints M(A,n+2,d₁+d₂).X) ∈ Set.range (stackPointsMap D.node.left) ↔
      stackPointsMap f r ∈ Set.range (stackPointsMap ν) := by
  subst δ
  obtain ⟨u,hu,⟨l⟩,⟨rr⟩⟩ := qrrAmbientCut D C
  let w := show C.stack.toOver ⟶ M(A,n+2,d₁+d₂).toOver from u ≫ D.node
  let p := show C.stack.toOver ⟶ D.W.toOver from u ≫ D.toWide
  obtain ⟨G⟩ := cutGluingTransport (Q := D.W) (Q' := C.stack) p
    (x := D.wideLeft) (y := D.wideRight) (g := D.glue)
    (x' := show C.stack.toOver ⟶ M(A,I.card+2,d₁).toOver from C.first ≫ D.sec.hom)
    (y' := C.second) (g' := w)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.wideLeft.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.toWide_left.some ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.left.left D.sec.hom.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) l D.sec.hom.left)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.wideRight.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.toWide_right.some ≪≫ rr)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.glue.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.node_eq.some) D.gluing
  have eq : ∀ q, stackPointsMap ν q = stackPointsMap f (stackPointsMap D.node.left (stackPointsMap u.left q)) := by
    intro q
    obtain ⟨⟨T,hT,z⟩,rfl⟩ := StackPoints.exists_rep q
    let v := at(u.left,T).obj z
    refine Eq.trans ?_ (congrArg (stackPointsMap f) ((congrArg (stackPointsMap D.node.left)
      (stackPointsMap_mk u.left T hT z)).trans (stackPointsMap_mk D.node.left T hT v))).symm
    refine stackPointsMap_mk_eq_of_iso hT ν f z (at(D.node.left,T).obj v) ?_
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
    exact qrrChosenPoint A (i := Fin.last I.card) (e := e) (p := D.marks)
      D.marks_extra pl pr D.stableLeft s W f hf D.sec C.glue G hν T z
  change r ∈ Set.range (stackPointsMap D.node.left) ↔ _
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := (stackPointsMap_bijective_of_isFiberwiseEquiv _ hu).2 p
    exact ⟨q,eq q⟩
  · rintro ⟨q,hq⟩
    exact ⟨_,(stackPointsMap_bijective_of_isFiberwiseEquiv _ he).1 ((eq q).symm.trans hq)⟩

private theorem qrrCoverCutType {n : ℕ}
    {e : ∀ I : Finset (Fin n), OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (el : ∀ I t, e I (.inl ⟨Fin.castSucc t, (Fin.castSucc_lt_last t).ne⟩) =
      (I.orderEmbOfFin rfl t).castSucc)
    (er : ∀ I t, e I (.inr ⟨Fin.succ t, Fin.succ_ne_zero t⟩) =
      Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last n) t)
    {I J : Finset (Fin n)}
    (h : (Set.range fun u => e I (.inl u)) = (Set.range fun u => e J (.inl u)) ∨
      (Set.range fun u => e I (.inl u)) = Set.range fun u => e J (.inr u)) : I = J := by
  have last (L : Finset (Fin n)) : Fin.last n ∈ Set.range (fun u => e L (.inr u)) := by
    exact ⟨_, (er L (Fin.last Lᶜ.card)).trans (Fin.snoc_last _ _)⟩
  have left (L : Finset (Fin n)) (t : Fin n) :
      t.castSucc ∈ Set.range (fun u => e L (.inl u)) ↔ t ∈ L := by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin L rfl]
    constructor
    · rintro ⟨⟨u,hu⟩, h⟩
      induction u using Fin.lastCases with
      | last => exact (hu rfl).elim
      | cast u => exact ⟨u, Fin.castSucc_injective _ ((el L u).symm.trans h)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_, el L u⟩
  rcases h with h | h
  · ext t
    rw [← left I, ← left J, h]
  · have hh : Fin.last n ∈ Set.range (fun u => e I (.inl u)) := h.symm ▸ last J
    obtain ⟨u,hu⟩ := hh
    obtain ⟨v,hv⟩ := last I
    exact (Sum.inl_ne_inr ((e I).injective (hu.trans hv.symm))).elim

/-- A point determines the splitting set and the two curve classes. -/
theorem qrrCoverNodeUnique {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = δ ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = δ →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2)
    (s : δ ≠ 0 ∨ 3 ≤ n+1) (r : StackPoints M(A,n+2,δ).X) :
    let T := {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
          (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)}
    let P := fun x : T => (cast (by rw [x.2.2.1]) r :
        StackPoints M(A,n+2,x.1.2.1+x.1.2.2).X) ∈ Set.range
      (stackPointsMap (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left)
    ∀ x y, P x → P y → x = y := by
  intro T P x y hx hy
  let W := chosenStableMapMarkedCotangentPresentation A (n+1) δ (stableMapDMRealization_dm A (n+1) δ).1
  obtain ⟨f,he,_,hf⟩ := qrrMarkedPointEquiv A (n+1) δ s W
  choose e el er using fun I : Finset (Fin n) => qrrFlowGRRBoundaryMarks I
  have get (z : T) (hz : P z) :
      ∃ (C : OneNodeCut A z.1.2.1 z.1.2.2 δ (Fin.last z.1.1.card) (0 : Fin (z.1.1ᶜ.card+2)) (e z.1.1))
        (ν : StackInGroupoids.Hom C.stack.X W.U), C.glue.IsNode W ν ∧
        stackPointsMap f.left r ∈ Set.range (stackPointsMap ν) := by
    obtain ⟨C⟩ := oneNodeCut_exists A _ _ δ z.2.2.1 (Fin.last z.1.1.card) 0 (e z.1.1)
    obtain ⟨ν,hν⟩ := C.glue.exists_isNode W
    exact ⟨C,ν,hν,(qrrCoverCutRange (D _ _ z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      z.2.2.1 s W f.left he hf (el _) (er _) C hν r).mp hz⟩
  obtain ⟨C,ν,hν,h₁⟩ := get x hx
  obtain ⟨C',ν',hν',h₂⟩ := get y hy
  obtain ⟨K,_,_,z,z',i⟩ := exists_common_object ν ν' h₁ h₂
  have hI := qrrCoverCutType el er (hν.sides_eq hν' K z z' i)
  have hd : x.1.2.1 = y.1.2.1 := by
    clear hx hy h₁ h₂
    rcases x with ⟨⟨I,a,b⟩,h⟩
    rcases y with ⟨⟨J,c,d⟩,h'⟩
    change I = J at hI
    subst J
    exact qrrRightNodeDegree ⟨Fin.succ 0, Fin.succ_ne_zero _⟩ hν hν' K z z' i
  apply Subtype.ext
  refine Prod.ext hI (Prod.ext hd (add_left_cancel (a := x.1.2.1) ?_))
  exact x.2.2.1.trans (by rw [hd, y.2.2.1])

local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)

/-- Every point above the ambient singular locus arises from a stable splitting. -/
theorem qrrCoverNodeExists {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = δ ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = δ →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2)
    (s : δ ≠ 0 ∨ 3 ≤ n+1) (r : StackPoints M(A,n+2,δ).X)
    (B : GWSmoothingAmbient (actualStabilizationStableRange A (n+1) δ s).2.val.2.1)
    (hr : r ∈ Set.range (stackPointsMap (StackOver.twoFibreProductFst B.toTotal B.inc).left)) :
    let T := {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
          (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)}
    let P := fun x : T => (cast (by rw [x.2.2.1]) r :
        StackPoints M(A,n+2,x.1.2.1+x.1.2.2).X) ∈ Set.range
      (stackPointsMap (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left)
    ∃ x, P x := by
  classical
  intro T P
  let W := chosenStableMapMarkedCotangentPresentation A (n+1) δ (stableMapDMRealization_dm A (n+1) δ).1
  obtain ⟨f,he,hπ,hf⟩ := qrrMarkedPointEquiv A (n+1) δ s W
  obtain ⟨chart,et,sj,L,l,hl,u,sq,fp,sing⟩ := qrrCoverNodeChart A n δ s B W f he hπ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  obtain ⟨V,hV⟩ := exists_presentation_sections_iff W
  have := chart.prestable
  have : Flat chart.family :=
    ((atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField _).1
      PrestableFamily.atWorstNodalOfRelativeDimensionOne).1
  let ι := (StackOver.twoFibreProductFst B.toTotal B.inc).left
  let i := ι.vcomp f.left
  obtain ⟨q,hq⟩ := hr
  obtain ⟨K,_,_,hK,z,rfl⟩ := StackPoints.exists_isAlgClosed_rep q
  let X := Spec (.of K)
  let o := (i.app ⟨op X⟩).toFunctor.obj z
  obtain ⟨k,μ,⟨t⟩⟩ := exists_schemeOverStack_hom (Q := U(W,M(A,n+1,δ))) o
  let idX : (schemeOverStack (Over.mk k)).X.toSchPseudofunctor.obj ⟨op X⟩ := ⟨⟨𝟙 X⟩⟩
  have link := V.exists_lift_iff_notMem_smoothLocus (isTwoCartesian_of_squareAt chart.cartesian)
    fp et sj sq sing K ((μ.left.app ⟨op X⟩).toFunctor.obj idX) (IsLocalRing.closedPoint K)
  obtain ⟨J,hJ⟩ := exists_isNode_of_notMem_smoothLocus W V hV μ (IsLocalRing.closedPoint K)
    (link.1 ⟨z,⟨t.symm⟩⟩)
  obtain ⟨H,hm,hn⟩ : ∃ H : Set (Fin (n+1)), (H = J ∨ H = Jᶜ) ∧ Fin.last n ∉ H := by
    by_cases h : Fin.last n ∈ J
    · exact ⟨Jᶜ,.inr rfl,fun h' => h' h⟩
    · exact ⟨J,.inl rfl,h⟩
  let I := Finset.univ.filter fun j : Fin n => j.castSucc ∈ H
  have hI (j : Fin n) : j ∈ I ↔ j.castSucc ∈ H := by simp [I]
  obtain ⟨e,el,er⟩ := qrrFlowGRRBoundaryMarks I
  have left : ∀ j, e (.inl j) ∈ H := by
    rintro ⟨v,hv⟩
    induction v using Fin.lastCases with
    | last => exact (hv rfl).elim
    | cast v =>
      rw [el]
      exact (hI _).mp (I.orderEmbOfFin_mem rfl v)
  have right : ∀ j, e (.inr j) ∉ H := by
    rintro ⟨v,hv⟩
    induction v using Fin.cases with
    | zero => exact (hv rfl).elim
    | succ v =>
      rw [er]
      induction v using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hn
      | cast v =>
        rw [Fin.snoc_castSucc]
        exact fun h => Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl v) ((hI _).mpr h)
  obtain ⟨a,b,x,y,g,G,hG⟩ := hJ H hm _ _ e left right
  have : Nonempty X := ⟨IsLocalRing.closedPoint K⟩
  have hδ := G.class_add X idX
  obtain ⟨ha,ra⟩ := qrrRepresentedFamily (Y := A) (n := I.card+1) (β := a)
    ((x.left.app ⟨op X⟩).toFunctor.obj idX)
  obtain ⟨hb,rb⟩ := qrrRepresentedFamily (Y := A) (n := Iᶜ.card+2) (β := b)
    ((y.left.app ⟨op X⟩).toFunctor.obj idX)
  obtain ⟨C⟩ := oneNodeCut_exists A a b δ hδ (Fin.last I.card) 0 e
  obtain ⟨ν,hν⟩ := C.glue.exists_isNode W
  obtain ⟨w,⟨hw⟩⟩ := C.exists_point_of_gluing hν hG X idX
  refine ⟨⟨(I,a,b),(hS (a,b)).mpr ⟨hδ,ra,rb⟩,hδ,ha,hb⟩, ?_⟩
  refine (qrrCoverCutRange (D I (a,b) hδ ha hb) hδ s W f.left he hf el er C hν r).mpr ?_
  refine ⟨StackPoints.mk ⟨X,hK,w⟩, ?_⟩
  exact (stackPointsMap_mk_eq_of_iso hK ν i w z ⟨hw ≪≫ t⟩).trans
    ((congrFun (stackPointsMap_comp_of_iso ι f.left i (Iso.refl _)) (StackPoints.mk ⟨X,hK,z⟩)).symm.trans
      (congrArg (stackPointsMap f.left) hq))

end HodgeAtoms
