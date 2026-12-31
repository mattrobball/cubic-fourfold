module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_geometric_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_range_avoid
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dense
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_factor
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_restrict
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_pieces
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_labels
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "Fam(" Y "," m ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) m)

/-- Two ways of writing a space as the union of two closed sets that meet in the same point `x`, such that the two
first sets are connected away from `x` and share a further point, are equal. -/
theorem closed_cut_eq {X : Type} [TopologicalSpace X] {L R A B : Set X} {x p : X}
    (lc : IsClosed L) (rc : IsClosed R) (ac : IsClosed A) (bc : IsClosed B)
    (lr : L ∪ R = Set.univ) (ab : A ∪ B = Set.univ) (ix : L ∩ R = {x}) (iy : A ∩ B = {x})
    (lp : p ∈ L \ R) (ap : p ∈ A \ B) (cl : IsPreconnected (L \ R)) (ca : IsPreconnected (A \ B))
    (dl : closure (L \ R) = L) (dr : closure (R \ L) = R)
    (da : closure (A \ B) = A) (db : closure (B \ A) = B) : L = A ∧ R = B := by
  have key : ∀ {L R A B : Set X}, IsClosed A → IsClosed B → A ∪ B = Set.univ → L ∩ R = {x} → A ∩ B = {x} →
      p ∈ L \ R → p ∈ A \ B → IsPreconnected (L \ R) → closure (L \ R) = L → L ⊆ A := by
    intro L R A B ac bc ab ix iy lp ap cl dl
    have hs : L \ R ⊆ A := by
      by_contra hn
      obtain ⟨q, hq, hqa⟩ := Set.not_subset.mp hn
      have hqb : q ∈ B := ((ab.symm ▸ Set.mem_univ q : q ∈ A ∪ B)).resolve_left hqa
      obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.mp cl A B ac bc (by rw [ab]; exact Set.subset_univ _)
        ⟨p, lp, ap.1⟩ ⟨q, hq, hqb⟩
      have hzx : z = x := by simpa [iy] using hz'
      have hx : x ∈ L ∩ R := by rw [ix]; rfl
      exact hz.2 (hzx ▸ hx.2)
    rw [← dl]
    exact closure_minimal hs ac
  have hLA : L = A := (key ac bc ab ix iy lp ap cl dl).antisymm (key lc rc lr iy ix ap lp ca da)
  refine ⟨hLA, ?_⟩
  have hc : ∀ {L R : Set X}, L ∪ R = Set.univ → R \ L = Lᶜ := by
    intro L R h
    ext z
    have hz : z ∈ L ∪ R := h.symm ▸ Set.mem_univ z
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    exact ⟨fun h => h.2, fun h => ⟨hz.resolve_left h, h⟩⟩
  rw [← dr, ← db, hc lr, hc ab, hLA]

/-- Two decompositions of one curve over an algebraically closed field at the same node, with one common mark on the
first pieces, have the same two pieces, and the two pieces carry the same marks. -/
theorem QrrFibreCut.range_eq_of_node {K : Type} [Field K] [IsAlgClosed K] {n m n' m' k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n} {Q : PointedPrestableFamily (Spec (.of K)) m}
    {P' : PointedPrestableFamily (Spec (.of K)) n'} {Q' : PointedPrestableFamily (Spec (.of K)) m'}
    {D : PointedPrestableFamily (Spec (.of K)) k} {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total} {l' : P'.total ⟶ D.total} {r' : Q'.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) (c' : QrrFibreCut P' Q' D a' b' e' l' r')
    (node : P.marking a ≫ l = P'.marking a' ≫ l') (t : {i // i ≠ a}) (t' : {i // i ≠ a'})
    (ht : e (.inl t) = e' (.inl t')) (v : {i // i ≠ b}) (v' : {i // i ≠ b'}) :
    Set.range l = Set.range l' ∧ Set.range r = Set.range r' ∧
      (∀ u w, e (.inl u) ≠ e' (.inr w)) ∧ (∀ u w, e (.inr w) ≠ e' (.inl u)) := by
  obtain ⟨il, ir, _, cov⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po
  obtain ⟨il', ir', _, cov'⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c'.po
  obtain ⟨al, ar, x, ix⟩ := qrrFibreSeparation c
  obtain ⟨al', ar', y, iy⟩ := qrrFibreSeparation c'
  obtain ⟨cl, dl⟩ := qrrBranchPuncture P a l _ al
  obtain ⟨_, dr⟩ := qrrBranchPuncture Q b r _ ar
  obtain ⟨ca, da⟩ := qrrBranchPuncture P' a' l' _ al'
  obtain ⟨_, db⟩ := qrrBranchPuncture Q' b' r' _ ar'
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  have lab := fun u w => qrrFibreCutLabel c al ar u w o
  have lab' := fun u w => qrrFibreCutLabel c' al' ar' u w o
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
  have h := closed_cut_eq l.isClosedEmbedding.isClosed_range r.isClosedEmbedding.isClosed_range
    l'.isClosedEmbedding.isClosed_range r'.isClosedEmbedding.isClosed_range
    (Set.eq_univ_of_forall cov) (Set.eq_univ_of_forall cov') ix iy (lab t v).1
    (by rw [ht]; exact (lab' t' v').1) cl ca dl dr da db
  refine ⟨h.1, h.2, fun u w hu => ?_, fun u w hu => ?_⟩
  · have h₁ := (lab u v).1.1
    rw [hu, h.1] at h₁
    exact (lab' t' w).2.2 h₁
  · have h₁ := (lab t w).2.1
    rw [hu, h.2] at h₁
    exact (lab' u v').1.2 h₁

/-- An isomorphism of glued families that matches the two pieces as sets matches them as curves. -/
theorem OneNodeGlued.exists_iso_of_range {S X : Scheme.{0}} {sY : X ⟶ S} {n m k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {P P' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY n)}
    {Q Q' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY m)}
    {D D' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY k)}
    (g : OneNodeGlued a b e P Q D) (g' : OneNodeGlued a b e P' Q' D') (f : D ≅ D')
    (le : Set.range g.left = (markedMapCurveMap f.hom) ⁻¹' Set.range g'.left)
    (re : Set.range g.right = (markedMapCurveMap f.hom) ⁻¹' Set.range g'.right) :
    ∃ (l : P.fiber.of.obj.curve.total ≅ P'.fiber.of.obj.curve.total)
      (r : Q.fiber.of.obj.curve.total ≅ Q'.fiber.of.obj.curve.total),
      l.hom ≫ g'.left = g.left ≫ markedMapCurveMap f.hom ∧
      r.hom ≫ g'.right = g.right ≫ markedMapCurveMap f.hom := by
  let c : D.fiber.of.obj.curve.total ≅ D'.fiber.of.obj.curve.total :=
    ⟨markedMapCurveMap f.hom, markedMapCurveMap f.inv,
      by rw [← markedMapCurveMap_comp, f.hom_inv_id, markedMapCurveMap_id],
      by rw [← markedMapCurveMap_comp, f.inv_hom_id, markedMapCurveMap_id]⟩
  obtain ⟨⟨_, _⟩, _, _⟩ := g.closed
  obtain ⟨⟨_, _⟩, _, _⟩ := g'.closed
  obtain ⟨al, ar⟩ := qrrAvoidanceOfRange g
  obtain ⟨al', ar'⟩ := qrrAvoidanceOfRange g'
  obtain ⟨W₁, h₁, w₁⟩ := qrrMarkingDense P.fiber.of.obj.curve a
  obtain ⟨W₂, h₂, w₂⟩ := qrrMarkingDense Q.fiber.of.obj.curve b
  obtain ⟨W₃, h₃, w₃⟩ := qrrMarkingDense P'.fiber.of.obj.curve a
  obtain ⟨W₄, h₄, w₄⟩ := qrrMarkingDense Q'.fiber.of.obj.curve b
  have back : ∀ z, c.hom (c.inv z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, c.inv_hom_id]; rfl
  obtain ⟨l, hl⟩ := qrrBranchIso g.left g'.left c
    (qrrGluedFactor g'.isPushout (g.left ≫ c.hom) W₁ h₁ fun p hp hm =>
      al p (w₁ p hp) ((Set.ext_iff.mp re _).mpr hm))
    (qrrGluedFactor g.isPushout (g'.left ≫ c.inv) W₃ h₃ fun p hp hm =>
      al' p (w₃ p hp) (by
        have h := (Set.ext_iff.mp re _).mp hm
        exact (back (g'.left p)) ▸ h))
  obtain ⟨r, hr⟩ := qrrBranchIso g.right g'.right c
    (qrrGluedFactor g'.isPushout.flip (g.right ≫ c.hom) W₂ h₂ fun p hp hm =>
      ar p (w₂ p hp) ((Set.ext_iff.mp le _).mpr hm))
    (qrrGluedFactor g.isPushout.flip (g'.right ≫ c.inv) W₄ h₄ fun p hp hm =>
      ar' p (w₄ p hp) (by
        have h := (Set.ext_iff.mp le _).mp hm
        exact (back (g'.right p)) ▸ h))
  exact ⟨l, r, hl, hr⟩

/-- A map of families over a nonempty base preserves the class. -/
theorem degree_eq_of_family_hom {Y : SmoothProjectiveComplexVariety} {n : ℕ} {P P' : Fam(Y,n)} (u : P ⟶ P')
    [Nonempty P.base.left] {δ δ' : H₂(Y)} (hP : (degreeStableMapProperty Y n δ).prop ⟨op P.base⟩ P.fiber)
    (hP' : (degreeStableMapProperty Y n δ').prop ⟨op P'.base⟩ P'.fiber) : δ = δ' := by
  have := degreeStableMapProperty_isClosed Y n δ'
  have h₁ := (homdeg_base_loci.{0} Y n P.base P.fiber).2
  have h₂ := degreeStableMapProperty_degree (Y := Y) (n := n) (β := δ) (T := ⟨op P.base⟩) hP
  have h₃ := degreeStableMapProperty_degree (Y := Y) (n := n) (β := δ') (T := ⟨op P.base⟩)
    (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj (P := degreeStableMapProperty Y n δ')
      hP' u.base.op.toLoc)
  let φ : P.fiber ⟶ (markedMapPull Y.structureMap n u.base).obj P'.fiber := u.fiber
  have h₄ := h₁.2.2.1 _ ⟨Core.isoMk φ.iso⟩ δ'
  have h₅ := h₄.trans h₃
  by_contra hne
  have h₆ := h₁.1 hne
  obtain ⟨x⟩ := ‹Nonempty P.base.left›
  exact Set.disjoint_left.mp h₆ ((congrArg (fun U : P.base.left.Opens => x ∈ U) h₂).mpr trivial)
    ((congrArg (fun U : P.base.left.Opens => x ∈ U) h₅).mpr trivial)

/-- The nodes of the two fibre cuts of two gluings with the same node agree. -/
theorem OneNodeGlued.fibre_range_of_node {Y : SmoothProjectiveComplexVariety} {n m n' m' k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {P : Fam(Y,n)} {Q : Fam(Y,m)} {P' : Fam(Y,n')} {Q' : Fam(Y,m')} {D D' : Fam(Y,k)}
    (g : OneNodeGlued a b e P Q D) (g' : OneNodeGlued a' b' e' P' Q' D') (f : D ≅ D')
    (node : g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking a ≫ g.left ≫ markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ P'.fiber.of.obj.curve.marking a' ≫ g'.left)
    (t : {i // i ≠ a}) (t' : {i // i ≠ a'}) (ht : e (.inl t) = e' (.inl t')) (v : {i // i ≠ b}) (v' : {i // i ≠ b'})
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ D.base.left) :
    let π := pullback.fst D.fiber.of.obj.curve.toBase s
    (π ⁻¹' Set.range g.left = π ⁻¹' ((markedMapCurveMap f.hom) ⁻¹' Set.range g'.left)) ∧
    (π ⁻¹' Set.range g.right = π ⁻¹' ((markedMapCurveMap f.hom) ⁻¹' Set.range g'.right)) ∧
      (∀ u w, e (.inl u) ≠ e' (.inr w)) ∧ (∀ u w, e (.inr w) ≠ e' (.inl u)) := by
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
  obtain ⟨le, re, h₁, h₂⟩ := c.range_eq_of_node c' hn t t' ht v v'
  rw [markedMapCurveMap_id, Category.comp_id] at el er
  exact ⟨el.symm.trans (le.trans el'), er.symm.trans (re.trans er'), h₁, h₂⟩

/-- **The split at a node is determined by the node.** Over an algebraically closed field let a stable map with
`s + 3` marks be glued at one node in two ways, with the first mark and the marks of `I` (respectively `I'`) on the
first piece and all other marks on the second. If the two nodes are the same point of the curve, then `I = I'`, and
the first pieces have the same class. -/
theorem OneNodeGlued.split_eq {Y : SmoothProjectiveComplexVariety} {s : ℕ}
    {e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
          Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    {I I' : Finset (Fin s)} {P : Fam(Y,(I.card + 2))} {Q : Fam(Y,(Iᶜ.card + 3))} {P' : Fam(Y,(I'.card + 2))}
    {Q' : Fam(Y,(I'ᶜ.card + 3))} {D D' : Fam(Y,(s + 3))}
    (g : OneNodeGlued (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) P Q D)
    (g' : OneNodeGlued (Fin.last (I'.card + 1)) (0 : Fin (I'ᶜ.card + 3)) (e I') P' Q' D') (f : D ≅ D')
    (K : Type) [Field K] [IsAlgClosed K] (hK : D.base.left = Spec (.of K))
    (node : g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking (Fin.last (I.card + 1)) ≫ g.left ≫
        markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ P'.fiber.of.obj.curve.marking (Fin.last (I'.card + 1)) ≫ g'.left)
    {δ δ' : H₂(Y)} (hP : (degreeStableMapProperty Y (I.card + 2) δ).prop ⟨op P.base⟩ P.fiber)
    (hP' : (degreeStableMapProperty Y (I'.card + 2) δ').prop ⟨op P'.base⟩ P'.fiber) : I = I' ∧ δ = δ' := by
  have t₀ : ∀ I : Finset (Fin s), e I (.inl ⟨(0 : Fin (I.card + 1)).castSucc, (Fin.castSucc_lt_last 0).ne⟩) = 0 :=
    fun I => el I 0
  have h := fun (K : Type) [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ D.base.left) =>
    g.fibre_range_of_node g' f node _ _ ((t₀ I).trans (t₀ I').symm)
      ⟨(0 : Fin (Iᶜ.card + 2)).succ, Fin.succ_ne_zero _⟩ ⟨(0 : Fin (I'ᶜ.card + 2)).succ, Fin.succ_ne_zero _⟩ K p
  have hI : I = I' := by
    obtain ⟨-, -, h₁, h₂⟩ := h K (eqToHom hK.symm)
    have pos : ∀ (I : Finset (Fin s)) (t : Fin s), t ∈ I → ∃ u, e I (.inl u) = t.succ.succ.succ := by
      intro I t ht
      obtain ⟨j, hj⟩ : t ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ht
      exact ⟨_, (el I j.succ).trans (by rw [Fin.cons_succ, hj])⟩
    have neg : ∀ (I : Finset (Fin s)) (t : Fin s), t ∉ I → ∃ u, e I (.inr u) = t.succ.succ.succ := by
      intro I t ht
      obtain ⟨j, hj⟩ : t ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_compl.mpr ht)
      exact ⟨_, (er I j.succ.succ).trans (by rw [Fin.cons_succ, Fin.cons_succ, hj])⟩
    ext t
    constructor
    · intro ht
      by_contra hn
      obtain ⟨u, hu⟩ := pos I t ht
      obtain ⟨w, hw⟩ := neg I' t hn
      exact h₁ u w (hu.trans hw.symm)
    · intro ht
      by_contra hn
      obtain ⟨u, hu⟩ := pos I' t ht
      obtain ⟨w, hw⟩ := neg I t hn
      exact h₂ u w (hw.trans hu.symm)
  subst hI
  refine ⟨rfl, ?_⟩
  obtain ⟨l, r, hl, hr⟩ := g.exists_iso_of_range g' f
    (qrrGeometricCover D.fiber.of.obj.curve.toBase _ _ fun K _ _ p => (h K p).1)
    (qrrGeometricCover D.fiber.of.obj.curve.toBase _ _ fun K _ _ p => (h K p).2.1)
  obtain ⟨⟨u, -, -⟩, -⟩ := qrrGluedLeftArrow g g' f l r hl hr node
  have : Nonempty P.base.left :=
    ⟨g.baseLeft.inv.left ((eqToHom hK.symm : Spec (.of K) ⟶ D.base.left) (IsLocalRing.closedPoint K))⟩
  exact degree_eq_of_family_hom u hP hP'

end HodgeAtoms
