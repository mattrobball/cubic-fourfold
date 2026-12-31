module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic

/-! # The two sides of a node of a glued curve are determined by the node -/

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
local notation "Fam(" Y "," m ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) m)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
/-- The marks on the first piece of a gluing. -/
local notation "first(" e ")" => Set.range fun u => e (Sum.inl u)
/-- The marks on the second piece of a gluing. -/
local notation "second(" e ")" => Set.range fun u => e (Sum.inr u)
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- Two ways of writing a space as the union of two sets that meet in the same point are the same up to the order of the two
sets, if the first two sets are connected away from the point, the other two are closed and not reduced to the
point. -/
theorem closed_cut_sides {X : Type*} [TopologicalSpace X] {L R A B : Set X} {x : X}
    (ac : IsClosed A) (bc : IsClosed B)
    (lr : L ∪ R = Set.univ) (ab : A ∪ B = Set.univ) (ix : L ∩ R = {x}) (iy : A ∩ B = {x})
    (cl : IsPreconnected (L \ R)) (cr : IsPreconnected (R \ L))
    (na : (A \ B).Nonempty) (nb : (B \ A).Nonempty) :
    (L \ R = A \ B ∧ R \ L = B \ A) ∨ (L \ R = B \ A ∧ R \ L = A \ B) := by
  have h₁ : ∀ z, z ∈ L ∨ z ∈ R := fun z => (lr.symm ▸ Set.mem_univ z : z ∈ L ∪ R)
  have h₂ : ∀ z, z ∈ A ∨ z ∈ B := fun z => (ab.symm ▸ Set.mem_univ z : z ∈ A ∪ B)
  have h₃ : ∀ z, (z ∈ L ∧ z ∈ R) ↔ z = x := fun z => Set.ext_iff.mp ix z
  have h₄ : ∀ z, (z ∈ A ∧ z ∈ B) ↔ z = x := fun z => Set.ext_iff.mp iy z
  have key : ∀ S : Set X, IsPreconnected S → (∀ z ∈ S, z ≠ x) → S ⊆ A ∨ S ⊆ B := fun S hS hx =>
    isPreconnected_iff_subset_of_disjoint_closed.mp hS A B ac bc (by rw [ab]; exact Set.subset_univ _)
      (Set.eq_empty_iff_forall_notMem.mpr fun z hz => hx z hz.1 ((h₄ z).mp hz.2))
  have kl := key _ cl fun z hz h => hz.2 ((h₃ z).mpr h).2
  have kr := key _ cr fun z hz h => hz.2 ((h₃ z).mpr h).1
  obtain ⟨p, hp⟩ := na
  obtain ⟨q, hq⟩ := nb
  -- a point outside `x` lies in exactly one side of each cut
  have sides : ∀ {U V : Set X}, L \ R ⊆ U → R \ L ⊆ V → (∀ z, z ∈ U ∧ z ∈ V ↔ z = x) →
      L \ R = U \ V ∧ R \ L = V \ U := by
    intro U V hU hV hx
    constructor <;> ext z <;> constructor
    · exact fun hz => ⟨hU hz, fun h => hz.2 ((h₃ z).mpr ((hx z).mp ⟨hU hz, h⟩)).2⟩
    · intro hz
      have hn : z ∉ R := fun h => hz.2 (by
        by_cases hl : z ∈ L
        · exact ((hx z).mpr ((h₃ z).mp ⟨hl, h⟩)).2
        · exact hV ⟨h, hl⟩)
      exact ⟨(h₁ z).resolve_right hn, hn⟩
    · exact fun hz => ⟨hV hz, fun h => hz.2 ((h₃ z).mpr ((hx z).mp ⟨h, hV hz⟩)).1⟩
    · intro hz
      have hn : z ∉ L := fun h => hz.2 (by
        by_cases hl : z ∈ R
        · exact ((hx z).mpr ((h₃ z).mp ⟨h, hl⟩)).1
        · exact hU ⟨h, hl⟩)
      exact ⟨(h₁ z).resolve_left hn, hn⟩
  have all : ∀ {U : Set X}, L \ R ⊆ U → R \ L ⊆ U → ∀ z, z ≠ x → z ∈ U := by
    intro U hU hV z hz
    by_cases hl : z ∈ L
    · exact hU ⟨hl, fun h => hz ((h₃ z).mp ⟨hl, h⟩)⟩
    · exact hV ⟨(h₁ z).resolve_left hl, hl⟩
  rcases kl with kl | kl <;> rcases kr with kr | kr
  · exact absurd (all kl kr q fun h => hq.2 ((h₄ q).mpr h).1) hq.2
  · exact .inl (sides kl kr h₄)
  · exact .inr (sides kl kr fun z => and_comm.trans (h₄ z))
  · exact absurd (all kl kr p fun h => hp.2 ((h₄ p).mpr h).2) hp.2

/-- Two decompositions of one curve over an algebraically closed field at the same node distribute the marks over the
two pieces in the same way, up to the order of the pieces. -/
theorem QrrFibreCut.cut_sides_eq {K : Type} [Field K] [IsAlgClosed K] {n m n' m' k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n} {Q : PointedPrestableFamily (Spec (.of K)) m}
    {P' : PointedPrestableFamily (Spec (.of K)) n'} {Q' : PointedPrestableFamily (Spec (.of K)) m'}
    {D : PointedPrestableFamily (Spec (.of K)) k} {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total} {l' : P'.total ⟶ D.total} {r' : Q'.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) (c' : QrrFibreCut P' Q' D a' b' e' l' r')
    (node : P.marking a ≫ l = P'.marking a' ≫ l') : first(e) = first(e') ∨ first(e) = second(e') := by
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  -- the sides of one decomposition
  have key : ∀ {n m : ℕ} {P : PointedPrestableFamily (Spec (.of K)) n} {Q : PointedPrestableFamily (Spec (.of K)) m}
      {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k} {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
      (_ : QrrFibreCut P Q D a b e l r), IsClosed (Set.range l) ∧ IsClosed (Set.range r) ∧
      Set.range l ∪ Set.range r = Set.univ ∧ Set.range l ∩ Set.range r = {(P.marking a ≫ l) o} ∧
      IsPreconnected (Set.range l \ Set.range r) ∧ IsPreconnected (Set.range r \ Set.range l) ∧
      (Set.range l \ Set.range r).Nonempty ∧ (Set.range r \ Set.range l).Nonempty ∧
      (∀ u, D.marking (e (.inl u)) o ∈ Set.range l \ Set.range r) ∧
      ∀ u, D.marking (e (.inr u)) o ∈ Set.range r \ Set.range l := by
    intro n m P Q a b e l r c
    obtain ⟨il, ir, _, cov⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po
    obtain ⟨al, ar, x, ix⟩ := qrrFibreSeparation c
    obtain ⟨cl, dl⟩ := qrrBranchPuncture P a l _ al
    obtain ⟨cr, dr⟩ := qrrBranchPuncture Q b r _ ar
    have hx : (P.marking a ≫ l) o ∈ Set.range l ∩ Set.range r :=
      ⟨⟨_, rfl⟩, ⟨Q.marking b o, by rw [c.po.w]; rfl⟩⟩
    have hx' : (P.marking a ≫ l) o = x := by simpa [ix] using hx
    refine ⟨l.isClosedEmbedding.isClosed_range, r.isClosedEmbedding.isClosed_range, Set.eq_univ_of_forall cov,
      by rw [ix, hx'], cl, cr, ?_, ?_, fun u => ?_, fun u => ?_⟩
    · exact closure_nonempty_iff.mp (by rw [dl]; exact ⟨_, hx.1⟩)
    · exact closure_nonempty_iff.mp (by rw [dr]; exact ⟨_, hx.2⟩)
    · rw [← c.lm u, Scheme.Hom.comp_apply]
      refine ⟨⟨_, rfl⟩, fun h => ?_⟩
      have h : P.marking u.val o ∈ l ⁻¹' Set.range r := h
      rw [al] at h
      exact Set.disjoint_left.mp (P.pairwise_disjoint_range u.property) ⟨o, rfl⟩ h
    · rw [← c.rm u, Scheme.Hom.comp_apply]
      refine ⟨⟨_, rfl⟩, fun h => ?_⟩
      have h : Q.marking u.val o ∈ r ⁻¹' Set.range l := h
      rw [ar] at h
      exact Set.disjoint_left.mp (Q.pairwise_disjoint_range u.property) ⟨o, rfl⟩ h
  obtain ⟨-, -, lr, ix, cl, cr, -, -, ml, mr⟩ := key c
  obtain ⟨ac, bc, ab, iy, -, -, na, nb, ma, mb⟩ := key c'
  rw [← node] at iy
  -- the marks of a piece are those that lie on it
  have marks : ∀ {α β : Type} {e : α ⊕ β ≃ Fin k} {α' β' : Type} {e' : α' ⊕ β' ≃ Fin k} {U V : Set D.total},
      (∀ u, D.marking (e (.inl u)) o ∈ U \ V) → (∀ u, D.marking (e (.inr u)) o ∈ V \ U) →
      (∀ u, D.marking (e' (.inl u)) o ∈ U \ V) → (∀ u, D.marking (e' (.inr u)) o ∈ V \ U) →
      first(e) = first(e') := by
    intro α β e α' β' e' U V h₁ h₂ h₃ h₄
    apply Set.Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v | v, hv⟩ := e'.surjective (e (.inl u))
      · exact ⟨v, hv⟩
      · exact absurd (h₁ u).1 (hv ▸ (h₄ v).2)
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v | v, hv⟩ := e.surjective (e' (.inl u))
      · exact ⟨v, hv⟩
      · exact absurd (h₃ u).1 (hv ▸ (h₂ v).2)
  rcases closed_cut_sides ac bc lr ab ix iy cl cr na nb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁] at ma
    rw [← h₂] at mb
    exact .inl (marks ml mr ma mb)
  · rw [← h₂] at ma
    rw [← h₁] at mb
    exact .inr (marks (e' := (Equiv.sumComm _ _).trans e') ml mr mb ma)

/-- Two gluings of isomorphic families of stable maps at the same node distribute the marks over the two pieces in the
same way, up to the order of the pieces. -/
theorem OneNodeGlued.glued_sides_eq {Y : SmoothProjectiveComplexVariety} {n m n' m' k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {a' : Fin n'} {b' : Fin m'} {e' : OneNodeMarks a' b' ≃ Fin k}
    {P : Fam(Y,n)} {Q : Fam(Y,m)} {P' : Fam(Y,n')} {Q' : Fam(Y,m')} {D D' : Fam(Y,k)}
    (g : OneNodeGlued a b e P Q D) (g' : OneNodeGlued a' b' e' P' Q' D') (f : D ≅ D')
    (node : g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking a ≫ g.left ≫ markedMapCurveMap f.hom =
      f.hom.base.left ≫ g'.baseLeft.inv.left ≫ P'.fiber.of.obj.curve.marking a' ≫ g'.left)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ D.base.left) :
    first(e) = first(e') ∨ first(e) = second(e') := by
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
  exact c.cut_sides_eq c' hn

/-- **The sides of a node.** Let two families of stable maps be glued from two pieces. If a geometric point of one and a
geometric point of the other have the same node in the universal curve, then the marks are distributed over the two
pieces in the same way, up to the order of the pieces. -/
theorem OneNodeCutGluing.IsNode.sides_eq {Y : SmoothProjectiveComplexVariety} {β δ₁ δ₂ δ₁' δ₂' : H₂(Y)}
    {n₁ n₂ n₁' n₂' k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {i₁' : Fin n₁'} {i₂' : Fin n₂'}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {e' : OneNodeMarks i₁' i₂' ≃ Fin k} {Q Q' : StackOver S₀}
    {x : StackOver.Hom Q M(Y,n₁,δ₁)} {y : StackOver.Hom Q M(Y,n₂,δ₂)}
    {g : StackOver.Hom Q M(Y,k,β)} {x' : StackOver.Hom Q' M(Y,n₁',δ₁')}
    {y' : StackOver.Hom Q' M(Y,n₂',δ₂')} {g' : StackOver.Hom Q' M(Y,k,β)}
    {G : OneNodeCutGluing Y i₁ i₂ e x y g} {G' : OneNodeCutGluing Y i₁' i₂' e' x' y' g'}
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} {ν' : StackInGroupoids.Hom Q'.X U.U} (h : G.IsNode U ν)
    (h' : G'.IsNode U ν') (K : Type) [Field K] [IsAlgClosed K]
    (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) (z' : Q'.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (i : Nonempty (at(ν,(Spec (.of K))).obj z ≅ at(ν',(Spec (.of K))).obj z')) :
    first(e) = first(e') ∨ first(e) = second(e') := by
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
  refine OneNodeGlued.glued_sides_eq (G.glue ⟨Spec (.of K), z⟩) (G'.glue ⟨Spec (.of K), z'⟩) f ?_
    (eqToHom (show Spec (.of K) = (fam(g,Y,k,β).obj ⟨Spec (.of K), z⟩).base.left from
      (stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g.left).obj ⟨Spec (.of K), z⟩)).symm))
  have h₅ := congrArg (eqToHom a.symm ≫ ·) hθ
  rw [over_inv_left_eq_eqToHom _ hb, over_inv_left_eq_eqToHom _ hb', hf]
  simp only [Category.assoc, eqToHom_trans_assoc] at h₅ ⊢
  exact h₅

end HodgeAtoms
