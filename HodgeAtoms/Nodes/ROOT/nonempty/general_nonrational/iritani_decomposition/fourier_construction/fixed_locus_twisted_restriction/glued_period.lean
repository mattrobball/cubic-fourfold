module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_range_avoid
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1)))
set_option backward.isDefEq.respectTransparency false

/-- A symmetry preserving the closures of opens preserves both marked branches. -/
theorem bigJFixed_glued_restrict {Y : Scheme.{0}} {q : Y ⟶ S}
    {B : Over S} {n : ℕ} (ξ : MarkedMapObject q B.hom n)
    [IsNoetherian ξ.of.obj.curve.total] {m : Fin 2 → ℕ}
    (P : ∀ w, MarkedMapObject q B.hom (m w + 1)) :
    let fam := fun {k} (M : MarkedMapObject q B.hom k) =>
      (⟨B,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor q k))
    let G := ξ.of.obj
    let A := fun w => (P w).of.obj
    ∀ {e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n}
    (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ)),
    d.baseLeft = Iso.refl B → d.baseRight = Iso.refl B →
    ∀ (a : End (pullback q B.hom)) (φ : G.curve ≅ G.curve),
    φ.hom.hom ≫ G.map = G.map ≫ a.asHom →
    (∀ U : G.curve.total.Opens, φ.hom.hom ⁻¹' closure (U : Set _) = closure (U : Set _)) →
    ∀ w, ∃ z : (A w).curve ≅ (A w).curve,
      z.hom.hom ≫ (A w).map = (A w).map ≫ a.asHom ∧
      (IsOfFinOrder (End.of φ.hom.hom) → IsOfFinOrder (End.of z.hom.hom)) := by
  intro fam G A e d bl br a φ ha hcl w
  let i : ∀ w, (A w).curve.total ⟶ G.curve.total :=
    Fin.cons d.left (Fin.cons d.right (fun x => Fin.elim0 x))
  let s := fun w => (A w).curve.marking (Fin.last _)
  have cs (w) : IsClosedImmersion (s w) :=
    (s w).isClosedImmersion_of_comp_eq_id ((A w).curve.marking_comp_toBase _)
  have po : IsPushout (s 0) (s 1) (i 0) (i 1) := by
    have h := d.isPushout
    rw [bl,br] at h
    change IsPushout (𝟙 _ ≫ s 0) (𝟙 _ ≫ s 1) _ _ at h
    rwa [Category.id_comp,Category.id_comp] at h
  obtain ⟨cl,cr,pb,cov⟩ := pushoutBasic_A4 («S» := S) po
  have ci (w) : IsClosedImmersion (i w) := by fin_cases w; exact cl; exact cr
  let U : Fin 2 → G.curve.total.Opens := fun w =>
    ⟨(Set.range (i (1-w)))ᶜ,(i (1-w)).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨al,ar⟩ := qrrAvoidanceOfRange d
  have hi (w) : (i w).ker = (U w).ι.ker := by
    fin_cases w
    · exact bigJFixed_branch_ker (A 0).curve _ po al _ rfl
    · exact bigJFixed_branch_ker (A 1).curve _ po.flip ar _ rfl
  have ma (w) : i w ≫ G.map = (A w).map := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      fin_cases w
      · exact d.left_map
      · exact d.right_map
    · rw [Category.assoc,G.w,(A w).w]
      fin_cases w
      · have h := d.left_base
        rw [bl] at h
        exact h.trans (Category.comp_id _)
      · have h := d.right_base
        rw [br] at h
        exact h.trans (Category.comp_id _)
  let u : ∀ w, Fin (m w) → Fin n :=
    Fin.cons (fun j => e (.inl (finSuccAboveEquiv _ j)))
      (Fin.cons (fun j => e (.inr (finSuccAboveEquiv _ j))) (fun x => Fin.elim0 x))
  have old (w) (b : Fin (m w)) : (A w).curve.marking b.castSucc ≫ i w = G.curve.marking (u w b) := by
    fin_cases w
    · have h := d.left_mark (finSuccAboveEquiv _ b)
      rw [bl] at h
      have eq : (finSuccAboveEquiv (Fin.last (m 0)) b).val = b.castSucc := by
        change (Fin.last _).succAbove b = _
        rw [Fin.succAbove_last]
      rw [eq] at h
      exact h.trans (Category.id_comp _)
    · have h := d.right_mark (finSuccAboveEquiv _ b)
      rw [br] at h
      have eq : (finSuccAboveEquiv (Fin.last (m 1)) b).val = b.castSucc := by
        change (Fin.last _).succAbove b = _
        rw [Fin.succAbove_last]
      rw [eq] at h
      exact h.trans (Category.id_comp _)
  let σ := s 0 ≫ i 0
  have node (w) : s w ≫ i w = σ := by fin_cases w; rfl; exact po.w.symm
  have hd : Disjoint (U 0 : Set G.curve.total) (U 1) :=
    Set.disjoint_left.mpr fun x h k => (cov x).elim k h
  have hc : (U 0 : Set G.curve.total) ∪ U 1 = (Set.range σ)ᶜ := by
    change (Set.range (i 1))ᶜ ∪ (Set.range (i 0))ᶜ = _
    rw [Set.union_comm,← Set.compl_inter]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y,rfl⟩,hy⟩
      obtain ⟨z,rfl⟩ := of_not_not fun h => al y h hy
      exact ⟨z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨⟨s 0 z,rfl⟩,⟨s 1 z,congrArg (fun f : B.left ⟶ G.curve.total => f z) po.w.symm⟩⟩
  have side (j : Fin 2) : (U j : Set G.curve.total) = (closure (U (1-j) : Set G.curve.total))ᶜ := by
    have dis : Disjoint (U j : Set G.curve.total) (U (1-j)) := by fin_cases j; exact hd; exact hd.symm
    have cov : (U j : Set G.curve.total) ∪ U (1-j) = (Set.range σ)ᶜ := by
      fin_cases j; exact hc; exact (Set.union_comm _ _).trans hc
    have sub : Set.range σ ⊆ closure (U (1-j) : Set G.curve.total) := by
      have eq := congrArg (fun I => (I.support : Set G.curve.total)) (hi (1-j))
      rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker,(U (1-j)).range_ι] at eq
      rw [← eq,← node (1-j)]
      rintro _ ⟨y,rfl⟩
      exact subset_closure ⟨(A (1-j)).curve.marking (Fin.last _) y,rfl⟩
    refine Set.Subset.antisymm (fun _ h => Set.disjoint_left.mp (dis.closure_right (U j).isOpen) h) ?_
    intro x hx
    have mem : x ∈ (U j : Set G.curve.total) ∪ U (1-j) := cov.symm ▸ fun h => hx (sub h)
    exact mem.resolve_right fun h => hx (subset_closure h)
  have lab (j : Fin 2) : φ.hom.hom ⁻¹' (U j : Set G.curve.total) = (U j : Set G.curve.total) := by
    rw [side j,Set.preimage_compl,hcl]
  obtain ⟨d,hd'⟩ := (bigJFixed_cut_action G G A A i i U U hi hi ma ma u old old
    ((node 0).trans (node 1).symm) pb φ _ ha lab).exists
  refine ⟨d w,(hd' w).2,?_⟩
  intro ht
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have pow (r : ℕ) : (End.of (d w).hom.hom ^ r).asHom ≫ i w =
      i w ≫ (End.of φ.hom.hom ^ r).asHom := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,pow_succ,End.mul_asHom,End.mul_asHom,Category.assoc,ih,
        ← Category.assoc,(hd' w).1,Category.assoc]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,End.ext ((cancel_mono (i w)).mp ?_)⟩
  rw [pow,he,End.one_asHom,End.one_asHom,Category.comp_id,Category.id_comp]

/-- The torsion lift criterion passes to the marked pieces of any
one-node gluing over the same noetherian family. -/
theorem bigJFixed_glued_period {Y : Scheme.{0}} {q : Y ⟶ S}
    {B : Over S} {n : ℕ} (ξ : MarkedMapObject q B.hom n)
    [IsNoetherian ξ.of.obj.curve.total] {m : Fin 2 → ℕ}
    (P : ∀ w, MarkedMapObject q B.hom (m w + 1)) :
    let fam := fun {k} (M : MarkedMapObject q B.hom k) =>
      (⟨B,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor q k))
    let G := ξ.of.obj
    let A := fun w => (P w).of.obj
    ∀ {e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n}
    (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ)),
    d.baseLeft = Iso.refl B → d.baseRight = Iso.refl B →
    ∀ (a : (Over.mk (𝟙 S) ⟶ T) →* End (pullback q B.hom)),
    (∀ g, IsOfFinOrder g → ∃ z : G.curve ≅ G.curve,
      IsOfFinOrder (End.of z.hom.hom) ∧ z.hom.hom ≫ G.map = G.map ≫ (a g).asHom) →
    ∀ (w : Fin 2) (g : Over.mk (𝟙 S) ⟶ T), IsOfFinOrder g →
    ∃ z : (A w).curve ≅ (A w).curve, IsOfFinOrder (End.of z.hom.hom) ∧
      z.hom.hom ≫ (A w).map = (A w).map ≫ (a g).asHom := by
  intro fam G A e d bl br a lift w g hg
  obtain ⟨φ, ht, ha, hcl⟩ := bigJFixed_invariant_lift G a lift g hg
  obtain ⟨z, hz, hp⟩ := bigJFixed_glued_restrict ξ P d bl br (a g) φ ha hcl w
  exact ⟨z,hp ht,hz⟩
end HodgeAtoms
