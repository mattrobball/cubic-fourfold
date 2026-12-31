module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_remark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Logic.Equiv.Fin.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Recover the retained marking equivalence from the two enumerations. -/
theorem bigJFixed_node_numbering {m : Fin 2 → ℕ} {n : ℕ} (u : ∀ i, Fin (m i) ↪ Fin n)
    (full : ∀ a, ∃ i b, u i b = a) (dis : ∀ a b, u 0 a ≠ u 1 b) :
    ∃ e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n,
      (∀ a, e (.inl (finSuccAboveEquiv (Fin.last _) a)) = u 0 a) ∧
      (∀ b, e (.inr (finSuccAboveEquiv (Fin.last _) b)) = u 1 b) := by
  let f := Sum.elim (u 0) (u 1)
  have bij : Function.Bijective f := by
    refine ⟨(u 0).injective.sumElim (u 1).injective dis, ?_⟩
    intro z
    obtain ⟨w,a,rfl⟩ := full z
    fin_cases w
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr a,rfl⟩
  let p := finSuccAboveEquiv (Fin.last (m 0))
  let q := finSuccAboveEquiv (Fin.last (m 1))
  refine ⟨(Equiv.sumCongr p.symm q.symm).trans (Equiv.ofBijective f bij),?_,?_⟩
  · intro a
    change u 0 (p.symm (p a)) = _
    rw [Equiv.symm_apply_apply]
  · intro b
    change u 1 (q.symm (q b)) = _
    rw [Equiv.symm_apply_apply]

/-- A cut in a marked family gives gluing data in the category of
families over the slice, with the same base and node on both sides. -/
theorem bigJFixed_remark_glued {S Y : Scheme.{0}} {q : Y ⟶ S} [LocallyOfFiniteType q]
    {T : Over S} [Nonempty T.left] {n : ℕ} (ξ : MarkedMapObject q T.hom n) :
    let fam := fun {k} (A : MarkedMapObject q T.hom k) =>
      (⟨T,A⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor q k))
    let G := ξ.of.obj
    ∀ (σ : T.left ⟶ G.curve.total) (_ : σ ≫ G.curve.toBase = 𝟙 _)
    (U : Fin 2 → G.curve.total.Opens)
    (_ : Pairwise fun i j => Disjoint (U i : Set G.curve.total) (U j))
    (_ : (U 0 : Set G.curve.total) ∪ U 1 = (Set.range σ)ᶜ)
    {X : Fin 2 → Scheme.{0}} (l : ∀ w, X w ⟶ G.curve.total) [∀ w, IsClosedImmersion (l w)]
    (s : ∀ w, T.left ⟶ X w) (_ : ∀ w, s w ≫ l w = σ)
    (_ : IsPullback (s 0) (s 1) (l 0) (l 1)) (_ : IsPushout (s 0) (s 1) (l 0) (l 1))
    (_ : ∀ w, ∃ _ : PrestableFamily (l w ≫ G.curve.toBase),
      Set.range (s w) ⊆ (l w ≫ G.curve.toBase).smoothLocus ∧
      ∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ l w = (U w).ι ∧
        Set.range e = (Set.range (s w))ᶜ)
    {m : Fin 2 → ℕ} (u : ∀ i, Fin (m i) ↪ Fin n)
    (_ : ∀ a, ∃ i b, u i b = a)
    (_ : ∀ i b, Set.range (G.curve.marking (u i b)) ⊆ U i),
    ∃ (A : ∀ i, MarkedMapObject q T.hom (m i + 1))
      (e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n)
      (g : OneNodeGlued (Fin.last (m 0)) (Fin.last (m 1)) e (fam (A 0)) (fam (A 1)) (fam ξ)),
      (G.IsStableMap ↔ ∀ i, (A i).of.obj.IsStableMap) ∧
      g.baseLeft = Iso.refl T ∧ g.baseRight = Iso.refl T ∧
      (∀ a, e (.inl (finSuccAboveEquiv (Fin.last _) a)) = u 0 a) ∧
      (∀ b, e (.inr (finSuccAboveEquiv (Fin.last _) b)) = u 1 b) ∧
      (A 0).of.obj.curve.marking (Fin.last _) ≫ g.left = σ ∧
      (A 1).of.obj.curve.marking (Fin.last _) ≫ g.right = σ ∧
      Set.range g.left = (U 0 : Set G.curve.total) ∪ Set.range σ ∧
      Set.range g.right = (U 1 : Set G.curve.total) ∪ Set.range σ := by
  intro fam G σ hs U hd hc X l _ s es pb po pieces m u full hu
  have dis (a b) (eq : u 0 a = u 1 b) : False := by
    obtain ⟨z⟩ := (inferInstance : Nonempty T.left)
    have h := hu 0 a (Set.mem_range_self z)
    rw [eq] at h
    exact Set.disjoint_left.mp (hd (by decide : (0 : Fin 2) ≠ 1)) h (hu 1 b (Set.mem_range_self z))
  obtain ⟨e,el,er⟩ := bigJFixed_node_numbering u full dis
  obtain ⟨P,j,gen,stable,_,maps,ran,last,old,_,_,_,push⟩ :=
    bigJFixed_remark_pushout G ξ.of.property σ hs U hd hc l s es pb po pieces u full hu
  let A : ∀ i, MarkedMapObject q T.hom (m i + 1) := fun i => ⟨⟨P i,gen i⟩⟩
  have base (w) : j w ≫ G.curve.toBase = (P w).curve.toBase := by
    rw [← G.w,← Category.assoc,maps,(P w).w]
  have mark (w) (a : Fin (m w)) :
      (P w).curve.marking (finSuccAboveEquiv (Fin.last _) a).val ≫ j w =
        G.curve.marking (u w a) := by
    change (P w).curve.marking ((Fin.last _).succAbove a) ≫ j w = _
    rw [Fin.succAbove_last]
    exact old w a
  refine ⟨A,e,⟨Iso.refl T,Iso.refl T,j 0,j 1,?_,?_,?_,?_,?_,?_,?_⟩,
    stable,rfl,rfl,el,er,last 0,last 1,ran 0,ran 1⟩
  · change IsPushout (𝟙 _ ≫ (P 0).curve.marking _) (𝟙 _ ≫ (P 1).curve.marking _) _ _
    rw [Category.id_comp,Category.id_comp]
    exact push
  · exact (base 0).trans (Category.comp_id _).symm
  · exact (base 1).trans (Category.comp_id _).symm
  · exact (Category.assoc ..).symm.trans (congrArg (· ≫ pullback.fst q T.hom) (maps 0))
  · exact (Category.assoc ..).symm.trans (congrArg (· ≫ pullback.fst q T.hom) (maps 1))
  · intro t
    obtain ⟨a,rfl⟩ := (finSuccAboveEquiv (Fin.last (m 0))).surjective t
    rw [el]
    exact (mark 0 a).trans (Category.id_comp _).symm
  · intro t
    obtain ⟨a,rfl⟩ := (finSuccAboveEquiv (Fin.last (m 1))).surjective t
    rw [er]
    exact (mark 1 a).trans (Category.id_comp _).symm
end HodgeAtoms
