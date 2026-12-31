module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_pointed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_cover

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- On an ordered quotient the piecewise markings are exactly the retained
markings and the interfaces with other pieces. -/
theorem bigJFixed_star_marks {S V : Scheme.{0}} {q : V ⟶ S} {n k : ℕ}
    {m : Fin (n+1) → ℕ} (A : ∀ i, PrestableMap q (m i))
    (hg : ∀ i, Stack.GenusZero (A i).curve.toBase)
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩)
    (G : PrestableMap q k) (j : ∀ i, (A i).curve.total ⟶ G.curve.total)
    [∀ i, IsClosedImmersion (j i)]
    (hp : ∀ i, j i ≫ G.curve.toBase = (A i).curve.toBase)
    (ji : ∀ w, (A 0).curve.marking (u w) ≫ j 0 = (A w.succ).curve.marking (v w) ≫ j w.succ)
    (eb : ∀ l, (A (c l)).curve.marking (a l) ≫ j (c l) = G.curve.marking l)
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
        (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
          ∃! b : G.curve.total ⟶ Z, ∀ i, j i ≫ b = f i) :
    ∀ i (x : (A i).curve.total), (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l) := by
  let X := fun i => (A i).curve.total
  let π := fun i => (A i).curve.toBase
  let s := fun w => (A 0).curve.marking (u w)
  let t := fun w => (A (Fin.succ w)).curve.marking (v w)
  have hd : Pairwise fun w z => Disjoint (Set.range (s w)) (Set.range (s z)) :=
    fun _ _ h => (A 0).curve.pairwise_disjoint_range (u.injective.ne h)
  have disj :
      (∀ (i : Fin (n+1)) (w w' : Fin n) (hw : 0 = i) (hw' : 0 = i), w ≠ w' →
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin (n+1)) (w w' : Fin n) (hw : 0 = i) (hw' : w'.succ = i),
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin (n+1)) (w w' : Fin n) (hw : w.succ = i) (hw' : 0 = i),
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin (n+1)) (w w' : Fin n) (hw : w.succ = i) (hw' : w'.succ = i), w ≠ w' →
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw')))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i w v h k ne
      subst i
      simpa using hd ne
    · intro i w v h k
      exact (v.succ_ne_zero (k.trans h.symm)).elim
    · intro i w v h k
      exact (w.succ_ne_zero (h.trans k.symm)).elim
    · intro i w v h k ne
      exact (ne (Fin.succ_inj.mp (h.trans k.symm))).elim
  let R := fun a b : Fin (n+1) => ∃ w : Fin n,
    (0 = a ∧ w.succ = b) ∨ (0 = b ∧ w.succ = a)
  have conn (i j : Fin (n+1)) : Relation.ReflTransGen R i j := by
    apply Relation.ReflTransGen.trans (b := 0)
    · cases i using Fin.cases with
      | zero => exact .refl
      | succ w => exact .single ⟨w, .inr ⟨rfl, rfl⟩⟩
    · cases j using Fin.cases with
      | zero => exact .refl
      | succ w => exact .single ⟨w, .inl ⟨rfl, rfl⟩⟩
  have tree (K : Type) [Field K] (b : Fin n → K) :
      ∃ a : Fin (n+1) → K, ∀ w, a 0 - a w.succ = b w := by
    refine ⟨Fin.cases 0 (fun w => -b w), fun w => ?_⟩
    simp
  have extQ (Z : Scheme.{0}) (f g : G.curve.total ⟶ Z) (h : ∀ i, j i ≫ f = j i ≫ g) : f = g := by
    apply (univ Z (fun i => j i ≫ g) (fun w => by rw [← Category.assoc, ji, Category.assoc])).unique h
    exact fun _ => rfl
  obtain ⟨_, _, _, sep⟩ := Stack.gluePrestableGenusZero X π hg ⟨0⟩
    (fun _ : Fin n => 0) Fin.succ s t (fun w => (A 0).curve.marking_comp_toBase _)
    (fun w => (A w.succ).curve.marking_comp_toBase _)
    (fun w => ⟨(A 0).curve.range_marking_subset_smoothLocus _,
      (A w.succ).curve.range_marking_subset_smoothLocus _⟩)
    disj conn tree G.curve.total G.curve.toBase j hp ji (fun Z f h => (univ Z f h).exists) extQ
  have meet (i l) (x : X i) (y : X l) (h : j i x = j l y) (ne : i ≠ l) :
      ∃ a, x ∈ Set.range ((A i).curve.marking a) := by
    rcases sep i l x y h with ⟨e, _⟩ | ⟨w, e, _, z, hx, _⟩ | ⟨w, e, _, z, hx, _⟩
    · exact (ne e).elim
    · subst i
      exact ⟨u w, z, by simpa [s] using hx.symm⟩
    · subst i
      exact ⟨v w, z, by simpa [t] using hx.symm⟩
  intro i x
  constructor
  · rintro ⟨y, z, rfl⟩
    let evAt (b : Σ i, Fin (m i)) := ((A b.1).curve.marking b.2 ≫ j b.1) z
    rcases full i y with ⟨l, eq⟩ | ⟨w, eq⟩ | ⟨w, eq⟩
    · exact .inl ⟨l, z, (congrArg (fun f : S ⟶ G.curve.total => f z) (eb l).symm).trans
        (congrArg evAt eq.symm)⟩
    · have h : i = 0 := congrArg Sigma.fst eq
      refine .inr ⟨w.succ, by rw [h]; exact Ne.symm w.succ_ne_zero, t w z, ?_⟩
      exact (congrArg (fun f : S ⟶ G.curve.total => f z) (ji w).symm).trans (congrArg evAt eq.symm)
    · have h : i = w.succ := congrArg Sigma.fst eq
      exact .inr ⟨0, by rw [h]; exact w.succ_ne_zero, s w z,
        (congrArg (fun f : S ⟶ G.curve.total => f z) (ji w)).trans (congrArg evAt eq.symm)⟩
  · rintro (⟨l, z, hz⟩ | ⟨l, ne, y, hy⟩)
    · rw [← eb l] at hz
      have eq : j (c l) ((A (c l)).curve.marking (a l) z) = j i x := hz
      by_cases h : i = c l
      · subst i
        exact ⟨a l, z, (j _).isClosedEmbedding.injective eq⟩
      exact meet _ _ _ _ eq.symm h
    · exact meet _ _ _ _ hy.symm ne

/-- Ordered star of matching genus-zero maps. All unpaired markings are retained.
Stability holds exactly when it holds on every piece. The same quotient works
after arbitrary base change. -/
theorem bigJFixed_star {S V : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q] {n k : ℕ}
    {m : Fin (n+1) → ℕ} (A : ∀ i, PrestableMap q (m i))
    (hg : ∀ i, Stack.GenusZero (A i).curve.toBase)
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (he : ∀ w, (A 0).ev (u w) = (A w.succ).ev (v w))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) :
    ∃ (G : PrestableMap q k) (ι : ∀ i, (A i).curve.total ⟶ G.curve.total),
      Stack.GenusZero G.curve.toBase ∧ (G.IsStableMap ↔ ∀ i, (A i).IsStableMap) ∧
      (∀ i, IsClosedImmersion (ι i)) ∧ (∀ i, ι i ≫ G.map = (A i).map) ∧
      (∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ) ∧
      (∀ j, (A (c j)).curve.marking (a j) ≫ ι (c j) = G.curve.marking j) ∧
      (∀ j, G.ev j = (A (c j)).ev (a j)) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
        (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
          ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i) ∧
      (∀ (T : Scheme.{0}) (g : T ⟶ S)
        (j : ∀ i, pullback (A i).curve.toBase g ⟶ pullback G.curve.toBase g),
        (∀ i, j i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι i) →
        (∀ i, j i ≫ pullback.snd _ _ = pullback.snd _ _) →
        ∀ (Z : Scheme.{0}) (f : ∀ i, pullback (A i).curve.toBase g ⟶ Z),
        (∀ w, ((A 0).curve.pullback g).marking (u w) ≫ f 0 =
          ((A w.succ).curve.pullback g).marking (v w) ≫ f w.succ) →
        ∃! b : pullback G.curve.toBase g ⟶ Z, ∀ i, j i ≫ b = f i) := by
  let X := fun i => (A i).curve.total
  let π := fun i => (A i).curve.toBase
  let s := fun w => (A 0).curve.marking (u w)
  let t := fun w => (A (Fin.succ w)).curve.marking (v w)
  have hd : Pairwise fun w z => Disjoint (Set.range (s w)) (Set.range (s z)) :=
    fun _ _ h => (A 0).curve.pairwise_disjoint_range (u.injective.ne h)
  obtain ⟨Q, p, ι, _, _, closed, hp, hi, _, univ, bc⟩ :=
    bigJFixed_clutch q X π hg s t (fun w => (A 0).curve.marking_comp_toBase _)
      (fun w => (A w.succ).curve.marking_comp_toBase _) hd
      (fun w => ⟨(A 0).curve.range_marking_subset_smoothLocus _,
        (A w.succ).curve.range_marking_subset_smoothLocus _⟩)
      (fun i => (A i).map) (fun i => (A i).w)
      (by simpa only [s, t, PrestableMap.marking_comp_map] using he)
  obtain ⟨G, hG, e, ep, em, eb, ev⟩ := bigJFixed_clutch_pointed A hg u v he c a ha hu hv
    p ι hp hi univ
  let j := fun i => ι i ≫ e.hom
  have hj (i) : IsClosedImmersion (j i) := by unfold j; infer_instance
  have jm (i) : j i ≫ G.map = (A i).map := by unfold j; rw [Category.assoc, em]
  have ji (w) : s w ≫ j 0 = t w ≫ j w.succ := by
    unfold j
    rw [← Category.assoc, hi, Category.assoc]
  have ju (Z : Scheme.{0}) (f : ∀ i, X i ⟶ Z) (hf : ∀ w, s w ≫ f 0 = t w ≫ f w.succ) :
      ∃! b : G.curve.total ⟶ Z, ∀ i, j i ≫ b = f i := by
    obtain ⟨b, hb, ub⟩ := univ Z f hf
    refine ⟨e.inv ≫ b, fun i => by simp [j, hb], fun b' hb' => ?_⟩
    rw [Iso.eq_inv_comp]
    exact ub _ fun i => by rw [← Category.assoc]; exact hb' i
  refine ⟨G, j, hG, ?_, hj, jm, ji, eb, ev, ju, ?_⟩
  · refine bigJFixed_clutch_stability A G hg hG j jm
      (bigJFixed_clutch_cover X j (fun _ => 0) Fin.succ s t ji ju) ?_
    exact bigJFixed_star_marks A hg u v c a full G j
      (fun i => by rw [← G.w, ← Category.assoc, jm, PrestableMap.w]) ji eb ju
  · intro T g r hr hr' Z f hf
    let d := pullback.lift (pullback.fst p g ≫ e.hom) (pullback.snd p g)
      (show _ ≫ G.curve.toBase = _ ≫ g by rw [Category.assoc, ep, pullback.condition])
    let d' := pullback.lift (pullback.fst G.curve.toBase g ≫ e.inv) (pullback.snd G.curve.toBase g)
      (show _ ≫ p = _ ≫ g by rw [Category.assoc, ← ep, e.inv_hom_id_assoc, pullback.condition])
    have dd : d' ≫ d = 𝟙 _ := by apply pullback.hom_ext <;> simp [d, d']
    let r' := fun i => r i ≫ d'
    have hr₁ (i) : r' i ≫ pullback.fst p g = pullback.fst (π i) g ≫ ι i := by
      unfold r' d'; erw [Category.assoc, pullback.lift_fst, ← Category.assoc, hr, Category.assoc]; simp [j, π]
    have hr₂ (i) : r' i ≫ pullback.snd p g = pullback.snd (π i) g := by
      unfold r' d'; erw [Category.assoc, pullback.lift_snd]; exact hr' i
    obtain ⟨b, hb, ub⟩ := bc T g
      (fun w => ((A 0).curve.pullback g).marking (u w))
      (fun w => ((A w.succ).curve.pullback g).marking (v w))
      (fun _ => PointedPrestableFamily.pullback_marking_fst ..)
      (fun _ => PointedPrestableFamily.pullback_marking_fst ..)
      (fun _ => PointedPrestableFamily.pullback_marking_snd ..)
      (fun _ => PointedPrestableFamily.pullback_marking_snd ..) r' hr₁ hr₂ Z f hf
    refine ⟨d' ≫ b, fun i => by erw [← Category.assoc]; exact hb i, fun b' hb' => ?_⟩
    have h : d ≫ b' = b := ub _ fun i => by unfold r'; erw [Category.assoc, ← Category.assoc d', dd, Category.id_comp, hb']
    erw [← h, ← Category.assoc, dd, Category.id_comp]

end HodgeAtoms
