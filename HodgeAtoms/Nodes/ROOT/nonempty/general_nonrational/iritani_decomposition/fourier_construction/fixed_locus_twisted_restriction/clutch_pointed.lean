module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Equip any universal ordered star quotient with the map and its retained markings. -/
theorem bigJFixed_clutch_pointed {S V : Scheme.{0}} {q : V ⟶ S} {n k : ℕ}
    {m : Fin (n+1) → ℕ} (A : ∀ i, PrestableMap q (m i))
    (hg : ∀ i, Stack.GenusZero (A i).curve.toBase)
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (he : ∀ w, (A 0).ev (u w) = (A w.succ).ev (v w))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    {Q : Scheme.{0}} (p : Q ⟶ S) (ι : ∀ i, (A i).curve.total ⟶ Q)
    (hp : ∀ i, ι i ≫ p = (A i).curve.toBase)
    (hi : ∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ)
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
      (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : Q ⟶ Z, ∀ i, ι i ≫ b = f i) :
    ∃ G : PrestableMap q k, Stack.GenusZero G.curve.toBase ∧
      ∃ e : Q ≅ G.curve.total, e.hom ≫ G.curve.toBase = p ∧
        (∀ i, ι i ≫ e.hom ≫ G.map = (A i).map) ∧
        (∀ j, (A (c j)).curve.marking (a j) ≫ ι (c j) ≫ e.hom = G.curve.marking j) ∧
        (∀ j, G.ev j = (A (c j)).ev (a j)) := by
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
  have extQ (Z : Scheme.{0}) (f g : Q ⟶ Z) (h : ∀ i, ι i ≫ f = ι i ≫ g) : f = g := by
    apply (univ Z (fun i => ι i ≫ g) (fun w => by rw [← Category.assoc, hi, Category.assoc])).unique h
    exact fun _ => rfl
  obtain ⟨hpre, hgen, sm, sep⟩ := Stack.gluePrestableGenusZero X π hg ⟨0⟩
    (fun _ : Fin n => 0) Fin.succ s t (fun w => (A 0).curve.marking_comp_toBase _)
    (fun w => (A w.succ).curve.marking_comp_toBase _)
    (fun w => ⟨(A 0).curve.range_marking_subset_smoothLocus _,
      (A w.succ).curve.range_marking_subset_smoothLocus _⟩)
    disj conn tree Q p ι hp hi (fun Z f h => (univ Z f h).exists) extQ
  have diff (i l : Fin (n+1)) (x : Fin (m i)) (y : Fin (m l))
      (hne : (⟨i,x⟩ : Σ i, Fin (m i)) ≠ ⟨l,y⟩) (h : l = i) (r z : S) :
      (A i).curve.marking x r ≠ ((A l).curve.marking y ≫ eqToHom (congrArg X h)) z := by
    subst l
    simp only [eqToHom_refl, Category.comp_id]
    exact fun e => Set.disjoint_left.mp ((A i).curve.pairwise_disjoint_range
      (show x ≠ y from fun e => hne (by rw [e]))) ⟨r, rfl⟩ ⟨z, e.symm⟩
  let b := fun j => (A (c j)).curve.marking (a j) ≫ ι (c j)
  let P : PointedPrestableFamily S k := {
    total := Q
    toBase := p
    prestableFamily := hpre
    marking := b
    marking_comp_toBase := fun j => by simp [b, hp]
    pairwise_disjoint_range := by
      intro j l hj
      rw [Set.disjoint_left]
      rintro _ ⟨r, rfl⟩ ⟨z, hz⟩
      rcases sep (c l) (c j) _ _ (show ι (c l) ((A (c l)).curve.marking (a l) z) =
        ι (c j) ((A (c j)).curve.marking (a j) r) from hz) with
        ⟨h, e⟩ | ⟨w, h, _, y, e, _⟩ | ⟨w, h, _, y, e, _⟩
      · exact diff _ _ _ _ (ha.ne hj) h r z (by simpa using e)
      · exact diff _ _ _ _ (hu l w) h z y e
      · exact diff _ _ _ _ (hv l w) h z y e
    range_marking_subset_smoothLocus := by
      intro j x hx
      obtain ⟨r, rfl⟩ := hx
      exact sm (c j) _ ((A (c j)).curve.range_marking_subset_smoothLocus (a j) ⟨r, rfl⟩)
        (fun w h z => diff _ _ _ _ (hu j w) h r z)
        (fun w h z => diff _ _ _ _ (hv j w) h r z) }
  obtain ⟨F, hF, _⟩ := univ V (fun i => (A i).map) (by simpa only [PrestableMap.marking_comp_map] using he)
  have hw : F ≫ q = p := extQ S _ _ fun i => by rw [← Category.assoc, hF, PrestableMap.w, hp]
  refine ⟨⟨P, F, hw⟩, hgen, Iso.refl _, Category.id_comp _, ?_, ?_, ?_⟩
  · intro i
    exact (congrArg (ι i ≫ ·) (Category.id_comp F)).trans (hF i)
  · intro j
    exact congrArg ((A (c j)).curve.marking (a j) ≫ ·) (Category.comp_id _)
  · intro j
    rw [← PrestableMap.marking_comp_map]
    change ((A (c j)).curve.marking (a j) ≫ ι (c j)) ≫ F = _
    rw [Category.assoc, hF, PrestableMap.marking_comp_map]

end HodgeAtoms
