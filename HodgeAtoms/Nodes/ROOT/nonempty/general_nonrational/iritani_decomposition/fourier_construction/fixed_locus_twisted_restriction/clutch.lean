module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Glue an ordered star of genus-zero maps. The universal property survives
arbitrary base change, so it can also be used on the torus times the base. -/
theorem bigJFixed_clutch {S V : Scheme.{0}} (q : V ⟶ S) {n : ℕ}
    (X : Fin (n+1) → Scheme.{0}) (π : ∀ i, X i ⟶ S)
    [∀ i, PrestableFamily (π i)] (hg : ∀ i, Stack.GenusZero (π i))
    (s : Fin n → (S ⟶ X 0)) (t : ∀ w : Fin n, S ⟶ X w.succ)
    (hs : ∀ w, s w ≫ π 0 = 𝟙 S) (ht : ∀ w, t w ≫ π w.succ = 𝟙 S)
    [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
    (hd : Pairwise fun a b => Disjoint (Set.range (s a)) (Set.range (s b)))
    (hm : ∀ w, Set.range (s w) ⊆ (π 0).smoothLocus ∧
      Set.range (t w) ⊆ (π w.succ).smoothLocus)
    (f : ∀ i, X i ⟶ V) (hf : ∀ i, f i ≫ q = π i)
    (he : ∀ w, s w ≫ f 0 = t w ≫ f w.succ) :
    ∃ (Q : Scheme.{0}) (p : Q ⟶ S) (ι : ∀ i, X i ⟶ Q),
      PrestableFamily p ∧ Stack.GenusZero p ∧
      (∀ i, IsClosedImmersion (ι i)) ∧ (∀ i, ι i ≫ p = π i) ∧
      (∀ w, s w ≫ ι 0 = t w ≫ ι w.succ) ∧
      (∃! F : Q ⟶ V, F ≫ q = p ∧ ∀ i, ι i ≫ F = f i) ∧
      (∀ (Z : Scheme.{0}) (a : ∀ i, X i ⟶ Z), (∀ w, s w ≫ a 0 = t w ≫ a w.succ) →
        ∃! b : Q ⟶ Z, ∀ i, ι i ≫ b = a i) ∧
      (∀ (T : Scheme.{0}) (g : T ⟶ S)
        (sg : Fin n → (T ⟶ pullback (π 0) g)) (tg : ∀ w : Fin n, T ⟶ pullback (π w.succ) g),
        (∀ w, sg w ≫ pullback.fst _ _ = g ≫ s w) →
        (∀ w, tg w ≫ pullback.fst _ _ = g ≫ t w) →
        (∀ w, sg w ≫ pullback.snd _ _ = 𝟙 T) →
        (∀ w, tg w ≫ pullback.snd _ _ = 𝟙 T) →
        ∀ (j : ∀ i, pullback (π i) g ⟶ pullback p g),
        (∀ i, j i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι i) →
        (∀ i, j i ≫ pullback.snd _ _ = pullback.snd _ _) →
        ∀ (Z : Scheme.{0}) (a : ∀ i, pullback (π i) g ⟶ Z),
        (∀ w, sg w ≫ a 0 = tg w ≫ a w.succ) →
        ∃! b : pullback p g ⟶ Z, ∀ i, j i ≫ b = a i) := by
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
  obtain ⟨Q, p, ι, hc, hp, hi, extQ, desc, bc⟩ := Stack.finiteGlueQuotient X π
    (fun _ : Fin n => 0) Fin.succ s t hs ht (fun w => Ne.symm w.succ_ne_zero) disj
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
  obtain ⟨hpre, hgen, _, _⟩ := Stack.gluePrestableGenusZero X π hg ⟨0⟩
    (fun _ : Fin n => 0) Fin.succ s t hs ht hm disj conn tree Q p ι hp hi desc extQ
  refine ⟨Q, p, ι, hpre, hgen, hc, hp, hi, ?_, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := desc V f he
    refine ⟨F, ⟨extQ S _ _ ?_, hF⟩, fun G hG =>
      extQ V _ _ (fun i => (hG.2 i).trans (hF i).symm)⟩
    intro i
    rw [← Category.assoc, hF, hf, hp]
  · intro Z a ha
    obtain ⟨b, hb⟩ := desc Z a ha
    exact ⟨b, hb, fun c h => extQ Z _ _ (fun i => (h i).trans (hb i).symm)⟩
  · intro T g sg tg h₁ h₂ h₃ h₄ j hj hj' Z a ha
    obtain ⟨extT, descT⟩ := bc T g sg tg h₁ h₂ h₃ h₄ j hj hj'
    obtain ⟨b, hb⟩ := descT Z a ha
    exact ⟨b, hb, fun c h => extT Z _ _ (fun i => (h i).trans (hb i).symm)⟩

end HodgeAtoms
