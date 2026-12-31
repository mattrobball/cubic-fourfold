module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_stable

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Stability of a family before and after cutting at marked interfaces.
The covering and marking conditions are tested on the original total spaces. -/
theorem bigJFixed_clutch_stability {I : Type} {V S : Scheme.{0}} {q : V ⟶ S}
    [LocallyOfFiniteType q] {m : I → ℕ} {k : ℕ}
    (A : ∀ i, PrestableMap q (m i)) (G : PrestableMap q k)
    (ha : ∀ i, GenusZero (A i).curve.toBase) (hg : GenusZero G.curve.toBase)
    (j : ∀ i, (A i).curve.total ⟶ G.curve.total) [∀ i, IsClosedImmersion (j i)]
    (map : ∀ i, j i ≫ G.map = (A i).map)
    (cover : ∀ z : G.curve.total, ∃ i, z ∈ Set.range (j i))
    (marks : ∀ i (x : (A i).curve.total), (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l)) :
    G.IsStableMap ↔ ∀ i, (A i).IsStableMap := by
  let B (i : I) : PrestableMap G.curve.toBase (m i) :=
    ⟨(A i).curve, j i, by rw [← G.w, ← Category.assoc, map, PrestableMap.w]⟩
  have fibre (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
      (G.pullback s).IsStableFiber ↔ ∀ i, ((A i).pullback s).IsStableFiber := by
    let r (i : I) : ((A i).pullback s).curve.total ⟶ (G.pullback s).curve.total :=
      ((B i).pullback s).map
    let t := pullback.fst G.curve.toBase s
    have hr (i : I) : IsPullback (r i) (pullback.fst (A i).curve.toBase s) t (j i) :=
      (B i).isPullback_pullback_map s
    have hc (i : I) : IsClosedImmersion (r i) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hr i).flip (inferInstanceAs (IsClosedImmersion (j i)))
    have ran (i : I) : Set.range (r i) = t ⁻¹' Set.range (j i) :=
      Scheme.Pullback.range_fst_of_isPullback (hr i)
    have mark {n : ℕ} (P : PointedPrestableFamily S n) (x : (P.pullback s).total) :
        (∃ a, x ∈ Set.range ((P.pullback s).marking a)) ↔
          ∃ a, pullback.fst P.toBase s x ∈ Set.range (P.marking a) := by
      apply exists_congr
      intro a
      rw [Scheme.Pullback.range_fst_of_isPullback (P.isPullback_pullback_marking s a)]
      rfl
    refine bigJFixed_clutch_stable (fun i => (A i).pullback s) (G.pullback s)
      (fun i => GenusZero.of_isPullback (IsPullback.of_hasPullback _ s) (ha i))
      (GenusZero.of_isPullback (IsPullback.of_hasPullback _ s) hg) r ?_ ?_ ?_
    · intro i
      apply pullback.hom_ext
      · erw [Category.assoc, G.pullback_map_fst, (A i).pullback_map_fst, ← Category.assoc,
          show r i ≫ pullback.fst G.curve.toBase s = _ from (hr i).w, Category.assoc, map]
        rfl
      · rw [Category.assoc, show (G.pullback s).map ≫ pullback.snd q s = _ from (G.pullback s).w]
        exact ((B i).pullback s).w.trans ((A i).pullback s).w.symm
    · intro z
      obtain ⟨i, hi⟩ := cover (t z)
      exact ⟨i, by rw [ran]; exact hi⟩
    · intro i x
      have e : t (r i x) = j i (pullback.fst (A i).curve.toBase s x) := by
        erw [← Scheme.Hom.comp_apply, (hr i).w, Scheme.Hom.comp_apply]
      change (∃ a, x ∈ Set.range (((A i).curve.pullback s).marking a)) ↔
        (∃ a, r i x ∈ Set.range ((G.curve.pullback s).marking a)) ∨ _
      erw [mark, mark, marks]
      simp only [ran, show pullback.fst G.curve.toBase s = t from rfl, e]
      exact or_congr Iff.rfl (exists_congr fun l => and_congr Iff.rfl
        (show j i (pullback.fst (A i).curve.toBase s x) ∈ Set.range (j l) ↔
          t (r i x) ∈ Set.range (j l) by rw [e]))
  simp only [PrestableMap.isStableMap_iff]
  constructor
  · exact fun h i K _ _ s => (fibre K s).mp (h K s) i
  · exact fun h K _ _ s => (fibre K s).mpr fun i => h i K s

end HodgeAtoms
