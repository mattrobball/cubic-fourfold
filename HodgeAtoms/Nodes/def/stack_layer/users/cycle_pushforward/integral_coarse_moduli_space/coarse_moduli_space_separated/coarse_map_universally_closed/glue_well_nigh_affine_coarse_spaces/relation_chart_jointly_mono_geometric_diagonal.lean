module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Etale diagonal criterion: two maps `a, b : Y ⟶ M` that agree after an etale map
`mi : M ⟶ U` and agree on every geometric point of `Y` after passing to a further
algebraically closed field are equal. The diagonal of the etale (hence unramified) map
`mi` is an open immersion into `M ×_U M`; the pair `(a, b)` lands in this diagonal on
geometric points, and every point of `Y` is the image of a geometric point, so the pair
factors through the diagonal, giving `a = b`. Geometric agreement alone does not suffice
for non-reduced `Y`; etaleness of `mi` is what promotes it to equality of morphisms. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_geometric_diagonal"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_geometricDiagonal
    {M U Y : Scheme.{u}} (mi : M ⟶ U) (hmi : Etale mi) (a b : Y ⟶ M)
    (hai : a ≫ mi = b ≫ mi)
    (hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Y),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)), ι ≫ t ≫ a = ι ≫ t ≫ b) :
    a = b := by
  haveI := hmi
  have hdiag : IsOpenImmersion (Limits.pullback.diagonal mi) := inferInstance
  have hrange : Set.range ⇑(Limits.pullback.lift a b hai) ⊆
      Set.range ⇑(Limits.pullback.diagonal mi) := by
    rintro _ ⟨y, rfl⟩
    set t := Y.fromSpecAlgebraicClosure y with ht_def
    have ht_apply : ∀ p, t p = y := by
      intro p
      rw [ht_def]
      exact Scheme.fromSpecAlgebraicClosure_apply Y y p
    obtain ⟨L, instFL, instAlgL, ι, hι⟩ :=
      hgeo (AlgebraicClosure (Y.residueField y)) t
    letI := instFL
    letI := instAlgL
    have hmap : (ι ≫ t) ≫ Limits.pullback.lift a b hai =
        (ι ≫ t ≫ a) ≫ Limits.pullback.diagonal mi := by
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.diagonal_fst,
          Category.comp_id]
      · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.diagonal_snd,
          Category.comp_id]
        exact hι.symm
    obtain ⟨pt⟩ : Nonempty ↥(Spec (CommRingCat.of L)) := inferInstance
    refine ⟨a y, ?_⟩
    have hpt : ((ι ≫ t) ≫ Limits.pullback.lift a b hai) pt =
        ((ι ≫ t ≫ a) ≫ Limits.pullback.diagonal mi) pt := by
      rw [hmap]
    simp only [Scheme.Hom.comp_apply, ht_apply] at hpt
    exact hpt.symm
  set q := IsOpenImmersion.lift (Limits.pullback.diagonal mi) (Limits.pullback.lift a b hai) hrange with hq_def
  have hq : q ≫ Limits.pullback.diagonal mi = Limits.pullback.lift a b hai :=
    IsOpenImmersion.lift_fac _ _ _
  have ha : q = a := by
    have h := congrArg (· ≫ Limits.pullback.fst mi mi) hq
    simpa [Limits.pullback.lift_fst, Limits.pullback.diagonal_fst] using h
  have hb : q = b := by
    have h := congrArg (· ≫ Limits.pullback.snd mi mi) hq
    simpa [Limits.pullback.lift_snd, Limits.pullback.diagonal_snd] using h
  exact ha.symm.trans hb

end HodgeAtoms.Stack
