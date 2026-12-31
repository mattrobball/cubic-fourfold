module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.AlgebraicGeometry.Limits

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The equalizer locus step, over schemes: given `p0 : Z0 ⟶ T` étale, `σ : Z0 ⟶ M`,
`r : T ⟶ M` and an étale `mi : M ⟶ U` with `σ ≫ mi = (p0 ≫ r) ≫ mi`, and assuming that
every geometric point of `T` lifts, after a field extension, to a point of `Z0` at which
`σ` and `p0 ≫ r` agree, the pullback of the diagonal of `mi` (an open immersion, `mi`
being étale) along `(σ, p0 ≫ r) : Z0 ⟶ M ×_U M` is a scheme `Z` étale and surjective
over `T` on which `σ` and `r` agree over `T`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_local_lift_of_geometric_locus"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric_locus
    {T Z0 M U : Scheme.{u}} {p0 : Z0 ⟶ T} {σ : Z0 ⟶ M} {r : T ⟶ M} {mi : M ⟶ U}
    (hp0 : Etale p0) (hmi : Etale mi) (hmi_eq : σ ≫ mi = (p0 ≫ r) ≫ mi)
    (hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
      ∃ (L : Type u) (instFL : Field L),
        letI := instFL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (φ : Spec (CommRingCat.of L) ⟶ Z0),
          φ ≫ p0 = ι ≫ t ∧ φ ≫ σ = (ι ≫ t) ≫ r) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ Z0),
      Etale (q ≫ p0) ∧ Surjective (q ≫ p0) ∧ q ≫ σ = (q ≫ p0) ≫ r := by
  haveI := hp0
  haveI := hmi
  set qq := Limits.pullback.lift σ (p0 ≫ r) hmi_eq with hqq_def
  have hdiag : IsOpenImmersion (Limits.pullback.diagonal mi) := inferInstance
  set Z := Limits.pullback qq (Limits.pullback.diagonal mi) with hZ_def
  have hopen : IsOpenImmersion (Limits.pullback.fst qq (Limits.pullback.diagonal mi)) :=
    inferInstance
  have heq : Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ σ =
      (Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ p0) ≫ r := by
    have h1 : Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ σ =
        Limits.pullback.snd qq (Limits.pullback.diagonal mi) := by
      have hw : Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ qq =
          Limits.pullback.snd qq (Limits.pullback.diagonal mi) ≫
            Limits.pullback.diagonal mi := Limits.pullback.condition
      have := congrArg (· ≫ Limits.pullback.fst mi mi) hw
      simp only [Category.assoc, hqq_def, Limits.pullback.lift_fst,
        Limits.pullback.diagonal_fst, Category.comp_id] at this
      exact this
    have h2 : Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ (p0 ≫ r) =
        Limits.pullback.snd qq (Limits.pullback.diagonal mi) := by
      have hw : Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ qq =
          Limits.pullback.snd qq (Limits.pullback.diagonal mi) ≫
            Limits.pullback.diagonal mi := Limits.pullback.condition
      have := congrArg (· ≫ Limits.pullback.snd mi mi) hw
      simp only [Category.assoc, hqq_def, Limits.pullback.lift_snd,
        Limits.pullback.diagonal_snd, Category.comp_id] at this
      exact this
    rw [h1, ← h2]
    simp only [Category.assoc]
  refine ⟨Z, Limits.pullback.fst qq (Limits.pullback.diagonal mi), ?_, ?_, heq⟩
  · haveI := hopen
    haveI : Etale (Limits.pullback.fst qq (Limits.pullback.diagonal mi)) := inferInstance
    infer_instance
  · refine ⟨?_⟩
    intro y
    set t := T.fromSpecAlgebraicClosure y with ht_def
    have ht_apply : ∀ p, t p = y := by
      intro p
      rw [ht_def]
      exact Scheme.fromSpecAlgebraicClosure_apply T y p
    obtain ⟨L, instFL, ι, φ, hφp, hφσ⟩ := hgeo (AlgebraicClosure (T.residueField y)) t
    letI := instFL
    have hφ : φ ≫ qq = (φ ≫ σ) ≫ Limits.pullback.diagonal mi := by
      apply Limits.pullback.hom_ext
      · simp only [hqq_def, Category.assoc, Limits.pullback.lift_fst,
          Limits.pullback.diagonal_fst, Category.comp_id]
      · simp only [hqq_def, Category.assoc, Limits.pullback.lift_snd,
          Limits.pullback.diagonal_snd, Category.comp_id]
        rw [← Category.assoc, hφp, ← hφσ]
    set ψ : Spec (CommRingCat.of L) ⟶ Z :=
      Limits.pullback.lift φ (φ ≫ σ) hφ with hψ_def
    obtain ⟨pt⟩ : Nonempty ↥(Spec (CommRingCat.of L)) := inferInstance
    refine ⟨ψ pt, ?_⟩
    have hmap : (ψ ≫ Limits.pullback.fst qq (Limits.pullback.diagonal mi) ≫ p0) pt =
        ((ι ≫ t) pt) := by
      have h1 : ψ ≫ Limits.pullback.fst qq (Limits.pullback.diagonal mi) = φ :=
        Limits.pullback.lift_fst φ (φ ≫ σ) hφ
      have h2 : φ ≫ p0 = ι ≫ t := hφp
      rw [← Category.assoc, h1, h2]
    have h2 : (ι ≫ t) pt = y := by
      simp only [Scheme.Hom.comp_apply]
      exact ht_apply _
    rw [h2] at hmap
    simpa only [Scheme.Hom.comp_apply] using hmap

end HodgeAtoms.Stack
