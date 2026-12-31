module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Countable
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.Projectivization.AffineChart

@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- The ambient projective `5`-space over `ℂ`, with the six standard affine charts as a complex
analytic manifold. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.ambient_manifold"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.ambient_manifold» :
    ∃ (ambient : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ))),
      letI := ambient
      ∃ (A : Fin 6 → OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ)),
        atlas (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) = Set.range A ∧
        (∀ j, (A j).source = {q | q.rep j ≠ 0} ∧ (A j).target = Set.univ ∧
          ∀ q ∈ (A j).source, ∀ k, A j q k = projectiveAffineCoords q j (j.succAbove k)) ∧
        IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)) := by
  classical
  have hw : ∀ (j : Fin 6) (z : Fin 5 → ℂ), Fin.insertNth (α := fun _ => ℂ) j 1 z ≠ 0 := by
    intro j z h
    have h1 := congrFun h j
    simp only [Fin.insertNth_apply_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hrep : ∀ (v : {v : Fin 6 → ℂ // v ≠ 0}) (j : Fin 6),
      (Projectivization.mk' ℂ v).rep j ≠ 0 ↔ v.1 j ≠ 0 := by
    intro v j
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    rw [Projectivization.mk'_eq_mk, ← ha]
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_ne_zero_iff]
    exact and_iff_right (Units.ne_zero a)
  have hpre : ∀ j : Fin 6,
      Projectivization.mk' ℂ ⁻¹' {q : Projectivization ℂ (Fin 6 → ℂ) | q.rep j ≠ 0} =
        {v : {v : Fin 6 → ℂ // v ≠ 0} | v.1 j ≠ 0} := by
    intro j
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    exact hrep v j
  have hopen : ∀ j : Fin 6, IsOpen {q : Projectivization ℂ (Fin 6 → ℂ) | q.rep j ≠ 0} := by
    intro j
    refine (Projectivization.isQuotientMap_mk'.isCoinducing.isOpen_preimage).mp ?_
    rw [hpre j]
    have hset : {v : {v : Fin 6 → ℂ // v ≠ 0} | v.1 j ≠ 0} =
        (fun v => v.1 j) ⁻¹' {0}ᶜ := by ext v; simp
    rw [hset]
    exact isOpen_compl_singleton.preimage ((continuous_apply j).comp continuous_subtypeVal)
  have hratio : ∀ (v : {v : Fin 6 → ℂ // v ≠ 0}) (j' : Fin 6) (k : Fin 5),
      (Projectivization.mk' ℂ v).rep (j'.succAbove k) / (Projectivization.mk' ℂ v).rep j' =
        v.1 (j'.succAbove k) / v.1 j' := by
    intro v j' k
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    rw [Projectivization.mk'_eq_mk, ← ha]
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    exact mul_div_mul_left _ _ (Units.ne_zero a)
  have hcomp : ∀ j : Fin 6,
      (fun q : Projectivization ℂ (Fin 6 → ℂ) => fun k => q.rep (j.succAbove k) / q.rep j) ∘
        Projectivization.mk' ℂ = fun v k => v.1 (j.succAbove k) / v.1 j := by
    intro j
    funext v k
    exact hratio v j k
  have hcontOn : ∀ j : Fin 6,
      ContinuousOn (fun q : Projectivization ℂ (Fin 6 → ℂ) => fun k => q.rep (j.succAbove k) / q.rep j)
        {q | q.rep j ≠ 0} := by
    intro j
    refine (Topology.IsQuotientMap.continuousOn_isOpen_iff Projectivization.isQuotientMap_mk' (hopen j)).mpr ?_
    rw [hcomp j, hpre j]
    refine continuousOn_pi' (fun k => ?_)
    apply ContinuousOn.div _ _ (fun v hv => hv)
    · exact ((continuous_apply _).comp continuous_subtypeVal).continuousOn
    · exact ((continuous_apply j).comp continuous_subtypeVal).continuousOn
  have han : ∀ (j : Fin 6) (i : Fin 6) (s : Set (Fin 5 → ℂ)),
      AnalyticOnNhd ℂ (fun z => Fin.insertNth (α := fun _ => ℂ) j 1 z i) s := by
    intro j i s
    by_cases hi : i = j
    · subst hi
      simp only [Fin.insertNth_apply_same]
      exact analyticOnNhd_const
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [Fin.insertNth_apply_succAbove]
      show AnalyticOnNhd ℂ (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m)) s
      exact ContinuousLinearMap.analyticOnNhd _ s
  let chart : Fin 6 → OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ) :=
    fun j =>
    { toFun := fun q k => q.rep (j.succAbove k) / q.rep j
      invFun := fun z => Projectivization.mk' ℂ ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩
      source := {q | q.rep j ≠ 0}
      target := Set.univ
      map_source' := by
        intro q _
        exact Set.mem_univ _
      map_target' := by
        intro z _
        exact (hrep ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩ j).mpr (by
          simp [Fin.insertNth_apply_same])
      continuousOn_toFun := hcontOn j
      continuousOn_invFun := by
        apply Continuous.continuousOn
        exact Projectivization.continuous_mk'.comp
          (Continuous.subtype_mk (continuous_pi (fun i => by
            by_cases hi : i = j
            · subst hi
              simp only [Fin.insertNth_apply_same]
              exact continuous_const
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
              simp only [Fin.insertNth_apply_succAbove]
              exact continuous_apply k)) _)
      left_inv' := by
        intro q hq
        conv_rhs => rw [← q.mk_rep]
        rw [Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
        refine ⟨(q.rep j)⁻¹, ?_⟩
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul,
            inv_mul_cancel₀ hq]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul]
          rw [div_eq_inv_mul]
      right_inv' := by
        intro z _
        funext k
        show (Projectivization.mk' ℂ ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩).rep
            (j.succAbove k) / (Projectivization.mk' ℂ ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩).rep j = z k
        simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]
          using hratio ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩ j k
      open_source := hopen j
      open_target := isOpen_univ }
  let ambient : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) :=
    { atlas := Set.range chart
      chartAt := fun q => chart (Classical.choose (show ∃ j : Fin 6, q.rep j ≠ 0 from by
        by_contra! h
        exact q.rep_ne_zero (funext h)))
      mem_chart_source := by
        intro q
        exact Classical.choose_spec (show ∃ j : Fin 6, q.rep j ≠ 0 from by
          by_contra! h
          exact q.rep_ne_zero (funext h))
      chart_mem_atlas := by
        intro q
        exact Set.mem_range_self _ }
  letI := ambient
  have hMan : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)) := by
    refine isManifold_of_contDiffOn _ ω _ ?_
    rintro e e' ⟨j, rfl⟩ ⟨j', rfl⟩
    have hT : ContDiffOn ℂ ω
        (fun z k => Fin.insertNth (α := fun _ => ℂ) j 1 z (j'.succAbove k) / Fin.insertNth (α := fun _ => ℂ) j 1 z j')
        {z : Fin 5 → ℂ | Fin.insertNth (α := fun _ => ℂ) j 1 z j' ≠ 0} :=
      (analyticOnNhd_pi_iff.mpr (fun k =>
        AnalyticOnNhd.div (han j (j'.succAbove k) _) (han j j' _) (fun z hz => hz))).contDiffOn_of_completeSpace
    convert hT using 1
    · funext z k
      simp only [OpenPartialHomeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.symm_toPartialEquiv,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
      show (chart j') ((chart j).symm z) k = Fin.insertNth (α := fun _ => ℂ) j 1 z (j'.succAbove k) / Fin.insertNth (α := fun _ => ℂ) j 1 z j'
      show (Projectivization.mk' ℂ ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩).rep (j'.succAbove k) / (Projectivization.mk' ℂ ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩).rep j' = Fin.insertNth (α := fun _ => ℂ) j 1 z (j'.succAbove k) / Fin.insertNth (α := fun _ => ℂ) j 1 z j'
      exact hratio ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩ j' k
    · ext z
      simp only [OpenPartialHomeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.symm_toPartialEquiv,
        PartialEquiv.trans_source, PartialEquiv.symm_source, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.range_id, Set.inter_univ, Set.univ_inter,
        Set.preimage_univ, Set.preimage_comp, Function.comp_id, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_univ, true_and]
      constructor
      · intro hz
        exact (hrep ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩ j').mp hz.2
      · intro hz
        exact ⟨Set.mem_univ _, (hrep ⟨Fin.insertNth (α := fun _ => ℂ) j 1 z, hw j z⟩ j').mpr hz⟩
  exact ⟨ambient, chart, rfl, (fun j => ⟨rfl, rfl, fun q _ k => rfl⟩), hMan⟩
