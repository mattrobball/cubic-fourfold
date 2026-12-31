module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.trivial_weight_one_equivariant_chern_lambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.isomorphic_lines_first_chern_eq
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import Mathlib.Topology.VectorBundle.Hom

public noncomputable section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- The equivariant first Chern class of the trivial line bundle with the weight-one lift
over a space with trivial `ℂˣ`-action is the degree-two component of `borelLambda`. -/
theorem equivariantFirstChernClass_trivial_weight_one {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) :
    ∃ (hρ_one : ∀ (y : Y) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)))),
      equivariantFirstChernClass Y (fun _ : Y => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont =
        DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          (borelLambda Y ℂ) := by
  obtain ⟨h1, hm, hc, heq⟩ := trivialWeightOneEquivariantChernLambda htriv
  exact ⟨h1, hm, hc, heq.trans (borelLambda_component_two_eq (Y := Y)).symm⟩

/-- The equivariant first Chern class of the trivial line bundle with the weight `(-1)` lift
over a space with trivial `ℂˣ`-action is minus the degree-two component of `borelLambda`. -/
theorem equivariantFirstChernClass_trivial_weight_neg_one {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) :
    ∃ (hρ_one : ∀ (y : Y) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) =
            ⟨s • t • y, (s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)))),
      equivariantFirstChernClass Y (fun _ : Y => ℂ)
          (fun u _ => ((u : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont =
        -DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          (borelLambda Y ℂ) := by
  have h1m : ∀ (y : Y) (v : ℂ),
      (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩ := by
    intro y v
    refine TotalSpace.ext_iff.2 ⟨one_smul ℂˣ y, heq_of_eq ?_⟩
    simp
  have hmm : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
      (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) =
        ⟨s • t • y, (s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
          ((t : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ v)⟩ := by
    intro s t y v
    refine TotalSpace.ext_iff.2 ⟨mul_smul s t y, heq_of_eq ?_⟩
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Units.val_mul,
      smul_eq_mul, mul_inv_rev]
    ring
  have hcm : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
      (⟨q.1 • q.2.1, (q.1 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ))) := by
    have hproj : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => q.2.1) :=
      (FiberBundle.continuous_proj ℂ (fun _ : Y => ℂ)).comp continuous_snd
    have hsnd : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => q.2.2) :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd Y ℂ).continuous.comp continuous_snd)
    have hval : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => ((q.1 : ℂ))⁻¹) := by
      have he : (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => ((q.1 : ℂ))⁻¹) =
          (fun u : ℂˣ => ((u⁻¹ : ℂˣ) : ℂ)) ∘ Prod.fst := by
        funext q
        simp [Units.val_inv_eq_inv_val]
      rw [he]
      exact (by fun_prop : Continuous (fun u : ℂˣ => ((u⁻¹ : ℂˣ) : ℂ))).comp continuous_fst
    have hcont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
        (q.1 • q.2.1, (q.1 : ℂ)⁻¹ * q.2.2)) :=
      (continuous_fst.smul hproj).prodMk (hval.mul hsnd)
    exact (Bundle.Trivial.homeomorphProd Y ℂ).symm.continuous.comp hcont
  obtain ⟨h1', hm', hc', heq1⟩ := equivariantFirstChernClass_trivial_weight_one htriv
  obtain ⟨instFB, instVB, hD1, hDm, hDcont, hdual⟩ :=
    (equivariantFirstChernClass_pullback_dual (ContinuousMap.id Y) (fun t y => rfl)).2
      (fun _ => ℂ) (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1' hm' hc'
  letI := instFB
  letI := instVB
  letI : TopologicalSpace (TotalSpace ℂ
      (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y)) :=
    TopologicalSpace.induced
      (fun p : TotalSpace ℂ (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) =>
        (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y))) inferInstance
  refine ⟨h1m, hmm, hcm, ?_⟩
  let he : ∀ y : Y, (fun _ : Y => ℂ) y ≃L[ℂ]
      ((fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) := fun _ =>
    { toFun := fun v => v • ContinuousLinearMap.id ℂ ℂ,
      invFun := fun φ => φ 1,
      left_inv := fun v => by simp,
      right_inv := fun φ => by
        apply ContinuousLinearMap.ext
        intro w
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        have hφw : φ w = w * φ 1 := by
          conv_lhs => rw [← mul_one w]
          rw [← smul_eq_mul, map_smul]
          simp [smul_eq_mul]
        rw [hφw, mul_comm],
      map_add' := fun v w => add_smul v w (ContinuousLinearMap.id ℂ ℂ),
      map_smul' := fun c v => by simp [smul_smul, smul_eq_mul],
      continuous_toFun := continuous_id.smul continuous_const,
      continuous_invFun := by fun_prop }
  have heq := equivariantFirstChernClass_eq_of_equivariantIso
    (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) (fun _ => ℂ) (fun _ => ℂ)
    ((fun t y => ContinuousLinearMap.precomp ℂ
      ((congrArg (fun z => (fun _ : Y => ℂ) (t • y) →L[ℂ] (fun _ : Y => ℂ) z)
        (inv_smul_smul t y)) ▸
        (((t⁻¹ : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ))) :
      ∀ (t : ℂˣ) (y : Y), ((fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) →L[ℂ]
        ((fun _ : Y => ℂ) (t • y) →L[ℂ] Bundle.Trivial Y ℂ (t • y)))
    hD1 hDm hDcont (fun u _ => ((u : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ) h1m hmm hcm
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1' hm' hc'
    (fun y => ((ContinuousLinearMap.apply ℂ ℂ).flip :
      ((fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) →L[ℂ] (fun _ : Y => ℂ) y →L[ℂ] ℂ))
    (by
      rw [continuous_iff_continuousAt]
      intro q0
      have hφ : ContinuousAt (fun q : {p : TotalSpace ℂ
            (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) ×
            TotalSpace ℂ (fun _ : Y => ℂ) // p.1.1 = p.2.1} =>
          TotalSpace.mk' (ℂ →L[ℂ] ℂ) (E := fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) q.1.1.1 q.1.1.2) q0 := by
        have h1 : Continuous (fun p : TotalSpace ℂ
            (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) =>
            (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y))) :=
          continuous_induced_dom
        exact ((h1.comp (continuous_fst.comp continuous_subtype_val)).continuousAt)
      have hv : ContinuousAt (fun q : {p : TotalSpace ℂ
            (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) ×
            TotalSpace ℂ (fun _ : Y => ℂ) // p.1.1 = p.2.1} =>
          TotalSpace.mk' ℂ (E := fun _ : Y => ℂ) q.1.1.1
            (cast (congrArg (fun _ : Y => ℂ) q.2.symm) q.1.2.2)) q0 := by
        have hcont : Continuous (fun q : {p : TotalSpace ℂ
              (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) ×
              TotalSpace ℂ (fun _ : Y => ℂ) // p.1.1 = p.2.1} =>
            (q.1.1.1, cast (congrArg (fun _ : Y => ℂ) q.2.symm) q.1.2.2) :
            {p : TotalSpace ℂ (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) ×
              TotalSpace ℂ (fun _ : Y => ℂ) // p.1.1 = p.2.1} → Y × ℂ) := by
          simp only [cast_eq]
          refine Continuous.prodMk ?_ ?_
          · exact (FiberBundle.continuous_proj ℂ _).comp
              (continuous_fst.comp continuous_subtype_val)
          · exact continuous_snd.comp
              ((Bundle.Trivial.homeomorphProd Y ℂ).continuous.comp
                (continuous_snd.comp continuous_subtype_val))
        exact ((Bundle.Trivial.homeomorphProd Y ℂ).symm.continuous.comp hcont).continuousAt
      have h := hφ.clm_bundle_apply hv
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
      exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd Y ℂ).continuous).continuousAt.comp h)
    (by
      intro t y φ v
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, cast_eq,
        Units.val_inv_eq_inv_val, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, inv_mul_cancel₀ (Units.ne_zero t), one_smul])
    (by
      intro y φ v hφ hv
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
      have h1 : φ 1 ≠ 0 := by
        intro h0
        apply hφ
        apply ContinuousLinearMap.ext
        intro w
        have hφw : φ w = w * φ 1 := by
          conv_lhs => rw [← mul_one w]
          rw [← smul_eq_mul, map_smul]
          simp [smul_eq_mul]
        rw [hφw, h0, mul_zero]
        rfl
      have hφw : φ v = v * φ 1 := by
        conv_lhs => rw [← mul_one v]
        rw [← smul_eq_mul, map_smul]
        simp [smul_eq_mul]
      rw [hφw]
      exact mul_ne_zero hv h1)
    he
    (by
      rw [continuous_induced_rng, continuous_iff_continuousAt]
      intro p0
      rw [continuousAt_hom_bundle]
      refine ⟨?_, ?_⟩
      · exact ((FiberBundle.continuous_proj ℂ _).comp continuous_id).continuousAt
      · have hsnd : Continuous (fun p : TotalSpace ℂ (fun _ : Y => ℂ) => p.2) :=
          continuous_snd.comp
            ((Bundle.Trivial.homeomorphProd Y ℂ).continuous.comp continuous_id)
        have he_apply : ∀ (y : Y) (v : ℂ), he y v = v • ContinuousLinearMap.id ℂ ℂ :=
          fun y v => rfl
        show ContinuousAt (fun p : TotalSpace ℂ (fun _ : Y => ℂ) =>
          ContinuousLinearMap.inCoordinates ℂ (fun _ : Y => ℂ) ℂ (Bundle.Trivial Y ℂ)
            p0.1 p.1 p0.1 p.1 ((he p.1) p.2)) p0
        have heq : (fun p : TotalSpace ℂ (fun _ : Y => ℂ) =>
            ContinuousLinearMap.inCoordinates ℂ (fun _ : Y => ℂ) ℂ (Bundle.Trivial Y ℂ)
              p0.1 p.1 p0.1 p.1 ((he p.1) p.2)) =
            (fun p : TotalSpace ℂ (fun _ : Y => ℂ) =>
              p.2 • ContinuousLinearMap.id ℂ ℂ) := by
          funext p
          simp [ContinuousLinearMap.inCoordinates, he_apply]
        rw [heq]
        exact (hsnd.smul continuous_const).continuousAt)
    (by
      have he_apply : ∀ (y : Y) (v : ℂ), he y v = v • ContinuousLinearMap.id ℂ ℂ :=
        fun y v => rfl
      intro t y v
      rw [he_apply, he_apply]
      apply ContinuousLinearMap.ext
      intro w
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, cast_eq,
        Units.val_inv_eq_inv_val, smul_eq_mul]
      ring)
  exact heq.trans (hdual.trans (congrArg Neg.neg heq1))

end HodgeAtoms
