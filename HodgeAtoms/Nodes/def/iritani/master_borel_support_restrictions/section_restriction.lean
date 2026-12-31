module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.trivial_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.isomorphic_lines_first_chern_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import Mathlib.Topology.VectorBundle.Hom

public section

open CategoryTheory Bundle

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Restriction of an equivariant first Chern class along a weight `-1` section.** Let
`f : Y → Y'` be an equivariant map from a space with trivial `ℂˣ`-action, and let the pullback of
an equivariant line bundle `L` along `f` have a continuous nowhere-zero section `τ` on which `t`
acts by `t⁻¹`. Then `f^* c₁^T(L) = -λ` in degree two. -/
theorem borelRestriction_chern_eq_neg_lambda_of_section {Y Y' : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (L : Y' → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y'), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y') (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y') (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (τ : ∀ y, L (f y)) (hτc : Continuous (fun y => (⟨f y, τ y⟩ : TotalSpace ℂ L)))
    (hτ0 : ∀ y, τ y ≠ 0)
    (hτ : ∀ (t : ℂˣ) (y : Y), (⟨t • f y, ρ t (f y) (τ y)⟩ : TotalSpace ℂ L) =
      ⟨f y, ((t : ℂ)⁻¹) • τ y⟩) :
    (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom
        (equivariantFirstChernClass Y' L ρ h₁ hₘ hc) =
      -DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        (borelLambda Y ℂ) := by
  obtain ⟨h1c, hmc, hcc, heqw⟩ := equivariantFirstChernClass_trivial_weight_neg_one htriv
  obtain ⟨ρP, hHEq, hP1, hPm, hPc⟩ := equivariantPullbackAction f hf L ρ h₁ hₘ hc
  have hrestr := borelAssociatedPullbackEuler f hf L ρ h₁ hₘ hc ρP hHEq hP1 hPm hPc
  refine hrestr.trans (Eq.trans ?_ heqw)
  obtain ⟨instFB, instVB, hD1, hDm, hDcont, -⟩ :=
    (equivariantFirstChernClass_pullback_dual (ContinuousMap.id Y) (fun t y => rfl)).2
      (fun _ => ℂ) (fun u _ => ((u : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ) h1c hmc hcc
  letI := instFB
  letI := instVB
  letI : TopologicalSpace (TotalSpace ℂ
      (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y)) :=
    TopologicalSpace.induced
      (fun p : TotalSpace ℂ (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) =>
        (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y))) inferInstance
  have hfin : ∀ y, Module.finrank ℂ (L (f y)) = 1 := fun y => by
    have h := ((trivializationAt ℂ L (f y)).continuousLinearEquivAt ℂ (f y)
      (FiberBundle.mem_baseSet_trivializationAt' (f y))).toLinearEquiv.finrank_eq
    rw [h, Module.finrank_self]
  let T0 : ∀ y : Y, L (f y) ≃L[ℂ] ℂ := fun y =>
    (trivializationAt ℂ L (f y)).continuousLinearEquivAt ℂ (f y)
      (FiberBundle.mem_baseSet_trivializationAt' (f y))
  have hT0 : ∀ y, T0 y (τ y) ≠ 0 := fun y h =>
    hτ0 y ((T0 y).injective (h.trans (map_zero (T0 y)).symm))
  let e : ∀ y : Y, L (f y) ≃L[ℂ] ℂ := fun y =>
    (T0 y).trans (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ (hT0 y))).symm
  have he_symm : ∀ (y : Y) (a : ℂ), (e y).symm a = a • τ y := by
    intro y a
    apply (T0 y).injective
    rw [map_smul]
    show T0 y ((T0 y).symm (a * T0 y (τ y))) = a • T0 y (τ y)
    rw [ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
  have he_smul : ∀ (y : Y) (a : ℂ), e y (a • τ y) = a := fun y a => by
    rw [← he_symm, ContinuousLinearEquiv.apply_symm_apply]
  have hecont : Continuous (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) =>
      (⟨p.proj, e p.proj p.snd⟩ : TotalSpace ℂ (fun _ : Y => ℂ))) := by
    have hbase : Continuous (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) => p.proj) :=
      FiberBundle.continuous_proj ℂ _
    have hlift : Continuous (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) =>
        (⟨f p.proj, p.snd⟩ : TotalSpace ℂ L)) :=
      Pullback.continuous_lift ℂ L f
    have hcoord : Continuous (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) => e p.proj p.snd) := by
      rw [continuous_iff_continuousAt]
      intro p0
      let T := trivializationAt ℂ L (f p0.proj)
      have hbs : ∀ᶠ p in nhds p0, f p.proj ∈ T.baseSet :=
        (f.continuous.comp hbase).continuousAt.preimage_mem_nhds
          (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
      have hnum : ContinuousAt (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) =>
          (T ⟨f p.proj, p.snd⟩).2) p0 := by
        have h := (T.continuousOn.continuousAt (T.open_source.mem_nhds
          (T.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' _)))).comp
          (f := fun p : TotalSpace ℂ ((⇑f) *ᵖ L) => (⟨f p.proj, p.snd⟩ : TotalSpace ℂ L))
          (x := p0) hlift.continuousAt
        exact continuous_snd.continuousAt.comp h
      have hden : ContinuousAt (fun p : TotalSpace ℂ ((⇑f) *ᵖ L) =>
          (T ⟨f p.proj, τ p.proj⟩).2) p0 := by
        have h := (T.continuousOn.continuousAt (T.open_source.mem_nhds
          (T.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' _)))).comp
          (f := fun p : TotalSpace ℂ ((⇑f) *ᵖ L) =>
            (⟨f p.proj, τ p.proj⟩ : TotalSpace ℂ L))
          (x := p0) (hτc.comp hbase).continuousAt
        exact continuous_snd.continuousAt.comp h
      have hlin : ∀ (z : Y), f z ∈ T.baseSet → ∀ (a : ℂ),
          (T ⟨f z, a • τ z⟩).2 = a * (T ⟨f z, τ z⟩).2 := fun z hz a => by
        have h := (T.linear ℂ hz).map_smul a (τ z)
        simpa only [smul_eq_mul] using h
      have hne : ∀ (z : Y), f z ∈ T.baseSet → (T ⟨f z, τ z⟩).2 ≠ 0 := by
        intro z hz h0
        apply hτ0 z
        apply (T.continuousLinearEquivAt ℂ (f z) hz).injective
        rw [map_zero]
        exact h0
      refine (hnum.div hden (hne _ (FiberBundle.mem_baseSet_trivializationAt' _))).congr ?_
      filter_upwards [hbs] with p hp
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (τ p.proj) (hτ0 _)).mp
        (hfin p.proj) p.snd
      rw [Pi.div_apply]
      have h1 : e p.proj p.snd = a := by
        conv_lhs => rw [← ha]
        exact he_smul _ _
      have h2 : (T ⟨f p.proj, p.snd⟩).2 = a * (T ⟨f p.proj, τ p.proj⟩).2 := by
        conv_lhs => rw [← ha]
        exact hlin _ hp a
      rw [h1, h2, mul_div_cancel_right₀ _ (hne _ hp)]
    exact (Bundle.Trivial.homeomorphProd Y ℂ).symm.continuous.comp (hbase.prodMk hcoord)
  have heint : ∀ (t : ℂˣ) (y : Y) (v : L (f y)),
      e (t • y) (ρP t y v) = ((t : ℂ)⁻¹) • e y v := by
    intro t y v
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (τ y) (hτ0 y)).mp (hfin y) v
    have h1 : HEq (ρ t (f y) (τ y)) (((t : ℂ)⁻¹) • τ y) := (TotalSpace.mk.inj (hτ t y)).2
    have key : ∀ (z : Y), z = y → ∀ u : L (f z), HEq u ((a * (t : ℂ)⁻¹) • τ y) →
        e z u = a * (t : ℂ)⁻¹ := by
      intro z hz u hu
      subst hz
      rw [eq_of_heq hu, he_smul]
    have h2 : HEq (ρP t y v) ((a * (t : ℂ)⁻¹) • τ y) := by
      refine (hHEq t y v).trans ?_
      have h3 : ρ t (f y) v = a • ρ t (f y) (τ y) := by
        conv_lhs => rw [← ha]
        exact map_smul _ _ _
      have h4 : ∀ (z : Y') (hz : z = f y) (u : L z), HEq u (((t : ℂ)⁻¹) • τ y) →
          HEq (a • u) ((a * (t : ℂ)⁻¹) • τ y) := by
        intro z hz u hu
        subst hz
        rw [eq_of_heq hu, smul_smul]
      rw [h3]
      exact h4 _ (by rw [← hf, htriv]) _ h1
    rw [key (t • y) (htriv t y) _ h2]
    have h5 : e y v = a := by rw [← ha, he_smul]
    rw [h5, smul_eq_mul, mul_comm]
  letI : ∀ y, AddCommGroup ((⇑f *ᵖ L) y) := fun y => inferInstanceAs (AddCommGroup (L (f y)))
  exact equivariantFirstChernClass_eq_of_equivariantIso
    (fun _ => ℂ) ((⇑f) *ᵖ L)
    (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y)
    (fun u _ => ((u : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ) h1c hmc hcc
    ρP hP1 hPm hPc
    ((fun t y => ContinuousLinearMap.precomp ℂ
      ((congrArg (fun z => (fun _ : Y => ℂ) (t • y) →L[ℂ] (fun _ : Y => ℂ) z)
        (inv_smul_smul t y)) ▸
        ((((t⁻¹ : ℂˣ) : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℂ))) :
      ∀ (t : ℂˣ) (y : Y), ((fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) →L[ℂ]
        ((fun _ : Y => ℂ) (t • y) →L[ℂ] Bundle.Trivial Y ℂ (t • y)))
    hD1 hDm hDcont
    (fun y => (ContinuousLinearMap.apply ℂ ℂ :
      (fun _ : Y => ℂ) y →L[ℂ] ((fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) →L[ℂ] ℂ))
    (by
      rw [continuous_iff_continuousAt]
      intro q0
      have h1 : Continuous (fun p : TotalSpace ℂ
          (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) =>
          (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y))) :=
        continuous_induced_dom
      have hφ := (h1.comp (continuous_snd.comp (continuous_subtype_val (p := fun p :
        TotalSpace ℂ (fun _ : Y => ℂ) × TotalSpace ℂ
          (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) =>
          p.1.proj = p.2.proj)))).continuousAt (x := q0)
      have hv : Continuous (fun q : {p : TotalSpace ℂ (fun _ : Y => ℂ) × TotalSpace ℂ
            (fun y => (fun _ : Y => ℂ) y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.proj = p.2.proj} =>
          (Bundle.Trivial.homeomorphProd Y ℂ).symm
            (q.1.2.proj, (Bundle.Trivial.homeomorphProd Y ℂ q.1.1).2)) := by
        refine (Bundle.Trivial.homeomorphProd Y ℂ).symm.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact (FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ) _).comp
            (h1.comp (continuous_snd.comp continuous_subtype_val))
        · exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd Y ℂ).continuous.comp
            (continuous_fst.comp continuous_subtype_val))
      have h := hφ.clm_bundle_apply (hv.continuousAt (x := q0))
      exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd Y ℂ).continuous).continuousAt.comp h)
    (by
      intro t y v φ
      simp only [ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, cast_eq,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [Units.val_inv_eq_inv_val, inv_inv, mul_inv_cancel₀ (Units.ne_zero t), one_smul])
    (by
      intro y v φ hv hφ
      simp only [ContinuousLinearMap.apply_apply]
      have hmul : ∀ w : ℂ, φ w = w * φ 1 := fun w => by
        conv_lhs => rw [← mul_one w]
        rw [← smul_eq_mul, map_smul]
        simp [smul_eq_mul]
      have h1 : φ 1 ≠ 0 := by
        intro h0
        apply hφ
        apply ContinuousLinearMap.ext
        intro w
        rw [hmul w, h0, mul_zero]
        rfl
      rw [hmul v]
      exact mul_ne_zero hv h1)
    e hecont heint

end HodgeAtoms
