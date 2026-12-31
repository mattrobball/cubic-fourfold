module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_public.weightOneLineBundle_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

public section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The weight-one class is the complex coefficient image of its exponential-sequence
integral first Chern class. -/
theorem weightOneChernClass_def (n : ℕ) :
    letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace n)
    letI := weightOneLineBundle_holomorphic n
    weightOneChernClass n = complexIntegralClass (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2
      (integralFirstChernClass n (TauCeti.ComplexProjectiveSpace n)
        (weightOneLineBundle n).Fiber) := by
  rfl

/-- Pulling back the weight-one complex cohomology class along the standard linear inclusion
`ℂP^n → ℂP^{n+1}` gives the weight-one complex cohomology class on `ℂP^n`. -/
theorem weightOneChernClass_pullback_succ (n : ℕ) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion n)) 2).hom
      (weightOneChernClass (n + 1)) = weightOneChernClass n := by
  let := ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ)
    (TauCeti.ComplexProjectiveSpace n)
  let := ChartedSpace.secondCountable_of_sigmaCompact (Fin (n + 1) → ℂ)
    (TauCeti.ComplexProjectiveSpace (n + 1))
  let := weightOneLineBundle_holomorphic n
  let := weightOneLineBundle_holomorphic (n + 1)
  let g := TauCeti.ComplexProjectiveSpace.inclusion n
  let gTop : TopCat.of (TauCeti.ComplexProjectiveSpace n) ⟶
      TopCat.of (TauCeti.ComplexProjectiveSpace (n + 1)) := TopCat.ofHom g
  have hratio_cast : ∀ (k j : Fin (n + 1)) (p : TauCeti.ComplexProjectiveSpace n),
      TauCeti.ComplexProjectiveSpace.ratio k.castSucc j.castSucc (g p) =
        TauCeti.ComplexProjectiveSpace.ratio k j p := by
    intro k j p
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n p
    simp only [g, TauCeti.ComplexProjectiveSpace.inclusion_mk,
      TauCeti.ComplexProjectiveSpace.ratio_mk, TauCeti.ComplexProjectiveSpace.coe_sphereInclusion]
    have hv : ∀ i : Fin (n + 1),
        (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (n + 1))) v.val) i.castSucc =
          v.val i := by
      intro i
      have hle : i.castSucc = Fin.castLE (Nat.le_succ (n + 1)) i := rfl
      rw [hle]
      exact EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE (Nat.le_succ (n + 1)) v.val i
    rw [hv j, hv k]
  have hratio_last : ∀ (k : Fin (n + 1)) (p : TauCeti.ComplexProjectiveSpace n),
      TauCeti.ComplexProjectiveSpace.ratio k.castSucc (Fin.last (n + 1)) (g p) = 0 := by
    intro k p
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n p
    simp only [g, TauCeti.ComplexProjectiveSpace.inclusion_mk,
      TauCeti.ComplexProjectiveSpace.ratio_mk, TauCeti.ComplexProjectiveSpace.coe_sphereInclusion]
    have h0 :
        (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (n + 1))) v.val)
          (Fin.last (n + 1)) = 0 :=
      EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le _ _ (Fin.val_last _).ge
    rw [h0, zero_div]
  have hmem : ∀ (k : Fin (n + 1)) {p : TauCeti.ComplexProjectiveSpace n},
      p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k →
      g p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k.castSucc := by
    intro k p hp
    simpa [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff, hratio_cast k k p] using hp
  let snocL : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => Fin.snoc (α := fun _ => ℂ) z 0
        map_add' := fun x y => by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp
        map_smul' := fun c x => by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp }
  have hchart : ∀ (k : Fin (n + 1)) (p : TauCeti.ComplexProjectiveSpace n),
      TauCeti.ComplexProjectiveSpace.affineChart k.castSucc (g p) =
        snocL (TauCeti.ComplexProjectiveSpace.affineChart k p) := by
    intro k p
    ext j
    refine Fin.lastCases ?_ ?_ j
    · rw [TauCeti.ComplexProjectiveSpace.affineChart_apply]
      have hsucc : k.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
        split_ifs with hlt
        · omega
        · simp
      rw [hsucc, hratio_last k p]
      change (0 : ℂ) = Fin.snoc (α := fun _ => ℂ) (TauCeti.ComplexProjectiveSpace.affineChart k p) 0 (Fin.last n)
      simp
    · intro i
      rw [TauCeti.ComplexProjectiveSpace.affineChart_apply]
      have hsucc : k.castSucc.succAbove i.castSucc = (k.succAbove i).castSucc := by
        apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs <;> simp_all <;> omega
      rw [hsucc, hratio_cast]
      change TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove i) p =
        Fin.snoc (α := fun _ => ℂ) (TauCeti.ComplexProjectiveSpace.affineChart k p) 0 i.castSucc
      rw [Fin.snoc_castSucc, TauCeti.ComplexProjectiveSpace.affineChart_apply]
  have hg_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω g := by
    intro p
    obtain ⟨k, hk⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
        (fun q => (TauCeti.ComplexProjectiveSpace.affineChart k.castSucc).symm
          (snocL (TauCeti.ComplexProjectiveSpace.affineChart k q)))
        (TauCeti.ComplexProjectiveSpace.affineOpen k) :=
      ((TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm k.castSucc ω).comp
        snocL.contDiff.contMDiff).comp_contMDiffOn
          (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ω)
    have hcongr : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω g
        (TauCeti.ComplexProjectiveSpace.affineOpen k) := by
      refine hcomp.congr fun q hq => ?_
      rw [← hchart k q]
      have hsrc : g q ∈ (TauCeti.ComplexProjectiveSpace.affineChart k.castSucc).source := by
        rw [TauCeti.ComplexProjectiveSpace.affineChart_source]
        exact hmem k hq
      exact ((TauCeti.ComplexProjectiveSpace.affineChart k.castSucc).left_inv hsrc).symm
    exact hcongr.contMDiffAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hk)
  let gMap : ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
      (TauCeti.ComplexProjectiveSpace n) (TauCeti.ComplexProjectiveSpace (n + 1)) ω :=
    ⟨g, hg_smooth⟩
  -- Holomorphic line bundle isomorphism `(weightOneLineBundle n).Fiber ≃ g^* (weightOneLineBundle (n+1)).Fiber`.
  let L := weightOneLineBundle n
  let L' := weightOneLineBundle (n + 1)
  have hratio_mul : ∀ (a b c : Fin (n + 2)) {q : TauCeti.ComplexProjectiveSpace (n + 1)},
      q ∈ TauCeti.ComplexProjectiveSpace.affineOpen a →
      q ∈ TauCeti.ComplexProjectiveSpace.affineOpen b →
      TauCeti.ComplexProjectiveSpace.ratio a b q *
        TauCeti.ComplexProjectiveSpace.ratio b c q =
        TauCeti.ComplexProjectiveSpace.ratio a c q := by
    intro a b c q ha hb
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (n + 1) q
    have ha' : v.val a ≠ 0 := by simpa using ha
    have hb' : v.val b ≠ 0 := by simpa using hb
    simp only [TauCeti.ComplexProjectiveSpace.ratio_mk]
    field_simp
  let e_fib : ∀ p : TauCeti.ComplexProjectiveSpace n,
      L.Fiber p ≃L[ℂ] ((gMap : _ → _) *ᵖ L'.Fiber) p := fun p =>
    let i := L.indexAt p
    let j := L'.indexAt (g p)
    let c : ℂ := TauCeti.ComplexProjectiveSpace.ratio j i.castSucc (g p)
    let cinv : ℂ := TauCeti.ComplexProjectiveSpace.ratio i.castSucc j (g p)
    have hi : g p ∈ TauCeti.ComplexProjectiveSpace.affineOpen i.castSucc := hmem i (L.mem_baseSet_at p)
    have hj : g p ∈ TauCeti.ComplexProjectiveSpace.affineOpen j := L'.mem_baseSet_at (g p)
    have hmul1 : cinv * c = 1 := by
      simpa [c, cinv, TauCeti.ComplexProjectiveSpace.ratio_self_eq_one i.castSucc hi] using
        hratio_mul i.castSucc j i.castSucc hi hj
    have hmul2 : c * cinv = 1 := by
      simpa [c, cinv, TauCeti.ComplexProjectiveSpace.ratio_self_eq_one j hj] using
        hratio_mul j i.castSucc j hj hi
    { toFun := fun (v : ℂ) => (c * v : ℂ)
      invFun := fun (w : ℂ) => (cinv * w : ℂ)
      map_add' := fun (x y : ℂ) => mul_add c x y
      map_smul' := fun (r x : ℂ) => show c * (r * x) = r * (c * x) by ring
      left_inv := fun (v : ℂ) => show cinv * (c * v) = v by rw [← mul_assoc, hmul1, one_mul]
      right_inv := fun (w : ℂ) => show c * (cinv * w) = w by rw [← mul_assoc, hmul2, one_mul]
      continuous_toFun := continuous_const.mul (continuous_id : Continuous (fun v : ℂ => v))
      continuous_invFun := continuous_const.mul (continuous_id : Continuous (fun w : ℂ => w)) }
  have hratio_smooth : ∀ (a b : Fin (n + 2)),
      ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, ℂ) ω
        (TauCeti.ComplexProjectiveSpace.ratio a b)
        (TauCeti.ComplexProjectiveSpace.affineOpen a) := by
    intro a b
    have hcoord : ContDiff ℂ ω
        (fun z : Fin (n + 1) → ℂ => Fin.insertNth (α := fun _ => ℂ) a 1 z b) := by
      induction b using a.succAboveCases with
      | x => simpa using (contDiff_const : ContDiff ℂ ω (fun _ : Fin (n + 1) → ℂ => (1 : ℂ)))
      | p j => simpa using (contDiff_apply ℂ (fun _ : Fin (n + 1) => ℂ) j :
          ContDiff ℂ ω (fun z : Fin (n + 1) → ℂ => z j))
    refine (hcoord.contMDiff.comp_contMDiffOn
      (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart a ω)).congr fun q hq => ?_
    exact (TauCeti.ComplexProjectiveSpace.insertNth_affineChart a hq b).symm
  have hΦinv : ContMDiff ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) ω
      (fun q : Bundle.TotalSpace ℂ ((gMap : _ → _) *ᵖ L'.Fiber) =>
        (⟨q.proj, (e_fib q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ L.Fiber)) := by
    intro q₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    have hid := (Bundle.contMDiffAt_totalSpace_iff
      (IB := 𝓘(ℂ, Fin n → ℂ)) (IM := (𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ))
      (n := ω) (f := id) (x₀ := q₀)).mp contMDiffAt_id
    refine ⟨hid.1, ?_⟩
    let i₀ := L.indexAt q₀.proj
    let j₀ := L'.indexAt (g q₀.proj)
    have hi₀ : q₀.proj ∈ TauCeti.ComplexProjectiveSpace.affineOpen i₀ := L.mem_baseSet_at q₀.proj
    have hj₀ : g q₀.proj ∈ TauCeti.ComplexProjectiveSpace.affineOpen j₀ := L'.mem_baseSet_at (g q₀.proj)
    have hratio_at : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun q : Bundle.TotalSpace ℂ ((gMap : _ → _) *ᵖ L'.Fiber) =>
          TauCeti.ComplexProjectiveSpace.ratio i₀.castSucc j₀ (g q.proj)) q₀ :=
      (((hratio_smooth i₀.castSucc j₀).contMDiffAt
        ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i₀.castSucc).mem_nhds (hmem i₀ hi₀))).comp
          q₀.proj (hg_smooth q₀.proj)).comp q₀ hid.1
    have hmul_at : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun q : Bundle.TotalSpace ℂ ((gMap : _ → _) *ᵖ L'.Fiber) =>
          TauCeti.ComplexProjectiveSpace.ratio i₀.castSucc j₀ (g q.proj) *
            (trivializationAt ℂ ((gMap : _ → _) *ᵖ L'.Fiber) q₀.proj q).2) q₀ :=
      hratio_at.mul hid.2
    refine hmul_at.congr_of_eventuallyEq ?_
    let U : Set (Bundle.TotalSpace ℂ ((gMap : _ → _) *ᵖ L'.Fiber)) :=
      (Bundle.TotalSpace.proj ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i₀) ∩
        (Bundle.TotalSpace.proj ⁻¹' (g ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen j₀))
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, ?_, ?_⟩
    · refine ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i₀).preimage
        (FiberBundle.continuous_proj ℂ ((gMap : _ → _) *ᵖ L'.Fiber)) |>.inter
        (((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen j₀).preimage g.continuous).preimage
          (FiberBundle.continuous_proj ℂ ((gMap : _ → _) *ᵖ L'.Fiber)))).mem_nhds ⟨hi₀, hj₀⟩
    · intro q ⟨hqi₀, hqj₀⟩
      have hqi : g q.proj ∈ TauCeti.ComplexProjectiveSpace.affineOpen (L.indexAt q.proj).castSucc :=
        hmem (L.indexAt q.proj) (L.mem_baseSet_at q.proj)
      let w : ℂ := q.snd
      change L.coordChange (L.indexAt q.proj) i₀ q.proj ((e_fib q.proj).symm q.snd) =
        TauCeti.ComplexProjectiveSpace.ratio i₀.castSucc j₀ (g q.proj) *
          L'.coordChange (L'.indexAt (g q.proj)) j₀ (g q.proj) q.snd
      change TauCeti.ComplexProjectiveSpace.ratio i₀ (L.indexAt q.proj) q.proj *
          (TauCeti.ComplexProjectiveSpace.ratio (L.indexAt q.proj).castSucc (L'.indexAt (g q.proj)) (g q.proj) * w) =
        TauCeti.ComplexProjectiveSpace.ratio i₀.castSucc j₀ (g q.proj) *
          (TauCeti.ComplexProjectiveSpace.ratio j₀ (L'.indexAt (g q.proj)) (g q.proj) * w)
      rw [← hratio_cast i₀ (L.indexAt q.proj) q.proj, ← mul_assoc, ← mul_assoc,
        hratio_mul i₀.castSucc (L.indexAt q.proj).castSucc (L'.indexAt (g q.proj)) (hmem i₀ hqi₀) hqi,
        hratio_mul i₀.castSucc j₀ (L'.indexAt (g q.proj)) (hmem i₀ hqi₀) hqj₀]
  have hc1_int :
      integralFirstChernClass n (TauCeti.ComplexProjectiveSpace n) L.Fiber =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 gTop
          (integralFirstChernClass (n + 1) (TauCeti.ComplexProjectiveSpace (n + 1)) L'.Fiber) :=
    (integralFirstChernClass_of_bundleEquiv n (TauCeti.ComplexProjectiveSpace n)
      L.Fiber ((gMap : _ → _) *ᵖ L'.Fiber) e_fib hΦinv).trans
      (integralFirstChernClass_pullback n (n + 1)
        (TauCeti.ComplexProjectiveSpace n) (TauCeti.ComplexProjectiveSpace (n + 1)) gMap L'.Fiber)
  -- Push forward through `complexIntegralClass`.
  rw [weightOneChernClass_def n, weightOneChernClass_def (n + 1), hc1_int]
  have hqnat := integralCoefficientMap_cochainModelComparison_natural 2 gTop
    (integralFirstChernClass (n + 1) (TauCeti.ComplexProjectiveSpace (n + 1)) L'.Fiber)
  have hjnat := congrArg (fun φ => φ.hom ((integralCoefficientMap
    (TopCat.of (TauCeti.ComplexProjectiveSpace (n + 1))) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace (n + 1))) 2).hom
        (integralFirstChernClass (n + 1) (TauCeti.ComplexProjectiveSpace (n + 1)) L'.Fiber))))
    ((rationalToComplex_pullback_cup_unit gTop).1 2)
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    gTop 2).hom (complexIntegralClass _ 2 _) = complexIntegralClass _ 2 _
  unfold complexIntegralClass
  dsimp only at hqnat hjnat ⊢
  rw [hqnat]
  have hrat_eq : ∀ (T : TopCat.{0}),
      (rationalToComplexBettiCoefficients T).val.2.1 2 =
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 2 :=
    fun T => (rationalToComplexBettiCoefficients T).property.2.1 2
  rw [hrat_eq, hrat_eq]
  exact hjnat.symm

end HodgeAtoms
