module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Bundle
open scoped Topology

set_option quotPrecheck false

/-- The Euler class of the chosen complex-orientation Thom class of the
stage-two Borel associated bundle of the trivial weight-one line bundle is the
pullback along the finite model projective projection of the corresponding
Euler class on `CP^2`. -/
@[blueprint "borel_trivial_weight_one_euler_pullback"]
theorem borelTrivialWeightOneEuler_eq_pullback
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (hρ_one : ∀ (y : Y) (v : ℂ),
      (⟨(1 : ℂˣ) • y, (((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
      (⟨(s * t) • y, (((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) =
        ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
          (((t : ℂ) • ContinuousLinearMap.id ℂ ℂ) v)⟩)
    (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
      (⟨q.1 • q.2.1, ((q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ) q.2.2⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)))) :
    Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (borelAssociatedLineBundle Y (fun _ : Y => ℂ)
              (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
              hρ_one hρ_mul hρ_cont 2)).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique
            (borelAssociatedLineBundle Y (fun _ : Y => ℂ)
              (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
              hρ_one hρ_mul hρ_cont 2)).exists) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        (Complex.finrank_real_complex ▸
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (weightOneLineBundle 2)).Fiber
            (Module.finrank ℝ ℂ)).hom
            (Classical.choose (complexCoeffOrientationThomClass_exists_unique
              (weightOneLineBundle 2)).exists)) := by
  set ρ : ∀ (t : ℂˣ) (y : Y), (fun _ : Y => ℂ) y →L[ℂ] (fun _ : Y => ℂ) (t • y) :=
    fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ with hρdef
  set Z := borelAssociatedLineBundle Y (fun _ : Y => ℂ) ρ hρ_one hρ_mul hρ_cont 2 with hZdef
  set Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z with hZrdef
  set Wr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
    (weightOneLineBundle 2) with hWrdef
  set πproj := finiteModelProjectiveProjection Y 2 with hπdef
  letI : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) :=
    SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin 3 → ℂ))
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y) := Prod.mulAction
  letI : Setoid (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y) :=
    MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y)
  have hout : ∀ q : borelApproximation Y 2, Quotient.mk' (Quotient.out q) = q :=
    fun q => Quotient.out_eq q
  let uAt : Fin 3 → ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) → ℂˣ := fun i e =>
    if h : e.val i ≠ 0 then Units.mk0 (e.val i) h else 1
  have hex : ∀ q : borelApproximation Y 2, ∃ i, (Quotient.out q).1.val i ≠ 0 := by
    intro q
    by_contra h
    push Not at h
    exact (Quotient.out q).1.property (funext h)
  have hε : ∀ q : borelApproximation Y 2, (Quotient.out q).1.val (Z.indexAt q).1 ≠ 0 := by
    intro q
    have hidx : (Z.indexAt q).1 =
        Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0) := rfl
    rw [hidx]
    exact Classical.epsilon_spec (hex q)
  have hbase : ∀ (a : Fin 3 × Y) (p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y),
      Quotient.mk' p ∈ Z.baseSet a →
        p.1.val a.1 ≠ 0 ∧ (uAt a.1 p.1)⁻¹ • p.2 ∈
          (trivializationAt ℂ (fun _ : Y => ℂ) a.2).baseSet := by
    intro a p h
    exact h
  have hcoordZ : ∀ (a b : Fin 3 × Y) (p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y)
      (v : ℂ), p.1.val a.1 ≠ 0 → p.1.val b.1 ≠ 0 →
      Z.coordChange a b (Quotient.mk' p) v = (p.1.val a.1 / p.1.val b.1) * v := by
    intro a b p v ha hb
    change ((if p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0 then
        ((trivializationAt ℂ (fun _ : Y => ℂ) b.2).continuousLinearMapAt ℂ
            ((((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1) *
                (if h : p.1.val b.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹) •
              ((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2))) ∘L
          ρ (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1) *
                (if h : p.1.val b.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹))
            (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2)) ∘L
          (trivializationAt ℂ (fun _ : Y => ℂ) a.2).symmL ℂ
            (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2)))
      else 0)) v = _
    rw [dite_eq_left ha, dite_eq_left hb, if_pos ⟨ha, hb⟩]
    simp [hρdef, div_eq_mul_inv, mul_assoc]
  have hπmk : ∀ (e : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ))) (y : Y),
      πproj (TauCeti.BalancedProduct.mk ℂˣ e y) =
        TauCeti.ComplexProjectiveSpace.mk 2
          (TauCeti.normalizeToSphere
            (fun p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y => WithLp.toLp 2 p.1.val)
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
              (continuous_subtype_val.comp continuous_fst))
            (fun p h => p.1.property (congrArg WithLp.ofLp h)) (e, y)) :=
    fun e y => rfl
  have hπratio : ∀ (p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y) (k j : Fin 3),
      TauCeti.ComplexProjectiveSpace.ratio k j (πproj (Quotient.mk' p)) =
        p.1.val j / p.1.val k := by
    intro p k j
    have hne : WithLp.toLp 2 p.1.val ≠ (0 : EuclideanSpace ℂ (Fin 3)) :=
      fun h => p.1.property (congrArg WithLp.ofLp h)
    show TauCeti.ComplexProjectiveSpace.ratio k j
      (πproj (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2)) = _
    rw [hπmk, TauCeti.ComplexProjectiveSpace.ratio_mk, TauCeti.coe_normalizeToSphere_apply]
    simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul]
    exact mul_div_mul_left _ _
      (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hne))
  have hπmem : ∀ (a : Fin 3 × Y) (q : borelApproximation Y 2), q ∈ Z.baseSet a →
      πproj q ∈ (weightOneLineBundle 2).baseSet a.1 := by
    intro a q hq
    have ha : (Quotient.out q).1.val a.1 ≠ 0 := by
      have hmem : Quotient.mk' (Quotient.out q) ∈ Z.baseSet a := by
        rwa [hout]
      exact (hbase a _ hmem).1
    rw [weightOneLineBundle_baseSet, TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff]
    have hr := hπratio (Quotient.out q) a.1 a.1
    rw [hout] at hr
    rw [hr, div_self ha]
    exact one_ne_zero
  have hπmemIdx : ∀ q : borelApproximation Y 2,
      πproj q ∈ (weightOneLineBundle 2).baseSet (Z.indexAt q).1 := by
    intro q
    rw [weightOneLineBundle_baseSet, TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff]
    have hr := hπratio (Quotient.out q) (Z.indexAt q).1 (Z.indexAt q).1
    rw [hout] at hr
    rw [hr, div_self (hε q)]
    exact one_ne_zero
  -- The bundle map over πproj, identity in normalized frames.
  let Φ : TotalSpace ℂ Z.Fiber → TotalSpace ℂ (weightOneLineBundle 2).Fiber := fun x =>
    ((weightOneLineBundle 2).localTriv (Z.indexAt x.proj).1).toOpenPartialHomeomorph.symm
      (πproj x.proj, x.snd)
  have hΦval : ∀ x : TotalSpace ℂ Z.Fiber,
      ((weightOneLineBundle 2).localTriv (Z.indexAt x.proj).1) (Φ x) =
        (πproj x.proj, x.snd) :=
    fun x => Bundle.Trivialization.apply_symm_apply' _ (hπmemIdx x.proj)
  have hΦproj : ∀ x : TotalSpace ℂ Z.Fiber, (Φ x).proj = πproj x.proj := by
    intro x
    have h := congrArg Prod.fst (hΦval x)
    rwa [VectorBundleCore.localTriv_apply] at h
  have hΦchart : ∀ (a : Fin 3 × Y) (x : TotalSpace ℂ Z.Fiber), x.proj ∈ Z.baseSet a →
      (((weightOneLineBundle 2).localTriv a.1) (Φ x)).2 = ((Z.localTriv a) x).2 := by
    intro a x hx
    set q := x.proj with hqdef
    set v : ℂ := x.snd with hvdef
    have ha : (Quotient.out q).1.val a.1 ≠ 0 := by
      have hmem : Quotient.mk' (Quotient.out q) ∈ Z.baseSet a := by
        rwa [hout]
      exact (hbase a _ hmem).1
    have hRHS : ((Z.localTriv a) x).2 =
        ((Quotient.out q).1.val (Z.indexAt q).1 / (Quotient.out q).1.val a.1) * v := by
      have h1 : ((Z.localTriv a) x).2 = Z.coordChange (Z.indexAt q) a q x.snd :=
        congrArg Prod.snd (VectorBundleCore.localTriv_apply Z x)
      rw [h1]
      have hc := hcoordZ (Z.indexAt q) a (Quotient.out q) x.snd (hε q) ha
      rw [hout] at hc
      exact hc
    have hLHS1 : (((weightOneLineBundle 2).localTriv a.1) (Φ x)).2 =
        ((weightOneLineBundle 2).coordChange (Z.indexAt q).1 a.1 (πproj q)) x.snd := by
      have h1 : ((weightOneLineBundle 2).coordChange
            ((weightOneLineBundle 2).indexAt (πproj q)) (Z.indexAt q).1 (πproj q))
            ((Φ x).snd) = x.snd := by
        have h2 := congrArg Prod.snd (hΦval x)
        rwa [VectorBundleCore.localTriv_apply, hΦproj] at h2
      have hcomp := (weightOneLineBundle 2).coordChange_comp
        ((weightOneLineBundle 2).indexAt (πproj q)) (Z.indexAt q).1 a.1 (πproj q)
        ⟨⟨(weightOneLineBundle 2).mem_baseSet_at (πproj q), hπmemIdx q⟩, hπmem a q hx⟩ ((Φ x).snd)
      rw [h1] at hcomp
      have h3 : (((weightOneLineBundle 2).localTriv a.1) (Φ x)).2 =
          ((weightOneLineBundle 2).coordChange
            ((weightOneLineBundle 2).indexAt (πproj q)) a.1 (πproj q)) ((Φ x).snd) := by
        have h4 := congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := a.1)
          (weightOneLineBundle 2) (Φ x))
        rwa [hΦproj] at h4
      rw [h3, ← hcomp]
    have hLHS : (((weightOneLineBundle 2).localTriv a.1) (Φ x)).2 =
        ((Quotient.out q).1.val (Z.indexAt q).1 / (Quotient.out q).1.val a.1) * v := by
      have hr := hπratio (Quotient.out q) a.1 (Z.indexAt q).1
      rw [hout] at hr
      rw [hLHS1, weightOneLineBundle_coordChange]
      simp only [hr, hvdef]
      exact ContinuousLinearMap.smul_apply _ _ _
    rw [hLHS, hRHS]
  have hagree : ∀ (a : Fin 3 × Y) (x : TotalSpace ℂ Z.Fiber), x.proj ∈ Z.baseSet a →
      Φ x = ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm
        (πproj x.proj, ((Z.localTriv a) x).2) := by
    intro a x hx
    have hπx : πproj x.proj ∈ (weightOneLineBundle 2).baseSet a.1 := hπmem a x.proj hx
    have hmemΦ : Φ x ∈ ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.source := by
      rw [Bundle.Trivialization.mem_source, hΦproj]
      exact hπx
    have hmemΨ : ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm
        (πproj x.proj, ((Z.localTriv a) x).2) ∈
        ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.source := by
      simpa using hπx
    apply ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.injOn hmemΦ hmemΨ
    have e1 : ((weightOneLineBundle 2).localTriv a.1) (Φ x) =
        (πproj x.proj, ((Z.localTriv a) x).2) :=
      Prod.ext_iff.2 ⟨by rw [VectorBundleCore.localTriv_apply, hΦproj], hΦchart a x hx⟩
    have e2 : ((weightOneLineBundle 2).localTriv a.1)
        (((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm
          (πproj x.proj, ((Z.localTriv a) x).2)) =
        (πproj x.proj, ((Z.localTriv a) x).2) :=
      Bundle.Trivialization.apply_symm_apply' _
        (by rw [← VectorBundleCore.baseSet_at]; exact hπx)
    exact e1.trans e2.symm
  have hΨcont : ∀ (a : Fin 3 × Y) (x₀ : TotalSpace ℂ Z.Fiber), x₀.proj ∈ Z.baseSet a →
      ContinuousAt (fun x : TotalSpace ℂ Z.Fiber =>
        ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm
          (πproj x.proj, ((Z.localTriv a) x).2)) x₀ := by
    intro a x₀ hx₀
    have hx₀src : x₀ ∈ (Z.localTriv a).source := by
      rw [Bundle.Trivialization.mem_source, ← VectorBundleCore.baseSet_at]
      exact hx₀
    have hψ : ContinuousAt (fun x : TotalSpace ℂ Z.Fiber =>
        (πproj x.proj, ((Z.localTriv a) x).2)) x₀ :=
      ((πproj.continuous.comp (FiberBundle.continuous_proj ℂ Z.Fiber)).continuousAt).prodMk
        (continuous_snd.continuousAt.comp
          ((Z.localTriv a).continuousOn.continuousAt
            ((Z.localTriv a).open_source.mem_nhds hx₀src)))
    have hpt : (πproj x₀.proj, ((Z.localTriv a) x₀).2) ∈
        ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm.source := by
      simpa using hπmem a x₀.proj hx₀
    have hsymm : ContinuousAt
        ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm
        (πproj x₀.proj, ((Z.localTriv a) x₀).2) :=
      ((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.continuousOn_symm.continuousAt
        (((weightOneLineBundle 2).localTriv a.1).toOpenPartialHomeomorph.symm.open_source.mem_nhds
          hpt)
    exact ContinuousAt.comp (f := fun x : TotalSpace ℂ Z.Fiber =>
      (πproj x.proj, ((Z.localTriv a) x).2)) hsymm hψ
  have hΦcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hx₀ : x₀.proj ∈ Z.baseSet (Z.indexAt x₀.proj) := Z.mem_baseSet_at _
    refine ContinuousAt.congr_of_eventuallyEq (hΨcont _ x₀ hx₀) ?_
    have hnhd : ∀ᶠ x in 𝓝 x₀, x.proj ∈ Z.baseSet (Z.indexAt x₀.proj) :=
      (FiberBundle.continuous_proj ℂ Z.Fiber).continuousAt.eventually
        ((Z.isOpen_baseSet _).mem_nhds hx₀)
    filter_upwards [hnhd] with x hx using hagree _ x hx
  have hΦsnd : ∀ x : TotalSpace ℂ Z.Fiber, x.snd ≠ 0 → (Φ x).snd ≠ 0 := by
    intro x hx h0
    have h1 := hΦchart (Z.indexAt x.proj) x (Z.mem_baseSet_at _)
    have h2 : ((Z.localTriv (Z.indexAt x.proj)) x).2 = x.snd := by
      have h3 : ((Z.localTriv (Z.indexAt x.proj)) x).2 =
          Z.coordChange (Z.indexAt x.proj) (Z.indexAt x.proj) x.proj x.snd :=
        congrArg Prod.snd (VectorBundleCore.localTriv_apply Z x)
      rw [h3]
      exact Z.coordChange_self _ _ (Z.mem_baseSet_at _) _
    rw [h2] at h1
    have h3 : (((weightOneLineBundle 2).localTriv (Z.indexAt x.proj).1) (Φ x)).2 = 0 := by
      have h4 := congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := (Z.indexAt x.proj).1)
        (weightOneLineBundle 2) (Φ x))
      rw [h4, h0]
      exact map_zero _
    exact hx (h1.symm.trans h3)
  have hΦzero : ∀ q : borelApproximation Y 2,
      Φ (TotalSpace.mk' ℂ q (0 : Z.Fiber q)) =
        TotalSpace.mk' ℂ (πproj q) (0 : (weightOneLineBundle 2).Fiber (πproj q)) := by
    intro q
    rw [hagree (Z.indexAt q) (TotalSpace.mk' ℂ q (0 : Z.Fiber q)) (Z.mem_baseSet_at q)]
    have hcoord0 : ((Z.localTriv (Z.indexAt q)) (TotalSpace.mk' ℂ q (0 : Z.Fiber q))).2 = 0 := by
      have h3 : ((Z.localTriv (Z.indexAt q)) (TotalSpace.mk' ℂ q (0 : Z.Fiber q))).2 =
          Z.coordChange (Z.indexAt q) (Z.indexAt q) q (0 : ℂ) :=
        congrArg Prod.snd (VectorBundleCore.localTriv_apply Z _)
      rw [h3]
      exact Z.coordChange_self _ _ (Z.mem_baseSet_at _) _
    rw [hcoord0]
    apply ((weightOneLineBundle 2).localTriv (Z.indexAt q).1).toOpenPartialHomeomorph.injOn
    · simpa using hπmemIdx q
    · rw [Bundle.Trivialization.mem_source]
      exact hπmemIdx q
    · have hloc : ((weightOneLineBundle 2).localTriv (Z.indexAt q).1)
          (TotalSpace.mk' ℂ (πproj q) (0 : (weightOneLineBundle 2).Fiber (πproj q))) =
          (πproj q, 0) := by
        rw [VectorBundleCore.localTriv_apply]
        apply Prod.ext
        · rfl
        · exact map_zero _
      exact (Bundle.Trivialization.apply_symm_apply' _
        (by rw [← VectorBundleCore.baseSet_at]; exact hπmemIdx q)).trans hloc.symm
  set φ : TauCeti.thomPair ℂ Zr.Fiber ⟶ TauCeti.thomPair ℂ Wr.Fiber :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨Φ, hΦcont⟩) (by
      intro x hx
      have hx' : x.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.1 hx
      exact TauCeti.mem_zeroSectionCompl.2 (hΦsnd x hx')) with hφdef
  have hzero : TauCeti.zeroSectionHom ℂ Zr.Fiber ≫ TopPair.Hom.fst φ =
      TopCat.ofHom πproj ≫ TauCeti.zeroSectionHom ℂ Wr.Fiber := by
    apply TopCat.ext
    intro q
    have step1 : (ConcreteCategory.hom (TopPair.Hom.fst φ))
        ((ConcreteCategory.hom (TauCeti.zeroSectionHom ℂ Zr.Fiber)) q) =
        Φ (TauCeti.zeroSectionHom ℂ Zr.Fiber q) :=
      TopPair.ofSubsetMap_fst_apply _ _ _
    have step2 : (ConcreteCategory.hom (TauCeti.zeroSectionHom ℂ Zr.Fiber)) q =
        TotalSpace.mk' ℂ q (0 : Z.Fiber q) :=
      TauCeti.zeroSectionHom_apply ℂ Zr.Fiber q
    have step3 : (ConcreteCategory.hom (TauCeti.zeroSectionHom ℂ Wr.Fiber))
        ((ConcreteCategory.hom (TopCat.ofHom πproj)) q) =
        TotalSpace.mk' ℂ (πproj q) (0 : (weightOneLineBundle 2).Fiber (πproj q)) :=
      TauCeti.zeroSectionHom_apply ℂ Wr.Fiber _
    simp only [CategoryTheory.CategoryStruct.comp_apply, TopCat.comp_app]
    rw [step1, step2, step3]
    exact hΦzero q
  -- Fibrewise linear equivalence induced by Φ.
  let eΦ : ∀ q : borelApproximation Y 2, Z.Fiber q ≃L[ℂ] (weightOneLineBundle 2).Fiber (πproj q) :=
    fun q => ((Z.localTriv (Z.indexAt q)).continuousLinearEquivAt ℂ q
        (Z.mem_baseSet_at q)).trans
      (((weightOneLineBundle 2).localTriv (Z.indexAt q).1).continuousLinearEquivAt ℂ
        (πproj q) (hπmemIdx q)).symm
  let eΦpair : ∀ q : borelApproximation Y 2,
      TopPair.ofSubset ({0}ᶜ : Set (Z.Fiber q)) ⟶
        TopPair.ofSubset ({0}ᶜ : Set (Wr.Fiber (πproj q))) :=
    fun q => TopPair.ofSubsetMap (TopCat.ofHom ⟨fun v => eΦ q v, (eΦ q).continuous⟩)
      (fun v hv => by
        have hv0 : v ≠ 0 := hv
        exact (ContinuousLinearEquiv.map_eq_zero_iff (eΦ q)).not.mpr hv0)
  have heqpair : ∀ q : borelApproximation Y 2, eΦpair q = (eΦ q).complZeroPairIso.hom := by
    intro q
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro v
    have hL : (ConcreteCategory.hom (TopPair.Hom.fst (eΦpair q))) v = eΦ q v :=
      TopPair.ofSubsetMap_fst_apply _ _ _
    have hR : (ConcreteCategory.hom (TopPair.Hom.fst ((eΦ q).complZeroPairIso.hom))) v = eΦ q v :=
      ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply _ _
    exact hL.trans hR.symm
  have hΦfiber : ∀ (q : borelApproximation Y 2) (v : Z.Fiber q),
      Φ (TotalSpace.mk' ℂ q v) = TotalSpace.mk' ℂ (πproj q) (eΦ q v) := by
    intro q v
    apply ((weightOneLineBundle 2).localTriv (Z.indexAt q).1).toOpenPartialHomeomorph.injOn
    · exact hπmemIdx q
    · exact hπmemIdx q
    · have e1 : ((weightOneLineBundle 2).localTriv (Z.indexAt q).1)
          (Φ (TotalSpace.mk' ℂ q v)) = (πproj q, v) := hΦval (TotalSpace.mk' ℂ q v)
      have hv : ((Z.localTriv (Z.indexAt q)).continuousLinearEquivAt ℂ q
          (Z.mem_baseSet_at q)) v = v := by
        have h2 := congrFun (Bundle.Trivialization.continuousLinearEquivAt_apply ℂ
          (Z.localTriv (Z.indexAt q)) q (Z.mem_baseSet_at q)) v
        rw [h2]
        have h3 : ((Z.localTriv (Z.indexAt q)) (TotalSpace.mk' ℂ q v)).2 =
            Z.coordChange (Z.indexAt q) (Z.indexAt q) q v :=
          congrArg Prod.snd (VectorBundleCore.localTriv_apply Z _)
        rw [h3]
        exact Z.coordChange_self _ _ (Z.mem_baseSet_at q) _
      have hcc : (((weightOneLineBundle 2).localTriv (Z.indexAt q).1)
          (TotalSpace.mk' ℂ (πproj q) (eΦ q v))).2 = v := by
        have h := congrFun (Bundle.Trivialization.continuousLinearEquivAt_apply ℂ
          ((weightOneLineBundle 2).localTriv (Z.indexAt q).1) (πproj q) (hπmemIdx q)) (eΦ q v)
        rw [← h]
        show ((weightOneLineBundle 2).localTriv (Z.indexAt q).1).continuousLinearEquivAt ℂ
            (πproj q) (hπmemIdx q)
            ((((Z.localTriv (Z.indexAt q)).continuousLinearEquivAt ℂ q
                (Z.mem_baseSet_at q)).trans
              (((weightOneLineBundle 2).localTriv (Z.indexAt q).1).continuousLinearEquivAt ℂ
                (πproj q) (hπmemIdx q)).symm) v) = v
        simp only [ContinuousLinearEquiv.trans_apply, hv]
        exact ContinuousLinearEquiv.apply_symm_apply _ _
      have e2 : ((weightOneLineBundle 2).localTriv (Z.indexAt q).1)
          (TotalSpace.mk' ℂ (πproj q) (eΦ q v)) = (πproj q, v) :=
        Prod.ext_iff.2 ⟨by rw [VectorBundleCore.localTriv_apply], hcc⟩
      exact e1.trans e2.symm
  have hfact : ∀ q : borelApproximation Y 2,
      TauCeti.fiberThomPairMap ℂ Zr.Fiber q ≫ φ =
        eΦpair q ≫ TauCeti.fiberThomPairMap ℂ Wr.Fiber (πproj q) := by
    intro q
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro v
    have stepL : (ConcreteCategory.hom
        (TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ Zr.Fiber q ≫ φ))) v =
        Φ (TotalSpace.mk' ℂ q v) := by
      have h1 : TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ Zr.Fiber q ≫ φ) =
          TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ Zr.Fiber q) ≫ TopPair.Hom.fst φ :=
        TopPair.Hom.fst_comp _ _
      have h2 : ∀ x, (ConcreteCategory.hom (TopPair.Hom.fst φ)) x = Φ x :=
        fun x => TopPair.ofSubsetMap_fst_apply _ _ _
      simp only [h1, CategoryTheory.ConcreteCategory.comp_apply, h2,
        TauCeti.fiberThomPairMap_fst_apply, TopCat.ofHom_apply]
      exact congrArg Φ (TauCeti.fiberThomPairMap_fst_apply ℂ Zr.Fiber q v)
    have stepR : (ConcreteCategory.hom
        (TopPair.Hom.fst (eΦpair q ≫
          TauCeti.fiberThomPairMap ℂ Wr.Fiber (πproj q)))) v =
        TotalSpace.mk' ℂ (πproj q) (eΦ q v) := by
      have h1 : TopPair.Hom.fst (eΦpair q ≫
            TauCeti.fiberThomPairMap ℂ Wr.Fiber (πproj q)) =
          TopPair.Hom.fst (eΦpair q) ≫
            TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ Wr.Fiber (πproj q)) :=
        TopPair.Hom.fst_comp _ _
      have h2 : ∀ x, (ConcreteCategory.hom (TopPair.Hom.fst (eΦpair q))) x = eΦ q x :=
        fun x => TopPair.ofSubsetMap_fst_apply _ _ _
      rw [h1]
      exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).trans
        ((congrArg _ (h2 v)).trans
          (TauCeti.fiberThomPairMap_fst_apply ℂ Wr.Fiber (πproj q) (eΦ q v)))
    exact stepL.trans ((hΦfiber q v).trans stepR.symm)
  set uZ := Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists with huZdef
  set uW := Classical.choose
    (complexCoeffOrientationThomClass_exists_unique (weightOneLineBundle 2)).exists with huWdef
  have hZspec := (complexCoeffOrientationThomClass_exists_unique Z).exists.choose_spec
  have hWspec :=
    (complexCoeffOrientationThomClass_exists_unique (weightOneLineBundle 2)).exists.choose_spec
  have hrestrict : ∀ q : borelApproximation Y 2,
      TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ Zr.Fiber q)
          (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap φ (Module.finrank ℝ ℂ) uW) =
        TopPair.singularCohomologyMap (eΦpair q) (Module.finrank ℝ ℂ)
          (TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ Wr.Fiber (πproj q))
            (Module.finrank ℝ ℂ) uW) := by
    intro q
    simp only [← TopPair.singularCohomologyMap_comp_apply, hfact q]
    exact TopPair.singularCohomologyMap_comp_apply _ _ _ _
  have hφu : TopPair.singularCohomologyMap φ (Module.finrank ℝ ℂ) uW = uZ := by
    apply (complexCoeffOrientationThomClass_exists_unique Z).unique _ hZspec
    refine ⟨?_, fun a q hq => ?_⟩
    · apply TauCeti.isThomClass_iff.2
      refine ⟨inferInstance, fun q => ?_⟩
      rw [hrestrict q, heqpair q]
      let L := ((TopPair.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ)).mapIso (eΦ q).complZeroPairIso.op).toLinearEquiv
      exact L.span_singleton_apply_eq_top_iff.2 ((TauCeti.isThomClass_iff.1 hWspec.1).2 (πproj q))
    · rw [hrestrict q, (And.right hWspec) a.1 (πproj q) (hπmem a q hq)]
      erw [← TopPair.singularCohomologyMap_comp_apply]
      refine congrArg₂ (fun f x => TopPair.singularCohomologyMap f (Module.finrank ℝ ℂ) x) ?_ rfl
      apply TopPair.hom_ext_of_fst
      apply TopCat.ext
      intro v
      have hv := hΦchart a (TotalSpace.mk' ℂ q v) hq
      rw [hΦfiber q v] at hv
      have hWapply : ∀ w, ((Wr.localTriv a.1).continuousLinearEquivAt ℝ (πproj q)
            (hπmem a q hq)) w =
          (((weightOneLineBundle 2).localTriv a.1) ⟨πproj q, w⟩).2 := by
        intro w
        have h := congrFun (Bundle.Trivialization.continuousLinearEquivAt_apply ℝ
          (Wr.localTriv a.1) (πproj q) (hπmem a q hq)) w
        have e1 : ((Wr.localTriv a.1) ⟨πproj q, w⟩).2 =
            Wr.coordChange (Wr.indexAt (πproj q)) a.1 (πproj q) w :=
          congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := a.1) Wr _)
        have e2 : Wr.coordChange (Wr.indexAt (πproj q)) a.1 (πproj q) w =
            (weightOneLineBundle 2).coordChange
              ((weightOneLineBundle 2).indexAt (πproj q)) a.1 (πproj q) w := rfl
        have e3 : (((weightOneLineBundle 2).localTriv a.1) ⟨πproj q, w⟩).2 =
            (weightOneLineBundle 2).coordChange
              ((weightOneLineBundle 2).indexAt (πproj q)) a.1 (πproj q) w :=
          congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := a.1)
            (weightOneLineBundle 2) _)
        exact h.trans (e1.trans (e2.trans e3.symm))
      have hZapply : ∀ w, ((Zr.localTriv a).continuousLinearEquivAt ℝ q hq) w =
          ((Z.localTriv a) ⟨q, w⟩).2 := by
        intro w
        have h := congrFun (Bundle.Trivialization.continuousLinearEquivAt_apply ℝ
          (Zr.localTriv a) q hq) w
        have e1 : ((Zr.localTriv a) ⟨q, w⟩).2 =
            Zr.coordChange (Zr.indexAt q) a q w :=
          congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := a) Zr _)
        have e2 : Zr.coordChange (Zr.indexAt q) a q w =
            Z.coordChange (Z.indexAt q) a q w := rfl
        have e3 : ((Z.localTriv a) ⟨q, w⟩).2 =
            Z.coordChange (Z.indexAt q) a q w :=
          congrArg Prod.snd (VectorBundleCore.localTriv_apply (i := a) Z _)
        exact h.trans (e1.trans (e2.trans e3.symm))
      erw [TopPair.Hom.fst_comp, CategoryTheory.ConcreteCategory.comp_apply,
        show (ConcreteCategory.hom (TopPair.Hom.fst (eΦpair q))) v = eΦ q v from
          TopPair.ofSubsetMap_fst_apply _ _ _,
        TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
        TopCat.ofHom_apply, TopCat.ofHom_apply]
      show ((Wr.localTriv a.1).continuousLinearEquivAt ℝ (πproj q) (hπmem a q hq)) (eΦ q v) =
        ((Zr.localTriv a).continuousLinearEquivAt ℝ q hq) v
      exact (hWapply (eΦ q v)).trans (hv.trans (hZapply v).symm)
  have hnat := TauCeti.eulerClass_naturality (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) ℂ Wr.Fiber φ (TopCat.ofHom πproj) hzero (Module.finrank ℝ ℂ)
  have hkey : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Zr.Fiber
        (Module.finrank ℝ ℂ)).hom uZ =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom πproj) (Module.finrank ℝ ℂ)).hom
        ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Wr.Fiber
          (Module.finrank ℝ ℂ)).hom uW) := by
    have h := ConcreteCategory.congr_hom hnat uW
    have h2 : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Zr.Fiber
          (Module.finrank ℝ ℂ)).hom
          (TopPair.singularCohomologyMap φ (Module.finrank ℝ ℂ) uW) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom πproj) (Module.finrank ℝ ℂ)).hom
          ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Wr.Fiber
            (Module.finrank ℝ ℂ)).hom uW) := h
    rw [hφu] at h2
    exact h2
  have hgen : ∀ {m n : ℕ} (h : m = n)
      (x : (TopCat.of (borelApproximation Y n)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m)
      (y : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m),
      x = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y n)) m).hom y →
      h ▸ x = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y n)) n).hom (h ▸ y) := by
    intro m n h x y hxy
    subst h
    rw [hxy]
  exact hgen Complex.finrank_real_complex _ _ hkey

end HodgeAtoms
