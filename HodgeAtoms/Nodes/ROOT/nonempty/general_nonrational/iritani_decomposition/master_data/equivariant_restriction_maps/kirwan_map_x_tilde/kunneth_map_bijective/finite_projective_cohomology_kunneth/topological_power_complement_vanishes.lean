module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.Topology.Homotopy.Punctured.StarConvex

@[expose] public section

open Bundle Metric
open TauCeti.ComplexProjectiveSpace

namespace HodgeAtoms

/-- The complement of the zero section of the weight-one bundle has the homotopy
 type of the unit sphere in the homogeneous coordinate space. -/
theorem weightOneLineBundle_zeroSectionCompl_homotopySphere (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (↑(TauCeti.zeroSectionCompl ℂ (weightOneLineBundle n).Fiber))
      (↑(sphere (0 : Fin (n + 1) → ℂ) 1))) := by
  let Z := weightOneLineBundle n
  let E0 := TauCeti.zeroSectionCompl ℂ Z.Fiber
  have fiber_eq (b : TauCeti.ComplexProjectiveSpace n) : Z.Fiber b = ℂ := rfl
  have hcoord (a b : Fin (n + 1)) (p : TauCeti.ComplexProjectiveSpace n) (z : ℂ) :
      (Z.coordChange a b p) z = ratio b a p * z := by
    rw [weightOneLineBundle_coordChange]
    simp [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  -- A nonzero vector determines its line in complex projective space.
  let pOf (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : TauCeti.ComplexProjectiveSpace n :=
    (homeomorphProjectivization n).symm (Projectivization.mk' ℂ w)
  have hratio (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) (k i : Fin (n + 1)) :
      ratio k i (pOf w) = w.val i / w.val k := by
    unfold pOf
    rw [show Projectivization.mk' ℂ w = Projectivization.mk ℂ w.val w.property from rfl,
      homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul, ratio_mk]
    have hc : (↑‖WithLp.toLp 2 w.val‖)⁻¹ ≠ (0 : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero
        (norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero (p := 2)).not.mpr w.property)))
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  have hmem_affine (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) (k : Fin (n + 1)) :
      pOf w ∈ affineOpen k ↔ w.val k ≠ 0 := by
    rw [mem_affineOpen_iff, hratio w k k]
    by_cases hk : w.val k = 0
    · simp [hk]
    · simp [hk]
  have hcocycle (p : TauCeti.ComplexProjectiveSpace n) (i k t : Fin (n + 1))
      (hi : p ∈ affineOpen i) (hk : p ∈ affineOpen k) :
      ratio i t p * ratio k i p = ratio k t p := by
    obtain ⟨v, rfl⟩ := mk_surjective n p
    have hvi : v.val i ≠ 0 := by simpa [mk_mem_affineOpen_iff] using hi
    have hvk : v.val k ≠ 0 := by simpa [mk_mem_affineOpen_iff] using hk
    simp only [ratio_mk]
    field_simp
  have ratios_ext {p q : TauCeti.ComplexProjectiveSpace n} {k : Fin (n + 1)}
      (hp : p ∈ affineOpen k) (hq : q ∈ affineOpen k)
      (h : ∀ t, ratio k t p = ratio k t q) : p = q := by
    have hfun : (fun t : Fin n => ratio k (k.succAbove t) p) =
        fun t => ratio k (k.succAbove t) q := by
      ext t
      exact h _
    rw [← affineParam_ratio k hp, ← affineParam_ratio k hq, hfun]
  -- Chart `indexAt` reads the stored fibre vector as a complex number.
  let sndC (x : ↑E0) : ℂ := (Z.localTriv (Z.indexAt x.val.proj) x.val).2
  let toVecFun (x : ↑E0) : Fin (n + 1) → ℂ :=
    fun t => ratio (Z.indexAt x.val.proj) t x.val.proj / sndC x
  have hidxOpen (x : ↑E0) : x.val.proj ∈ affineOpen (Z.indexAt x.val.proj) := by
    rw [← weightOneLineBundle_baseSet]
    exact Z.mem_baseSet_at x.val.proj
  have hto_self (x : ↑E0) :
      toVecFun x (Z.indexAt x.val.proj) = 1 / sndC x := by
    simp [toVecFun, ratio_self_eq_one _ (hidxOpen x)]
  have hchart_coord (k : Fin (n + 1)) (x : ↑E0) :
      (Z.localTriv k x.val).2 =
        ratio k (Z.indexAt x.val.proj) x.val.proj * sndC x := by
    let z : ℂ := cast (fiber_eq x.val.proj) x.val.snd
    have hsame (a b : Fin (n + 1)) :
        (Z.coordChange a b x.val.proj) x.val.snd = (Z.coordChange a b x.val.proj) z := rfl
    have hL : (Z.localTriv k x.val).2 =
        (Z.coordChange (Z.indexAt x.val.proj) k x.val.proj) z :=
      (congrArg Prod.snd (VectorBundleCore.localTriv_apply (Z := Z) (i := k) (p := x.val))).trans
        (hsame (Z.indexAt x.val.proj) k)
    have hA : sndC x =
        (Z.coordChange (Z.indexAt x.val.proj) (Z.indexAt x.val.proj) x.val.proj) z :=
      (congrArg Prod.snd (VectorBundleCore.localTriv_apply (Z := Z)
        (i := Z.indexAt x.val.proj) (p := x.val))).trans
        (hsame (Z.indexAt x.val.proj) (Z.indexAt x.val.proj))
    rw [hL, hA, hcoord, hcoord, ratio_self_eq_one _ (hidxOpen x)]
    ring
  have hsndC (x : ↑E0) : sndC x ≠ 0 := by
    have hsnd_eq : sndC x = cast (fiber_eq x.val.proj) x.val.snd := by
      have happly := VectorBundleCore.localTrivAt_apply (Z := Z) (p := x.val)
      have hdef : (Z.localTriv (Z.indexAt x.val.proj)) x.val =
          Z.localTrivAt x.val.proj x.val := by
        simp [VectorBundleCore.localTrivAt_def]
      calc
        sndC x = ((Z.localTriv (Z.indexAt x.val.proj)) x.val).2 := rfl
        _ = (Z.localTrivAt x.val.proj x.val).2 := by rw [hdef]
        _ = (⟨x.val.proj, x.val.snd⟩ : TauCeti.ComplexProjectiveSpace n × ℂ).2 := by
          rw [happly]
        _ = cast (fiber_eq x.val.proj) x.val.snd := rfl
    rw [hsnd_eq]
    intro hz
    apply TauCeti.mem_zeroSectionCompl.mp x.property
    have h0 : cast (fiber_eq x.val.proj) (0 : Z.Fiber x.val.proj) = (0 : ℂ) := rfl
    exact (cast_inj (fiber_eq x.val.proj)).mp (hz.trans h0.symm)
  have hrat_ne (k : Fin (n + 1)) (x : ↑E0) (hx : x.val.proj ∈ affineOpen k) :
      ratio k (Z.indexAt x.val.proj) x.val.proj ≠ 0 := by
    obtain ⟨v, hv⟩ := mk_surjective n x.val.proj
    have hx' : mk n v ∈ affineOpen k := by simpa [hv] using hx
    have hi' : mk n v ∈ affineOpen (Z.indexAt (mk n v)) := by simpa [hv] using hidxOpen x
    have hvk : v.val k ≠ 0 := by simpa [mk_mem_affineOpen_iff] using hx'
    have hvi : v.val (Z.indexAt (mk n v)) ≠ 0 := by simpa [mk_mem_affineOpen_iff] using hi'
    rw [← hv]
    simpa [ratio_mk] using div_ne_zero hvi hvk
  have hto_ne (x : ↑E0) : toVecFun x ≠ 0 := by
    intro hzero
    have hdiv : (1 : ℂ) / sndC x ≠ 0 := div_ne_zero one_ne_zero (hsndC x)
    exact hdiv (hto_self x ▸ congrFun hzero _)
  have hden (k : Fin (n + 1)) (x : ↑E0) (hx : x.val.proj ∈ affineOpen k) :
      (Z.localTriv k x.val).2 ≠ 0 := by
    rw [hchart_coord k x]
    exact mul_ne_zero (hrat_ne k x hx) (hsndC x)
  have hto_eq_chart (k : Fin (n + 1)) (x : ↑E0) (hx : x.val.proj ∈ affineOpen k) :
      toVecFun x = fun t => ratio k t x.val.proj / (Z.localTriv k x.val).2 := by
    ext t
    rw [hchart_coord k x]
    have hmul := hcocycle x.val.proj (Z.indexAt x.val.proj) k t (hidxOpen x) hx
    rw [div_eq_div_iff (hsndC x) (mul_ne_zero (hrat_ne k x hx) (hsndC x))]
    calc
      ratio (Z.indexAt x.val.proj) t x.val.proj *
          (ratio k (Z.indexAt x.val.proj) x.val.proj * sndC x) =
          (ratio (Z.indexAt x.val.proj) t x.val.proj *
            ratio k (Z.indexAt x.val.proj) x.val.proj) * sndC x := by ring
      _ = ratio k t x.val.proj * sndC x := by rw [hmul]
  let Uk (k : Fin (n + 1)) : Set ↑E0 := {x | x.val.proj ∈ affineOpen k}
  have hUk_open (k : Fin (n + 1)) : IsOpen (Uk k) :=
    (isOpen_affineOpen k).preimage (Z.continuous_proj.comp continuous_subtypeVal)
  have hchartCont (k : Fin (n + 1)) : ContinuousOn
      (fun x : ↑E0 => fun t => ratio k t x.val.proj / (Z.localTriv k x.val).2) (Uk k) := by
    refine continuousOn_pi.mpr fun t => ?_
    have hratioOn : ContinuousOn (fun x : ↑E0 => ratio k t x.val.proj) (Uk k) :=
      (continuousOn_ratio k t).comp (Z.continuous_proj.comp continuous_subtypeVal).continuousOn
        fun x hx => hx
    have hcoordOn : ContinuousOn (fun x : ↑E0 => (Z.localTriv k x.val).2) (Uk k) := by
      refine continuous_snd.comp_continuousOn
        ((Z.localTriv k).continuousOn_toFun.comp continuous_subtypeVal.continuousOn ?_)
      intro x hx
      rw [VectorBundleCore.mem_localTriv_source, weightOneLineBundle_baseSet]
      exact hx
    exact hratioOn.div hcoordOn fun x hx => hden k x hx
  have htoCont : Continuous (fun x : ↑E0 => (⟨toVecFun x, hto_ne x⟩ :
      {v : Fin (n + 1) → ℂ // v ≠ 0})) := by
    refine Continuous.subtype_mk (f := toVecFun) ?_ hto_ne
    rw [continuous_iff_continuousAt]
    intro x
    let k := Z.indexAt x.val.proj
    have hx : x ∈ Uk k := hidxOpen x
    have hform : ContinuousAt
        (fun y : ↑E0 => fun t => ratio k t y.val.proj / (Z.localTriv k y.val).2) x :=
      (hchartCont k).continuousAt ((hUk_open k).mem_nhds hx)
    refine hform.congr ?_
    refine Filter.mem_of_superset ((hUk_open k).mem_nhds hx) ?_
    intro y hy
    exact (hto_eq_chart k y hy).symm
  -- Inverse: send a nonzero vector to the point of its line whose chart coordinate is the
  -- reciprocal of that vector's coordinate. The value does not depend on the chart.
  have hex (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : ∃ k, w.val k ≠ 0 := by
    by_contra! h
    exact w.property (funext h)
  let kOf (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : Fin (n + 1) := (hex w).choose
  have hkOf (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : w.val (kOf w) ≠ 0 := (hex w).choose_spec
  let fromChart (k : Fin (n + 1)) (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) :
      Bundle.TotalSpace ℂ Z.Fiber :=
    (Z.localTriv k).toOpenPartialHomeomorph.symm ⟨pOf w, (w.val k)⁻¹⟩
  have hidx_ne (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) :
      w.val (Z.indexAt (pOf w)) ≠ 0 := by
    have hmem := Z.mem_baseSet_at (pOf w)
    rw [weightOneLineBundle_baseSet, mem_affineOpen_iff] at hmem
    intro hz
    apply hmem
    rw [hratio w (Z.indexAt (pOf w)) (Z.indexAt (pOf w)), hz]
    exact div_zero _
  have hfrom_snd (k : Fin (n + 1)) (w : {v : Fin (n + 1) → ℂ // v ≠ 0})
      (hk : w.val k ≠ 0) :
      fromChart k w = fromChart (Z.indexAt (pOf w)) w := by
    unfold fromChart
    rw [VectorBundleCore.localTriv_symm_fst, VectorBundleCore.localTriv_symm_fst]
    ext
    · rfl
    · rw [hcoord, hcoord, hratio w (Z.indexAt (pOf w)) k,
        hratio w (Z.indexAt (pOf w)) (Z.indexAt (pOf w))]
      field_simp [hk, hidx_ne w]
      exact HEq.rfl
  have hfrom_mem (k : Fin (n + 1)) (w : {v : Fin (n + 1) → ℂ // v ≠ 0})
      (hk : w.val k ≠ 0) : fromChart k w ∈ E0 := by
    rw [TauCeti.mem_zeroSectionCompl, hfrom_snd k w hk]
    have hidx := hidx_ne w
    let idx := Z.indexAt (pOf w)
    have hopen : pOf w ∈ affineOpen idx := by
      rw [← weightOneLineBundle_baseSet]
      exact Z.mem_baseSet_at (pOf w)
    unfold fromChart
    rw [VectorBundleCore.localTriv_symm_fst, hcoord, ratio_self_eq_one _ hopen, one_mul]
    exact inv_ne_zero hidx
  let fromVecFun (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : Bundle.TotalSpace ℂ Z.Fiber :=
    fromChart (kOf w) w
  have hfrom_mem' (w : {v : Fin (n + 1) → ℂ // v ≠ 0}) : fromVecFun w ∈ E0 :=
    hfrom_mem (kOf w) w (hkOf w)
  have hfrom_indep (k : Fin (n + 1)) (w : {v : Fin (n + 1) → ℂ // v ≠ 0})
      (hk : w.val k ≠ 0) : fromVecFun w = fromChart k w := by
    unfold fromVecFun
    rw [hfrom_snd (kOf w) w (hkOf w), hfrom_snd k w hk]
  let Vk (k : Fin (n + 1)) : Set {v : Fin (n + 1) → ℂ // v ≠ 0} :=
    {w | w.val k ≠ 0}
  have hVk_open (k : Fin (n + 1)) : IsOpen (Vk k) := by
    have hset : Vk k = (fun w : {v : Fin (n + 1) → ℂ // v ≠ 0} => w.val k) ⁻¹'
        ({(0 : ℂ)}ᶜ) := by
      ext w
      simp [Vk, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [hset]
    exact isOpen_compl_singleton.preimage
      ((continuous_apply k).comp continuous_subtypeVal)
  have hfromChartCont (k : Fin (n + 1)) : ContinuousOn (fromChart k) (Vk k) := by
    have hpOf : Continuous pOf :=
      (homeomorphProjectivization n).continuous_symm.comp Projectivization.continuous_mk'
    have hpair : ContinuousOn (fun w : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
        (⟨pOf w, (w.val k)⁻¹⟩ : TauCeti.ComplexProjectiveSpace n × ℂ)) (Vk k) :=
      hpOf.continuousOn.prodMk
        (((continuous_apply k).comp continuous_subtypeVal).continuousOn.inv₀ (fun w hw => hw))
    refine ((Z.localTriv k).toOpenPartialHomeomorph.continuousOn_invFun.comp hpair ?_)
    intro w hw
    rw [VectorBundleCore.mem_localTriv_target, ← VectorBundleCore.baseSet_at,
      weightOneLineBundle_baseSet]
    exact (hmem_affine w k).2 hw
  have hfromCont : Continuous (fun w : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      (⟨fromVecFun w, hfrom_mem' w⟩ : ↑E0)) := by
    refine Continuous.subtype_mk (f := fromVecFun) ?_ hfrom_mem'
    rw [continuous_iff_continuousAt]
    intro w
    have hw : w ∈ Vk (kOf w) := hkOf w
    have hform : ContinuousAt (fromChart (kOf w)) w :=
      (hfromChartCont (kOf w)).continuousAt ((hVk_open (kOf w)).mem_nhds hw)
    refine hform.congr ?_
    refine Filter.mem_of_superset ((hVk_open (kOf w)).mem_nhds hw) ?_
    intro y hy
    exact (hfrom_indep (kOf w) y hy).symm
  let hVec : ↑E0 ≃ₜ {v : Fin (n + 1) → ℂ // v ≠ 0} :=
    { toFun := fun x => ⟨toVecFun x, hto_ne x⟩
      invFun := fun w => ⟨fromVecFun w, hfrom_mem' w⟩
      left_inv := by
        intro x
        apply Subtype.ext
        dsimp
        let w : {v : Fin (n + 1) → ℂ // v ≠ 0} := ⟨toVecFun x, hto_ne x⟩
        let k0 := Z.indexAt x.val.proj
        have hw0 : w.val k0 = 1 / sndC x := hto_self x
        have hk0 : w.val k0 ≠ 0 := by
          rw [hw0]
          exact div_ne_zero one_ne_zero (hsndC x)
        have hp : pOf w = x.val.proj := by
          have hrat (t) : ratio k0 t (pOf w) = ratio k0 t x.val.proj := by
            have hnum : w.val t = ratio k0 t x.val.proj / sndC x := by
              simp [w, toVecFun, k0]
            rw [hratio w k0 t, hnum, hw0]
            field_simp [hsndC x]
          exact ratios_ext ((hmem_affine w k0).2 hk0) (hidxOpen x) hrat
        have hinv : (w.val k0)⁻¹ = sndC x := by
          rw [hw0]
          field_simp [hsndC x]
        unfold fromVecFun
        rw [hfrom_snd (kOf w) w (hkOf w)]
        have hidxEq : Z.indexAt (pOf w) = k0 := by simp [hp, k0]
        rw [hidxEq]
        unfold fromChart
        rw [hp, hinv]
        have hsrc : x.val ∈ (Z.localTriv k0).source := by
          rw [VectorBundleCore.mem_localTriv_source, weightOneLineBundle_baseSet]
          exact hidxOpen x
        have hpair : (Z.localTriv k0).toOpenPartialHomeomorph x.val =
            (⟨x.val.proj, sndC x⟩ : TauCeti.ComplexProjectiveSpace n × ℂ) := rfl
        have hback := (Z.localTriv k0).toOpenPartialHomeomorph.left_inv hsrc
        simpa [hpair] using hback
      right_inv := by
        intro w
        apply Subtype.ext
        dsimp
        let x : ↑E0 := ⟨fromVecFun w, hfrom_mem' w⟩
        let idx := Z.indexAt (pOf w)
        have hidx := hidx_ne w
        have hxval : x.val = fromChart idx w := by
          change fromChart (kOf w) w = fromChart idx w
          rw [hfrom_snd (kOf w) w (hkOf w)]
        have hproj : x.val.proj = pOf w := by
          rw [hxval]
          unfold fromChart
          rw [VectorBundleCore.localTriv_symm_fst]
        have hidxp : Z.indexAt x.val.proj = idx := by simp [hproj, idx]
        have hsc : sndC x = (w.val idx)⁻¹ := by
          have htarget : (⟨pOf w, (w.val idx)⁻¹⟩ :
              TauCeti.ComplexProjectiveSpace n × ℂ) ∈ (Z.localTriv idx).target := by
            rw [VectorBundleCore.mem_localTriv_target, ← VectorBundleCore.baseSet_at,
              weightOneLineBundle_baseSet]
            exact (hmem_affine w idx).2 hidx
          have hright := (Z.localTriv idx).toOpenPartialHomeomorph.right_inv htarget
          have hxfrom : x.val = (Z.localTriv idx).toOpenPartialHomeomorph.symm
              ⟨pOf w, (w.val idx)⁻¹⟩ := by
            rw [hxval]
          simp only [sndC, hidxp]
          have hfun : (Z.localTriv idx).toOpenPartialHomeomorph x.val =
              (⟨pOf w, (w.val idx)⁻¹⟩ : TauCeti.ComplexProjectiveSpace n × ℂ) := by
            simpa [hxfrom] using hright
          exact congrArg Prod.snd hfun
        ext t
        have hnum : toVecFun x t = ratio idx t x.val.proj / sndC x := by
          simp [toVecFun, hidxp]
        rw [hnum, hsc, hproj, hratio w idx t, div_div, mul_inv_cancel₀ hidx, div_one]
      continuous_toFun := htoCont
      continuous_invFun := hfromCont }
  let hPunct : {v : Fin (n + 1) → ℂ // v ≠ 0} ≃ₜ
      ({(0 : Fin (n + 1) → ℂ)}ᶜ : Set (Fin (n + 1) → ℂ)) :=
    { toFun := fun v => ⟨v.val, by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact v.property⟩
      invFun := fun v => ⟨v.val, by
        have hv := v.property
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
        exact hv⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk fun v => by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact v.property
      continuous_invFun := continuous_subtypeVal.subtype_mk fun v => by
        have hv := v.property
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
        exact hv }
  have e : ContinuousMap.HomotopyEquiv (↑E0)
      (↑(sphere (0 : Fin (n + 1) → ℂ) 1)) :=
    (hVec.trans hPunct).toHomotopyEquiv.trans
      (TauCeti.complSingletonHomotopyEquivSphere (0 : Fin (n + 1) → ℂ))
  exact ⟨e⟩

@[blueprint "topological_power_complement_vanishes"]
theorem topological_power_complement_vanishes (n j : ℕ) (hj : j < n) :
    CategoryTheory.Limits.IsZero
      (((TauCeti.thomPair ℂ (weightOneLineBundle n).Fiber).snd).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j + 1)) := by
  have hm0 : 2 * j + 1 ≠ 0 := by omega
  have htop : 2 * j + 1 ≠ 2 * n + 1 := by omega
  have hrank : Module.finrank ℝ (Fin (n + 1) → ℂ) = 2 * n + 1 + 1 := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul]
    omega
  obtain ⟨e⟩ := weightOneLineBundle_zeroSectionCompl_homotopySphere n
  have hzero :=
    ContinuousMap.HomotopyEquiv.isZero_singularCohomology_of_sphere_of_ne
      ℂ (ModuleCat.of ℂ ℂ) e hrank hm0 htop
  exact hzero

end HodgeAtoms
