module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import Mathlib.Topology.Order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates

public section

open CategoryTheory
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

/-- Transport an actual Laurent cone-and-bulk completion along an algebra equivalence whose target
topology is the coinduced topology, matching coordinates. -/
theorem laurentConeBulkActual_conj
    {T U : Type} [Ring T] [Algebra ℂ T] [Ring U] [Algebra ℂ U]
    [τT : TopologicalSpace T] [τU : TopologicalSpace U]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {z' a' : U} {Q' : C → U} {b' : {k : ℕ // 0 < k} → U}
    {reflectT parityT : T →ₐ[ℂ] T} {zEulerT : T →ₗ[ℂ] T}
    {bulkT : {k : ℕ // 0 < k} → T →ₗ[ℂ] T}
    {curveT : (C →+ ℂ) → ℂ → T →ₗ[ℂ] T}
    (hactual : LaurentConeBulkActual T τT C d z a Q b
      reflectT.toLinearMap parityT.toLinearMap zEulerT bulkT curveT)
    (hTU : AlgCat.of ℂ T = AlgCat.of ℂ U)
    (hτU : τU = TopologicalSpace.coinduced (eqToIso hTU).toAlgEquiv τT)
    (hz : (eqToIso hTU).toAlgEquiv z = z')
    (ha : (eqToIso hTU).toAlgEquiv a = a')
    (hQ : ∀ c, (eqToIso hTU).toAlgEquiv (Q c) = Q' c)
    (hb : ∀ k, (eqToIso hTU).toAlgEquiv (b k) = b' k) :
    let e := (eqToIso hTU).toAlgEquiv
    let reflectU : U →ₐ[ℂ] U := e.toAlgHom.comp (reflectT.comp e.symm.toAlgHom)
    let parityU : U →ₐ[ℂ] U := e.toAlgHom.comp (parityT.comp e.symm.toAlgHom)
    let zEulerU : U →ₗ[ℂ] U := e.toLinearMap.comp (zEulerT.comp e.symm.toLinearMap)
    let bulkU : {k : ℕ // 0 < k} → U →ₗ[ℂ] U :=
      fun k => e.toLinearMap.comp ((bulkT k).comp e.symm.toLinearMap)
    let curveU : (C →+ ℂ) → ℂ → U →ₗ[ℂ] U :=
      fun χ w => e.toLinearMap.comp ((curveT χ w).comp e.symm.toLinearMap)
    LaurentConeBulkActual U τU C d z' a' Q' b'
      reflectU.toLinearMap parityU.toLinearMap zEulerU bulkU curveU := by
  classical
  intro e reflectU parityU zEulerU bulkU curveU
  obtain ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata,
      s, c, hc, hcoords, hs, hreflect, hparity, hzEuler, hbulk, hcurve⟩ := hactual
  have transport_eq : ∀ {A0 D : AlgCat.{0} ℂ} (h : A0 = D) {x : A0} {y : D},
      HEq x y → (eqToIso h).toAlgEquiv x = y := by
    intro A0 D h x y hxy
    cases h
    exact eq_of_heq hxy
  have heq_coinduced : ∀ {A0 B : AlgCat.{0} ℂ} (h : A0 = B)
      {tA : TopologicalSpace A0} {tB : TopologicalSpace B} (hτ : HEq tA tB),
      HEq (TopologicalSpace.coinduced (eqToIso h).toAlgEquiv tA) tB := by
    intro A0 B h tA tB hτ
    cases h
    have hEq : tA = tB := eq_of_heq hτ
    subst hEq
    have hfun : (eqToIso (rfl : A0 = A0)).toAlgEquiv = AlgEquiv.refl := by
      ext x
      rfl
    rw [hfun]
    change HEq (TopologicalSpace.coinduced (id : A0 → A0) tA) tA
    rw [coinduced_id]
  have heq_coinduced_congr : ∀ {A0 B C0 : AlgCat.{0} ℂ} (hAB : A0 = B) (hAC : A0 = C0)
      (t : TopologicalSpace A0),
      HEq (TopologicalSpace.coinduced (eqToIso hAB).toAlgEquiv t)
          (TopologicalSpace.coinduced (eqToIso hAC).toAlgEquiv t) := by
    intro A0 B C0 hAB hAC t
    cases hAB
    cases hAC
    exact HEq.rfl
  have comp_apply : ∀ {A0 D R0 : AlgCat.{0} ℂ} (hAD : A0 = D) (hDR : D = R0) (x : A0),
      (eqToIso hDR).toAlgEquiv ((eqToIso hAD).toAlgEquiv x) =
        (eqToIso (hAD.trans hDR)).toAlgEquiv x := by
    intro A0 D R0 hAD hDR x
    cases hAD
    cases hDR
    have hfun : (eqToIso (rfl : A0 = A0)).toAlgEquiv = AlgEquiv.refl := by
      ext y
      rfl
    change (eqToIso (rfl : A0 = A0)).toAlgEquiv
        ((eqToIso (rfl : A0 = A0)).toAlgEquiv x) =
      (eqToIso (rfl : A0 = A0)).toAlgEquiv x
    simp only [hfun]
    rfl
  have fun_cast_heq : ∀ {α : Type} {X0 Y0 : AlgCat.{0} ℂ} (h : X0 = Y0) (f : α → X0),
      HEq (fun a => (eqToIso h).toAlgEquiv (f a)) f := by
    intro α X0 Y0 h f
    cases h
    have hfun : (eqToIso (rfl : X0 = X0)).toAlgEquiv = AlgEquiv.refl := by
      ext y
      rfl
    have hEq : (fun a => (eqToIso (rfl : X0 = X0)).toAlgEquiv (f a)) = f := by
      funext a
      rw [hfun]
      rfl
    rw [hEq]
  let D : AlgCat.{0} ℂ := degreewiseBulkCoordinateCompletion data.quotData
  have hDA : D = AlgCat.of ℂ T := hcoords.1
  have hDU : D = AlgCat.of ℂ U := hDA.trans hTU
  have hτ_goal : HEq τU (degreewiseCompletionTopology data.quotData) := by
    have h1 := heq_coinduced_congr hTU hDA.symm τT
    have h2 := heq_coinduced hDA.symm hcoords.2.1
    have h3 := h1.trans h2
    rw [hτU]
    exact h3
  have hsingle : ∀ {x : T} {yD : D} {y' : U},
      HEq x yD → (eqToIso hTU).toAlgEquiv x = y' → HEq y' yD := by
    intro x yD y' hxy hxy'
    have hyx : (eqToIso hDA).toAlgEquiv yD = x :=
      transport_eq hDA hxy.symm
    have hDUy : (eqToIso hDU).toAlgEquiv yD = y' := by
      calc
        (eqToIso hDU).toAlgEquiv yD =
            (eqToIso hTU).toAlgEquiv ((eqToIso hDA).toAlgEquiv yD) :=
          (comp_apply hDA hTU yD).symm
        _ = (eqToIso hTU).toAlgEquiv x := by rw [hyx]
        _ = y' := hxy'
    have hy : HEq yD ((eqToIso hDU).toAlgEquiv yD) :=
      HodgeAtoms.heq_eqToIso_toAlgEquiv hDU yD
    rw [hDUy] at hy
    exact hy.symm
  have hfun : ∀ {α : Type} {F : α → T} {FD : α → D} {FU : α → U},
      HEq F FD → (∀ c : α, (eqToIso hTU).toAlgEquiv (F c) = FU c) → HEq FU FD := by
    intro α F FD FU hFFD hFFU
    have hcastD : HEq (fun c => (eqToIso hDA.symm).toAlgEquiv (F c)) F :=
      fun_cast_heq hDA.symm F
    have hcastD_eq : (fun c => (eqToIso hDA.symm).toAlgEquiv (F c)) = FD := by
      funext c
      exact eqToIso_toAlgEquiv_apply_of_heq hDA.symm hFFD c
    rw [hcastD_eq] at hcastD
    have hcastU : HEq (fun c => (eqToIso hDU).toAlgEquiv (FD c)) FD :=
      fun_cast_heq hDU FD
    have hcastU_eq : (fun c => (eqToIso hDU).toAlgEquiv (FD c)) = FU := by
      funext c
      calc
        (eqToIso hDU).toAlgEquiv (FD c) =
            (eqToIso hTU).toAlgEquiv ((eqToIso hDA).toAlgEquiv (FD c)) :=
          (comp_apply hDA hTU (FD c)).symm
        _ = (eqToIso hTU).toAlgEquiv (F c) := by
          rw [eqToIso_toAlgEquiv_apply_of_heq hDA hFFD.symm c]
        _ = FU c := hFFU c
    rw [hcastU_eq] at hcastU
    exact hcastU
  let G := laurentConeBulkGenerators degA laur C degC wt d data
  have hcoordU : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ U) τU z' a' Q' b' :=
    ⟨hDU, hτ_goal,
      hsingle hcoords.2.2.1 hz,
      hsingle hcoords.2.2.2.1 ha,
      hfun hcoords.2.2.2.2.1 hQ,
      hfun hcoords.2.2.2.2.2 hb⟩
  let scalar : laur.1 → D := laurentConeBulkScalar degA laur C degC wt d data
  let sU : laur.1 → U := fun f => (eqToIso hDU).toAlgEquiv (scalar f)
  have hsU : HEq sU scalar := fun_cast_heq hDU scalar
  have hsU_eq : ∀ f, sU f = e (s f) := by
    intro f
    have hsc : scalar f = (eqToIso hDA.symm).toAlgEquiv (s f) :=
      (eqToIso_toAlgEquiv_apply_of_heq hDA.symm hs f).symm
    calc
      sU f = (eqToIso hDU).toAlgEquiv (scalar f) := rfl
      _ = (eqToIso hDU).toAlgEquiv ((eqToIso hDA.symm).toAlgEquiv (s f)) := by rw [hsc]
      _ = (eqToIso (hDA.symm.trans hDU)).toAlgEquiv (s f) := comp_apply hDA.symm hDU (s f)
      _ = e (s f) := rfl
  refine ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata,
    sU, c, hc, hcoordU, hsU, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨f', hc', h⟩ := hreflect f
    refine ⟨f', hc', ?_⟩
    have h1 : reflectU.toLinearMap (sU f) = e (reflectT (s f)) := by
      simp [reflectU, hsU_eq f]
    have h2 : e (reflectT (s f)) = sU f' := by
      change e (reflectT.toLinearMap (s f)) = sU f'
      rw [h]
      exact (hsU_eq f').symm
    exact h1.trans h2
  · intro f
    have h1 : parityU.toLinearMap (sU f) = e (parityT (s f)) := by
      simp [parityU, hsU_eq f]
    have h2 : e (parityT (s f)) = sU f := by
      change e (parityT.toLinearMap (s f)) = sU f
      rw [hparity f]
      exact (hsU_eq f).symm
    exact h1.trans h2
  · intro f
    obtain ⟨f', hc', h⟩ := hzEuler f
    refine ⟨f', hc', ?_⟩
    have h1 : zEulerU (sU f) = e (zEulerT (s f)) := by
      simp [zEulerU, hsU_eq f]
    have h2 : e (zEulerT (s f)) = sU f' := by
      rw [h]
      exact (hsU_eq f').symm
    exact h1.trans h2
  · intro l f
    have h1 : bulkU l (sU f) = e (bulkT l (s f)) := by
      simp [bulkU, hsU_eq f]
    rw [h1]
    change e (bulkT l (s f)) = 0
    rw [hbulk l f, map_zero]
  · intro χ w f
    obtain ⟨f', hc', h⟩ := hcurve χ w f
    refine ⟨f', hc', ?_⟩
    have h1 : curveU χ w (sU f) = e (curveT χ w (s f)) := by
      simp [curveU, hsU_eq f]
    have h2 : e (curveT χ w (s f)) = sU f' := by
      rw [h]
      exact (hsU_eq f').symm
    exact h1.trans h2

/-- Conjugate the coefficient operators of an actual Laurent cone-and-bulk completion along an
algebra equivalence matching the coordinates and inducing the target topology. -/
theorem laurentConeBulkOperators_conj
    {T U : Type} [Ring T] [Algebra ℂ T] [Ring U] [Algebra ℂ U]
    [τT : TopologicalSpace T] [τU : TopologicalSpace U]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {z' a' : U} {Q' : C → U} {b' : {k : ℕ // 0 < k} → U}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (hTU : AlgCat.of ℂ T = AlgCat.of ℂ U)
    (hτU : τU = TopologicalSpace.coinduced (eqToIso hTU).toAlgEquiv τT)
    (hz : (eqToIso hTU).toAlgEquiv z = z')
    (ha : (eqToIso hTU).toAlgEquiv a = a')
    (hQ : ∀ c, (eqToIso hTU).toAlgEquiv (Q c) = Q' c)
    (hb : ∀ k, (eqToIso hTU).toAlgEquiv (b k) = b' k) :
    ∃ opsU : LaurentConeBulkOperators U C d z' a' Q' b',
      (∀ k x, (eqToIso hTU).toAlgEquiv (ops.bulkDerivative k x) =
        opsU.bulkDerivative k ((eqToIso hTU).toAlgEquiv x)) ∧
      (∀ χ w x, (eqToIso hTU).toAlgEquiv (ops.curveDerivation χ w x) =
        opsU.curveDerivation χ w ((eqToIso hTU).toAlgEquiv x)) ∧
      (∀ x, (eqToIso hTU).toAlgEquiv (ops.parity x) =
        opsU.parity ((eqToIso hTU).toAlgEquiv x)) ∧
      (∀ x, (eqToIso hTU).toAlgEquiv (ops.reflect x) =
        opsU.reflect ((eqToIso hTU).toAlgEquiv x)) ∧
      (∀ x, (eqToIso hTU).toAlgEquiv (ops.zEuler x) =
        opsU.zEuler ((eqToIso hTU).toAlgEquiv x)) := by
  classical
  let e : T ≃ₐ[ℂ] U := (eqToIso hTU).toAlgEquiv
  let reflectU : U →ₐ[ℂ] U := e.toAlgHom.comp (ops.reflect.comp e.symm.toAlgHom)
  let parityU : U →ₐ[ℂ] U := e.toAlgHom.comp (ops.parity.comp e.symm.toAlgHom)
  let zEulerU : U →ₗ[ℂ] U := e.toLinearMap.comp (ops.zEuler.comp e.symm.toLinearMap)
  let bulkU : {k : ℕ // 0 < k} → U →ₗ[ℂ] U :=
    fun k => e.toLinearMap.comp ((ops.bulkDerivative k).comp e.symm.toLinearMap)
  let curveU : (C →+ ℂ) → ℂ → U →ₗ[ℂ] U :=
    fun χ w => e.toLinearMap.comp ((ops.curveDerivation χ w).comp e.symm.toLinearMap)
  have hε : Continuous e := by
    have h := continuous_coinduced_rng (f := e) (t := τT)
    rwa [← hτU] at h
  have conj_continuous : ∀ (g : T → T), Continuous g →
      Continuous (fun y : U => e (g (e.symm y))) := by
    intro g hg
    have hcomp : Continuous ((fun y : U => e (g (e.symm y))) ∘ e) := by
      have hfun : ((fun y : U => e (g (e.symm y))) ∘ e) = fun x : T => e (g x) := by
        funext x
        simp
      rw [hfun]
      exact hε.comp hg
    have hdom := (continuous_coinduced_dom (f := e) (t₁ := τT) (t₂ := τU)).mpr hcomp
    rwa [← hτU] at hdom
  have hactualU : LaurentConeBulkActual U τU C d z' a' Q' b'
      reflectU.toLinearMap parityU.toLinearMap zEulerU bulkU curveU :=
    laurentConeBulkActual_conj ops.actual hTU hτU hz ha hQ hb
  have hz' : e z = z' := hz
  have ha' : e a = a' := ha
  have hQ' : ∀ c, e (Q c) = Q' c := hQ
  have hb' : ∀ k, e (b k) = b' k := hb
  have hreflect_cont : Continuous reflectU := by
    change Continuous (fun y : U => e (ops.reflect (e.symm y)))
    exact conj_continuous (fun x => ops.reflect x) ops.reflect_continuous
  have hparity_cont : Continuous parityU := by
    change Continuous (fun y : U => e (ops.parity (e.symm y)))
    exact conj_continuous (fun x => ops.parity x) ops.parity_continuous
  have hzEuler_cont : Continuous zEulerU := by
    change Continuous (fun y : U => e (ops.zEuler (e.symm y)))
    exact conj_continuous (fun x => ops.zEuler x) ops.zEuler_continuous
  have hbulk_cont : ∀ k, Continuous (bulkU k) := by
    intro k
    change Continuous (fun y : U => e (ops.bulkDerivative k (e.symm y)))
    exact conj_continuous (fun x => ops.bulkDerivative k x) (ops.bulkDerivative_continuous k)
  have hcurve_cont : ∀ χ w, Continuous (curveU χ w) := by
    intro χ w
    change Continuous (fun y : U => e (ops.curveDerivation χ w (e.symm y)))
    exact conj_continuous (fun x => ops.curveDerivation χ w x) (ops.curveDerivation_continuous χ w)
  let opsU : LaurentConeBulkOperators U C d z' a' Q' b' :=
  { reflect := reflectU
    reflect_continuous := hreflect_cont
    reflect_z := by simp [reflectU, ← hz', ops.reflect_z]
    reflect_a := by simp [reflectU, ← ha', ops.reflect_a]
    reflect_Q := by intro c; simp [reflectU, ← hQ' c, ops.reflect_Q]
    reflect_b := by intro k; simp [reflectU, ← hb' k, ops.reflect_b]
    parity := parityU
    parity_continuous := hparity_cont
    parity_z := by simp [parityU, ← hz', ops.parity_z]
    parity_a := by simp [parityU, ← ha', ops.parity_a]
    parity_Q := by intro c; simp [parityU, ← hQ' c, ops.parity_Q]
    parity_b := by intro k; simp [parityU, ← hb' k, ops.parity_b, map_smul]
    zEuler := zEulerU
    zEuler_continuous := hzEuler_cont
    zEuler_mul := by
      intro f g
      change e (ops.zEuler (e.symm (f * g))) =
        e (ops.zEuler (e.symm f)) * g + f * e (ops.zEuler (e.symm g))
      rw [map_mul (e.symm), ops.zEuler_mul, map_add, map_mul, map_mul]
      simp only [e.apply_symm_apply]
    zEuler_z := by simp [zEulerU, ← hz', ops.zEuler_z]
    zEuler_a := by simp [zEulerU, ← ha', ops.zEuler_a]
    zEuler_Q := by intro c; simp [zEulerU, ← hQ' c, ops.zEuler_Q]
    zEuler_b := by intro k; simp [zEulerU, ← hb' k, ops.zEuler_b]
    bulkDerivative := bulkU
    bulkDerivative_continuous := hbulk_cont
    bulkDerivative_mul := by
      intro k f g
      change e (ops.bulkDerivative k (e.symm (f * g))) =
        e (ops.bulkDerivative k (e.symm f)) * g +
          (if Odd (d k) then e (ops.parity (e.symm f)) else f) *
            e (ops.bulkDerivative k (e.symm g))
      rw [map_mul (e.symm), ops.bulkDerivative_mul k]
      by_cases hodd : Odd (d k)
      · simp only [ite_eq_left_iff.mpr (fun h => absurd hodd h), map_add, map_mul, e.apply_symm_apply]
      · simp only [ite_eq_right_iff.mpr (fun h => absurd h hodd), map_add, map_mul, e.apply_symm_apply]
    bulkDerivative_z := by intro k; simp [bulkU, ← hz', ops.bulkDerivative_z]
    bulkDerivative_a := by intro k; simp [bulkU, ← ha', ops.bulkDerivative_a]
    bulkDerivative_Q := by intro k c; simp [bulkU, ← hQ' c, ops.bulkDerivative_Q]
    bulkDerivative_b := by intro k l; simp [bulkU, ← hb' l, ops.bulkDerivative_b]
    curveDerivation := curveU
    curveDerivation_continuous := hcurve_cont
    curveDerivation_mul := by
      intro χ w f g
      change e (ops.curveDerivation χ w (e.symm (f * g))) =
        e (ops.curveDerivation χ w (e.symm f)) * g +
          f * e (ops.curveDerivation χ w (e.symm g))
      rw [map_mul (e.symm), ops.curveDerivation_mul, map_add, map_mul, map_mul]
      simp only [e.apply_symm_apply]
    curveDerivation_z := by intro χ w; simp [curveU, ← hz', ops.curveDerivation_z]
    curveDerivation_a := by intro χ w; simp [curveU, ← ha', ops.curveDerivation_a, map_smul]
    curveDerivation_Q := by intro χ w c; simp [curveU, ← hQ' c, ops.curveDerivation_Q, map_smul]
    curveDerivation_b := by intro χ w k; simp [curveU, ← hb' k, ops.curveDerivation_b]
    actual := hactualU }
  refine ⟨opsU, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x
    simp [opsU, bulkU, e]
  · intro χ w x
    simp [opsU, curveU, e]
  · intro x
    simp [opsU, parityU, e]
  · intro x
    simp [opsU, reflectU, e]
  · intro x
    simp [opsU, zEulerU, e]

end HodgeAtoms
