module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api

public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A cofinally filtered graded completion map carries eventual finite-sum quotient
formulas from the source completion to the target completion: at target level `N`,
choose `K` from the filtration control at `N + 1`, apply the source formula at
level `K`, and push the difference through the degreewise map by
`TauCeti.ModuleTower.limFiltration_succ`. -/
@[blueprint "cofinal_completion_eventual_transport"]
theorem cofinalCompletionEventualTransport
    {R P Q A I : Type} [CommRing R] [Ring P] [Algebra R P] [Ring Q] [Algebra R Q]
    [Ring A]
    {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
    {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)} {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
    {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
    {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
    {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
    {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
    {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
    (sQ : QuotientComponentProductData GP KP JP algP mulP)
    (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
    (φ : P →ₐ[R] Q) (hφ : ∀ w (a : GP w), φ a.1 ∈ GQ w)
    (G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim)
    (hGscalar : ∀ a : R, G 0 (sQ.scalarSequence a) = tQ.scalarSequence a)
    (hGmul : ∀ (u v : ℤ) x y,
      G (u + v) (sQ.coordinatewiseProduct u v x y) =
        tQ.coordinatewiseProduct u v (G u x) (G v y))
    (hGfilt : ∀ (w : ℤ) (N : ℕ), ∃ K : ℕ,
      (sQ.quotientTower w).limFiltration K ≤
        ((tQ.quotientTower w).limFiltration N).comap (G w))
    (hGhomog : ∀ (w : ℤ) (p : GP w), ∃ q : GQ w,
      q.val = φ p.val ∧
      G w (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) p) =
        TauCeti.ModuleTower.toLimQuotients (KQ w) (tQ.kernel_antitone w) q)
    (F1 : A →+* degreewiseBulkCoordinateCompletion sQ)
    (terms : A → I → P)
    (hsrc : EventualDegreewiseProjection sQ id terms F1) :
    EventualDegreewiseProjection tQ id (fun x i => φ (terms x i))
      ((degreewiseCompletionAlgHom sQ tQ G hGscalar hGmul).hom.toRingHom.comp F1) := by
  set lift := (degreewiseCompletionAlgHom sQ tQ G hGscalar hGmul).hom with hlift
  have hLift : lift.toLinearMap = DirectSum.lmap (R := R) G := by
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.toModule R ℤ _
        (fun w => (DirectSum.lof R ℤ (fun j => ↥((tQ.quotientTower j).lim)) w).comp (G w))
        (DirectSum.lof R ℤ (fun j => ↥((sQ.quotientTower j).lim)) i x) =
      DirectSum.lmap (R := R) G (DirectSum.lof R ℤ (fun j => ↥((sQ.quotientTower j).lim)) i x)
    simp only [DirectSum.toModule_lof, DirectSum.lmap_lof, LinearMap.comp_apply]
  have hLiftComponent : ∀ (x : degreewiseBulkCoordinateCompletion sQ) (w : ℤ),
      degreewiseCompletionComponent tQ (lift x) w =
        G w (degreewiseCompletionComponent sQ x w) := by
    intro x w
    change DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w (lift x) = _
    rw [show lift x = DirectSum.lmap (R := R) G x from LinearMap.congr_fun hLift x]
    exact DirectSum.lmap_apply G x w
  have hCanonHomog : ∀ (v w : ℤ) (g : GP v),
      degreewiseCompletionComponent tQ
          (degreewiseCompletionCanonicalMap tQ (φ (g : P))) w =
        G w (degreewiseCompletionComponent sQ
          (degreewiseCompletionCanonicalMap sQ (g : P)) w) := by
    intro v w g
    by_cases hw : w = v
    · obtain ⟨q, hqval, hqG⟩ := hGhomog v g
      have hqeq : q = ⟨φ (g : P), hφ v g⟩ := Subtype.ext hqval
      rw [degreewiseCompletionCanonicalMap_of_mem tQ v ⟨φ (g : P), hφ v g⟩,
        degreewiseCompletionCanonicalMap_of_mem sQ v g]
      show (DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KQ v) (tQ.kernel_antitone v)
              ⟨φ (g : P), hφ v g⟩)) w =
          G w ((DirectSum.of (fun i => ↥((sQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KP v) (sQ.kernel_antitone v) g)) w)
      rw [hw]
      have ht1 : (DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KQ v) (tQ.kernel_antitone v)
              ⟨φ (g : P), hφ v g⟩)) v =
          TauCeti.ModuleTower.toLimQuotients (KQ v) (tQ.kernel_antitone v)
            ⟨φ (g : P), hφ v g⟩ :=
        DirectSum.of_eq_same v _
      have hs1 : (DirectSum.of (fun i => ↥((sQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KP v) (sQ.kernel_antitone v) g)) v =
          TauCeti.ModuleTower.toLimQuotients (KP v) (sQ.kernel_antitone v) g :=
        DirectSum.of_eq_same v _
      rw [ht1, hs1, hqG, hqeq]
    · rw [degreewiseCompletionCanonicalMap_of_mem tQ v ⟨φ (g : P), hφ v g⟩,
        degreewiseCompletionCanonicalMap_of_mem sQ v g]
      show (DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KQ v) (tQ.kernel_antitone v)
              ⟨φ (g : P), hφ v g⟩)) w =
          G w ((DirectSum.of (fun i => ↥((sQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KP v) (sQ.kernel_antitone v) g)) w)
      have ht1 : (DirectSum.of (fun i => ↥((tQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KQ v) (tQ.kernel_antitone v)
              ⟨φ (g : P), hφ v g⟩)) w = 0 :=
        DirectSum.of_eq_of_ne v w _ hw
      have hs1 : (DirectSum.of (fun i => ↥((sQ.quotientTower i).lim)) v
            (TauCeti.ModuleTower.toLimQuotients (KP v) (sQ.kernel_antitone v) g)) w = 0 :=
        DirectSum.of_eq_of_ne v w _ hw
      rw [ht1, hs1, map_zero]
  have hCanonComm : ∀ (p : P) (w : ℤ),
      degreewiseCompletionComponent tQ
          (degreewiseCompletionCanonicalMap tQ (φ p)) w =
        G w (degreewiseCompletionComponent sQ
          (degreewiseCompletionCanonicalMap sQ p) w) := by
    intro p w
    classical
    let eG : (⨁ u : ℤ, ↥(GP u)) ≃ₗ[R] P :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap GP) sQ.internal
    have hp : p = ∑ u ∈ (eG.symm p).support, (((eG.symm p) u : GP u) : P) := by
      conv_lhs => rw [← eG.apply_symm_apply p]
      change DirectSum.coeLinearMap GP (eG.symm p) = _
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
    let LHS : P →ₗ[R] (tQ.quotientTower w).lim :=
      (DirectSum.component R ℤ (fun i => ↥((tQ.quotientTower i).lim)) w).comp
        ((degreewiseCompletionCanonicalMap tQ).toLinearMap.comp φ.toLinearMap)
    let RHS : P →ₗ[R] (tQ.quotientTower w).lim :=
      (G w).comp ((DirectSum.component R ℤ (fun i => ↥((sQ.quotientTower i).lim)) w).comp
        (degreewiseCompletionCanonicalMap sQ).toLinearMap)
    have hLR : ∀ u (g : GP u), LHS (g : P) = RHS (g : P) := by
      intro u g
      exact hCanonHomog u w g
    have hEq : LHS p = RHS p := by
      rw [hp]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro u _
      exact hLR u ((eG.symm p) u)
    exact hEq
  refine (eventualDegreewiseProjection_iff tQ id _ _).mpr ?_
  intro x w N
  obtain ⟨K', hK'⟩ := hGfilt w (N + 1)
  obtain ⟨s, hs⟩ := (eventualDegreewiseProjection_iff sQ id terms F1).mp hsrc x w K'
  refine ⟨s, fun t ht => ?_⟩
  have hdiff : (sQ.quotientTower w).limπ K'
      (degreewiseCompletionComponent sQ (F1 x) w -
        degreewiseCompletionComponent sQ
          (degreewiseCompletionCanonicalMap sQ (∑ i ∈ t, terms x i)) w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hs t ht
  have hmem_source : degreewiseCompletionComponent sQ (F1 x) w -
        degreewiseCompletionComponent sQ
          (degreewiseCompletionCanonicalMap sQ (∑ i ∈ t, terms x i)) w ∈
      (sQ.quotientTower w).limFiltration K' := by
    apply (sQ.quotientTower w).limFiltration_antitone (Nat.le_succ K')
    rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker]
    exact hdiff
  have hmem_target := hK' hmem_source
  rw [Submodule.mem_comap, TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker,
    map_sub, map_sub, sub_eq_zero] at hmem_target
  show (tQ.quotientTower w).limπ N
        (degreewiseCompletionComponent tQ (lift (F1 x)) w) =
      (tQ.quotientTower w).limπ N
        (degreewiseCompletionComponent tQ
          (degreewiseCompletionCanonicalMap tQ (∑ i ∈ t, φ (terms x i))) w)
  rw [hLiftComponent (F1 x) w, ← map_sum, hCanonComm (∑ i ∈ t, terms x i) w]
  exact hmem_target

end HodgeAtoms
