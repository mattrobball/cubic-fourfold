module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component

public section

open scoped DirectSum Topology

namespace HodgeAtoms

/-- A graded algebra endomorphism whose filtration control is cofinal (some source
ideal level maps into each target level, uniformly in the degree) extends to a
continuous algebra endomorphism of the degreewise completion, intertwining the
canonical map with the original endomorphism. -/
@[blueprint "cofinal_completion_lift_continuous"]
theorem cofinalCompletionLiftContinuous
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul)
    (F : P →ₐ[R] P)
    (hgraded : ∀ (w : ℤ) (p : G w), F p.1 ∈ G w)
    (hbound : ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ J m, F x ∈ J n) :
    ∃ L : (degreewiseBulkCoordinateCompletion q) →ₐ[R]
        (degreewiseBulkCoordinateCompletion q),
      @Continuous _ _ (degreewiseCompletionTopology q)
        (degreewiseCompletionTopology q) L ∧
      ∀ x : P, L (degreewiseCompletionCanonicalMap q x) =
        degreewiseCompletionCanonicalMap q (F x) := by
  obtain ⟨Gm, hGS, hGM, hGF, hGP⟩ := cofinalGradedCompletionMap F q q hgraded
    (fun _ N => by
      obtain ⟨m, hm⟩ := hbound N
      exact ⟨m, fun p hp => hm p.1 hp⟩)
  let lift : (degreewiseBulkCoordinateCompletion q) →ₐ[R]
      (degreewiseBulkCoordinateCompletion q) :=
    (BlowupCoefficientRings.degreewiseCompletionAlgHom q q Gm hGS hGM).hom
  have hLiftLin : lift.toLinearMap = DirectSum.lmap (R := R) Gm := by
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.toModule R ℤ _
        (fun w => (DirectSum.lof R ℤ (fun j => ↥((q.quotientTower j).lim)) w).comp
          (Gm w))
        (DirectSum.lof R ℤ (fun j => ↥((q.quotientTower j).lim)) i x) =
      DirectSum.lmap (R := R) Gm
        (DirectSum.lof R ℤ (fun j => ↥((q.quotientTower j).lim)) i x)
    simp only [DirectSum.toModule_lof, DirectSum.lmap_lof, LinearMap.comp_apply]
  have hLiftComp : ∀ (x : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (lift x) w =
        Gm w (degreewiseCompletionComponent q x w) := by
    intro x w
    change DirectSum.component R ℤ (fun i => ↥((q.quotientTower i).lim)) w
        (lift x) = _
    rw [show lift x = DirectSum.lmap (R := R) Gm x from
      LinearMap.congr_fun hLiftLin x]
    exact DirectSum.lmap_apply Gm x w
  have hinter : ∀ x : P, lift (degreewiseCompletionCanonicalMap q x) =
      degreewiseCompletionCanonicalMap q (F x) := by
    intro x
    let eG : (⨁ w : ℤ, ↥(G w)) ≃ₗ[R] P :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal
    obtain ⟨y, hy⟩ := eG.surjective x
    subst hy
    induction y using DirectSum.induction_on with
    | zero => simp
    | of w g =>
        have he : eG (DirectSum.of (fun u => ↥(G u)) w g) = (g : P) := by
          change DirectSum.coeLinearMap G (DirectSum.of (fun u => ↥(G u)) w g) = _
          rw [DirectSum.coeLinearMap_of]
        rw [he, degreewiseCompletionCanonicalMap_of_mem q w g]
        obtain ⟨qq, hqval, hqG⟩ := hGP w g
        have hlift_of : lift (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
            (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g)) =
            DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
              (Gm w (TauCeti.ModuleTower.toLimQuotients (K w)
                (q.kernel_antitone w) g)) := by
          apply DFinsupp.ext
          intro v
          have hcomp : degreewiseCompletionComponent q
              (lift (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
                (TauCeti.ModuleTower.toLimQuotients (K w)
                  (q.kernel_antitone w) g))) v =
              Gm v (degreewiseCompletionComponent q
                (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
                  (TauCeti.ModuleTower.toLimQuotients (K w)
                    (q.kernel_antitone w) g)) v) :=
            hLiftComp _ v
          by_cases hv : v = w
          · subst hv
            have e1 : degreewiseCompletionComponent q
                (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) v
                  (TauCeti.ModuleTower.toLimQuotients (K v)
                    (q.kernel_antitone v) g)) v =
                TauCeti.ModuleTower.toLimQuotients (K v)
                  (q.kernel_antitone v) g :=
              DirectSum.of_eq_same v _
            have e2 : degreewiseCompletionComponent q
                (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) v
                  (Gm v (TauCeti.ModuleTower.toLimQuotients (K v)
                    (q.kernel_antitone v) g))) v =
                Gm v (TauCeti.ModuleTower.toLimQuotients (K v)
                  (q.kernel_antitone v) g) :=
              DirectSum.of_eq_same v _
            exact hcomp.trans ((congrArg (Gm v) e1).trans e2.symm)
          · have e1 : degreewiseCompletionComponent q
                (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
                  (TauCeti.ModuleTower.toLimQuotients (K w)
                    (q.kernel_antitone w) g)) v = 0 :=
              DirectSum.of_eq_of_ne w v _ hv
            have e2 : degreewiseCompletionComponent q
                (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
                  (Gm w (TauCeti.ModuleTower.toLimQuotients (K w)
                    (q.kernel_antitone w) g))) v = 0 :=
              DirectSum.of_eq_of_ne w v _ hv
            exact hcomp.trans (by rw [e1, map_zero]; exact e2.symm)
        rw [hlift_of, hqG, ← degreewiseCompletionCanonicalMap_of_mem q w qq, hqval]
    | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  refine ⟨lift, ?_, hinter⟩
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  let trunc (n : ℕ) (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) :=
    (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)
  have htrunc_sub : ∀ n (x y : degreewiseBulkCoordinateCompletion q),
      trunc n (x - y) = trunc n x - trunc n y := by
    intro n x y
    funext w
    letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup R
    change (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (x - y) w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) -
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w)
    rw [← map_sub]
    congr 1
  have hnhds : ∀ x : degreewiseBulkCoordinateCompletion q, 𝓝 x =
      ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    intro x
    change @nhds (degreewiseBulkCoordinateCompletion q)
      (⨅ n : ℕ, TopologicalSpace.induced (trunc n) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace
        ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology
        ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  have htrunc : ∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion q,
      trunc m x = 0 → trunc n (lift x) = 0 := by
    intro n
    obtain ⟨m, hm⟩ := hbound n
    refine ⟨m, fun x hx => ?_⟩
    funext w
    obtain ⟨Kw, hKw⟩ := hGF w (n + 1)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w)
        (max m Kw)
        ((q.quotientTower w).limπ (max m Kw)
          (degreewiseCompletionComponent q x w)))
    set toLimB : (q.quotientTower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) b with htoLimB
    have hb' : TauCeti.ModuleTower.quotientsObjEquiv (K w)
        (q.kernel_antitone w) (max m Kw)
        ((q.quotientTower w).limπ (max m Kw)
          (degreewiseCompletionComponent q x w)) = Submodule.Quotient.mk b :=
      hb.symm
    have hlimL : (q.quotientTower w).limπ (max m Kw)
        (degreewiseCompletionComponent q x w) =
        (q.quotientTower w).limπ (max m Kw)
          (toLimB) := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K w)
        (q.kernel_antitone w) (max m Kw)).injective
      have h1 : (q.quotientTower w).limπ (max m Kw) toLimB =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w)
            (max m Kw) b :=
        LinearMap.congr_fun
          (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w)
            (q.kernel_antitone w) (max m Kw)) b
      rw [hb', h1, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hdiffL : (q.quotientTower w).limπ (max m Kw)
        (degreewiseCompletionComponent q x w -
          toLimB) = 0 := by
      rw [map_sub, hlimL, sub_self]
    have hdiff_filt : (degreewiseCompletionComponent q x w -
        toLimB) ∈
        (q.quotientTower w).limFiltration Kw := by
      apply (q.quotientTower w).limFiltration_antitone
        ((le_max_right m Kw).trans (Nat.le_succ _))
      rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker]
      exact hdiffL
    have hxw : (q.quotientTower w).limπ m
        (degreewiseCompletionComponent q x w) = 0 := congrFun hx w
    have hdiff_m : (q.quotientTower w).limπ m
        (degreewiseCompletionComponent q x w -
          toLimB) = 0 := by
      have hmem : (degreewiseCompletionComponent q x w -
          toLimB) ∈
          (q.quotientTower w).limFiltration (m + 1) := by
        apply (q.quotientTower w).limFiltration_antitone
          (Nat.add_le_add_right (le_max_left m Kw) 1)
        rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker]
        exact hdiffL
      rw [TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker] at hmem
      exact hmem
    have hbK : b ∈ K w m := by
      apply (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K w)
        (q.kernel_antitone w)).mp
      have h1 : (q.quotientTower w).limπ m toLimB =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) m b :=
        LinearMap.congr_fun
          (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w)
            (q.kernel_antitone w) m) b
      rw [← h1]
      have h2 : (q.quotientTower w).limπ m
            (degreewiseCompletionComponent q x w) =
          (q.quotientTower w).limπ m
            (toLimB) :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdiff_m)
      rw [hxw] at h2
      exact h2.symm
    have hbJ : (b : P) ∈ J m := (q.kernel_iff w m b).mp hbK
    obtain ⟨qq, hqval, hqG⟩ := hGP w b
    rw [← htoLimB] at hqG
    have hqqK : qq ∈ K w n := (q.kernel_iff w n qq).mpr (by
      rw [hqval]; exact hm (b : P) hbJ)
    have hqq0 : (q.quotientTower w).limπ n
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) qq) = 0 := by
      have h1 : (q.quotientTower w).limπ n
            (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) qq) =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n qq :=
        LinearMap.congr_fun
          (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w)
            (q.kernel_antitone w) n) qq
      rw [h1]
      exact (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K w)
        (q.kernel_antitone w)).mpr hqqK
    have hGdiff : (q.quotientTower w).limπ n
        (Gm w (degreewiseCompletionComponent q x w -
          toLimB)) = 0 := by
      have hd := hKw hdiff_filt
      rw [Submodule.mem_comap, TauCeti.ModuleTower.limFiltration_succ,
        LinearMap.mem_ker] at hd
      exact hd
    change (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (lift x) w) = 0
    rw [hLiftComp,
      show degreewiseCompletionComponent q x w =
        (degreewiseCompletionComponent q x w -
          toLimB) +
          toLimB from
        (sub_add_cancel _ _).symm,
      map_add, map_add, hqG, hGdiff, hqq0, add_zero]
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto lift (𝓝 x) (𝓝 (lift x))
  rw [hnhds x, hnhds (lift x), Filter.tendsto_iInf]
  intro n
  obtain ⟨m, hm⟩ := htrunc n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem m
    (Filter.preimage_mem_comap (m := trunc m) (t := {trunc m x}) (by simp))] with y hy
  change trunc m y = trunc m x at hy
  have hdiff : trunc m (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hz := hm (y - x) hdiff
  rw [map_sub, htrunc_sub, sub_eq_zero] at hz
  exact hz

end HodgeAtoms
