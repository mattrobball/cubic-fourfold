module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.def.qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.def.qrr_admissible_completion.degreewise_level_alg_hom

public section

open scoped DirectSum Topology

namespace HodgeAtoms

/-- A linear map shifting degree by `c` and sending each filtration level `n + s` into
level `n` extends to a continuous linear map on the degreewise completion, intertwining
the canonical map with the original map. -/
@[blueprint "degreewise_completion_shifted_linear_extension"]
theorem degreewiseCompletion_shiftedLinearExtension_exists
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (f : P →ₗ[R] P) (c : ℤ) (s : ℕ)
    (hf_grade : ∀ (w : ℤ) (x : P), x ∈ G w → f x ∈ G (w + c))
    (hf_filt : ∀ (n : ℕ) (x : P), x ∈ J (n + s) → f x ∈ J n) :
    ∃ L : degreewiseBulkCoordinateCompletion q →ₗ[R] degreewiseBulkCoordinateCompletion q,
      @Continuous _ _ (degreewiseCompletionTopology q)
        (degreewiseCompletionTopology q) L ∧
      ∀ x : P, L (degreewiseCompletionCanonicalMap q x) =
        degreewiseCompletionCanonicalMap q (f x) := by
  let fw : ∀ w : ℤ, G w →ₗ[R] G (w + c) :=
    fun w => LinearMap.codRestrict (G (w + c)) (f ∘ₗ (G w).subtype)
      (fun x => hf_grade w (x : P) x.2)
  have hfw_apply : ∀ (w : ℤ) (x : G w), ((fw w x : G (w + c)) : P) = f (x : P) :=
    fun w x => rfl
  have hwit_le : ∀ (w : ℤ) (n : ℕ), K w (n + s) ≤ (K (w + c) n).comap (fw w) := by
    intro w n x hx
    have hxJ : (x : P) ∈ J (n + s) := (q.kernel_iff w (n + s) x).mp hx
    have hfxJ : f (x : P) ∈ J n := hf_filt n (x : P) hxJ
    have hmem : fw w x ∈ K (w + c) n :=
      (q.kernel_iff (w + c) n (fw w x)).mpr (by rw [hfw_apply]; exact hfxJ)
    exact hmem
  have hwit : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K w m ≤ (K (w + c) n).comap (fw w) :=
    fun w n => ⟨n + s, hwit_le w n⟩
  let limFw : ∀ w : ℤ, (q.quotientTower w).lim →ₗ[R] (q.quotientTower (w + c)).lim :=
    fun w => TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
      (q.kernel_antitone (w + c)) (fw w) (hwit w)
  have hlimFw_eq : ∀ (w : ℤ) (t : (q.quotientTower w).lim),
      limFw w t = TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
        (q.kernel_antitone (w + c)) (fw w) (hwit w) t :=
    fun w t => rfl
  let L : degreewiseBulkCoordinateCompletion q →ₗ[R] degreewiseBulkCoordinateCompletion q :=
    DirectSum.toModule R ℤ _ (fun w => degreewiseCompletionOf q (w + c) ∘ₗ limFw w)
  have hLof : ∀ (w : ℤ) (t : (q.quotientTower w).lim),
      L (degreewiseCompletionOf q w t) =
        degreewiseCompletionOf q (w + c) (limFw w t) := by
    intro w t
    exact DirectSum.toModule_lof (M := fun u => ↥((q.quotientTower u).lim))
      (N := ↑(degreewiseBulkCoordinateCompletion q))
      (φ := fun w => degreewiseCompletionOf q (w + c) ∘ₗ limFw w) R w t
  have hLof_of : ∀ (w : ℤ) (t : (q.quotientTower w).lim),
      L (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w t) =
        DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w + c) (limFw w t) := by
    intro w t
    have h1 : L (DirectSum.lof R ℤ (fun u => ↥((q.quotientTower u).lim)) w t) =
        DirectSum.lof R ℤ (fun u => ↥((q.quotientTower u).lim)) (w + c) (limFw w t) :=
      hLof w t
    rwa [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h1
  have hcomp_self : ∀ (u : ℤ) (t : (q.quotientTower u).lim),
      degreewiseCompletionComponent q (degreewiseCompletionOf q u t) u = t := by
    intro u t
    rw [degreewiseCompletionComponent_eq_apply]
    show ((DirectSum.lof R ℤ (fun u => ↥((q.quotientTower u).lim)) u) t) u = t
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    exact dite_eq_left rfl
  have hcomp_ne : ∀ (u v : ℤ) (t : (q.quotientTower u).lim), v ≠ u →
      degreewiseCompletionComponent q (degreewiseCompletionOf q u t) v = 0 := by
    intro u v t hv
    rw [degreewiseCompletionComponent_eq_apply]
    show ((DirectSum.lof R ℤ (fun u => ↥((q.quotientTower u).lim)) u) t) v = 0
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    exact dite_eq_right (Ne.symm hv)
  have hcomp_zero : ∀ w : ℤ,
      degreewiseCompletionComponent q (0 : degreewiseBulkCoordinateCompletion q) w = 0 := by
    intro w
    rw [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.zero_apply w
  have hcomp_add : ∀ (a b : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (a + b) w =
        degreewiseCompletionComponent q a w + degreewiseCompletionComponent q b w := by
    intro a b w
    rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
      degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.add_apply _ _ _
  have hcomp : ∀ (x : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (L x) (w + c) =
        limFw w (degreewiseCompletionComponent q x w) := by
    intro x
    induction x using degreewiseCompletion_induction q with
    | h0 =>
      intro w
      rw [map_zero, hcomp_zero, hcomp_zero, map_zero]
    | hadd a b ha hb =>
      intro w
      rw [map_add, hcomp_add, hcomp_add, ha w, hb w, map_add]
    | hof u t =>
      intro w
      rw [hLof]
      by_cases h : u = w
      · subst h
        rw [hcomp_self, hcomp_self]
      · rw [hcomp_ne (u + c) (w + c) (limFw u t) (by omega),
          hcomp_ne u w t (Ne.symm h), map_zero]
  have hinter : ∀ x : P, L (degreewiseCompletionCanonicalMap q x) =
      degreewiseCompletionCanonicalMap q (f x) := by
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
        rw [he]
        have s1 : L (degreewiseCompletionCanonicalMap q (g : P)) =
            L (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g)) :=
          congrArg L (degreewiseCompletionCanonicalMap_of_mem q w g)
        have s2 : L (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g)) =
            DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w + c)
              (limFw w (TauCeti.ModuleTower.toLimQuotients (K w)
                (q.kernel_antitone w) g)) :=
          hLof_of w _
        have s3 : DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w + c)
              (limFw w (TauCeti.ModuleTower.toLimQuotients (K w)
                (q.kernel_antitone w) g)) =
            DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w + c)
              (TauCeti.ModuleTower.toLimQuotients (K (w + c))
                (q.kernel_antitone (w + c)) (fw w g)) := by
          congr 1
          exact (hlimFw_eq w _).trans
            (TauCeti.ModuleTower.limQuotientsMap_toLimQuotients
              (q.kernel_antitone w) (q.kernel_antitone (w + c)) (fw w) (hwit w) g)
        have s4 : DirectSum.of (fun u => ↥((q.quotientTower u).lim)) (w + c)
              (TauCeti.ModuleTower.toLimQuotients (K (w + c))
                (q.kernel_antitone (w + c)) (fw w g)) =
            degreewiseCompletionCanonicalMap q (f (g : P)) :=
          (degreewiseCompletionCanonicalMap_of_mem q (w + c) (fw w g)).symm.trans
            (congrArg (degreewiseCompletionCanonicalMap q) (hfw_apply w g))
        exact s1.trans (s2.trans (s3.trans s4))
    | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  refine ⟨L, ?_, hinter⟩
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let trunc (n : ℕ) (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) :=
    (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)
  have htrunc_sub : ∀ n (x y : degreewiseBulkCoordinateCompletion q),
      trunc n (x - y) = trunc n x - trunc n y := by
    intro n x y
    funext w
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
  have htrunc : ∀ n (x : degreewiseBulkCoordinateCompletion q),
      trunc (n + s) x = 0 → trunc n (L x) = 0 := by
    intro n x hx
    funext v
    have hv : v = (v - c) + c := (sub_add_cancel v c).symm
    change (q.quotientTower v).limπ n
        (degreewiseCompletionComponent q (L x) v) = 0
    rw [hv, hcomp x (v - c), hlimFw_eq]
    have hπ := TauCeti.ModuleTower.limπ_limQuotientsMap
      (q.kernel_antitone (v - c)) (q.kernel_antitone ((v - c) + c)) (fw (v - c))
      (hwit (v - c)) (hwit_le (v - c) n) (b := (0 : G (v - c))) (by
        rw [map_zero]
        exact (congrFun hx (v - c)).symm)
    change ((TauCeti.ModuleTower.quotients (K ((v - c) + c))
        (q.kernel_antitone ((v - c) + c))).limπ n)
      (TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone (v - c))
        (q.kernel_antitone ((v - c) + c)) (fw (v - c)) (hwit (v - c))
        (degreewiseCompletionComponent q x (v - c))) = 0
    simpa using hπ
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto L (𝓝 x) (𝓝 (L x))
  rw [hnhds x, hnhds (L x), Filter.tendsto_iInf]
  intro n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem (n + s)
    (Filter.preimage_mem_comap (m := trunc (n + s)) (t := {trunc (n + s) x}) (by simp))]
    with y hy
  change trunc (n + s) y = trunc (n + s) x at hy
  have hdiff : trunc (n + s) (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hz := htrunc n (y - x) hdiff
  rw [map_sub, htrunc_sub, sub_eq_zero] at hz
  exact hz

end HodgeAtoms
