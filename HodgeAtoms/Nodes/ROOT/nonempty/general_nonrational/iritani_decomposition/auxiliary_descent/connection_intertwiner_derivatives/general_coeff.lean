module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.degreewise_scalar_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.scalar_shift_generic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.degreewise_limit_in_mem_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

variable {R S0 M : Type} [CommRing R] [CommRing S0] [Algebra R S0] [AddCommMonoid M]
  {GS : ℤ → Submodule R S0} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
  (data : ConeBulkCompletionData R S0 GS M degM wt d)

set_option cleanup.letToHave false in
/-- Coefficient formula for a continuous linear endomorphism `E0` of a degreewise
cone-bulk completion determined on the canonical dense image by a grading- and
filtration-preserving raw map `Ψ'`: at every cone-bulk coefficient `(q, mb)` and
scalar coefficient `(j, t)`, `E0` multiplies the coefficient by the prescribed
scalar `μ q mb j t`, where the raw intertwining is through a linear map `φ0` of
the scalar ring. The second conclusion is the same identification at the level
of homogeneous quotient components. -/
theorem degreewiseCompletion_coeff_formula
    (Ψ' : ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) →ₗ[R]
      ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))
    (hgrade : ∀ w x, x ∈ data.grading w → Ψ' x ∈ data.grading w)
    (hJ : ∀ n x, x ∈ data.J n → Ψ' x ∈ data.J n)
    (E0 : degreewiseBulkCoordinateCompletion data.quotData →ₗ[R]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hE0cont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) E0)
    (hcan : ∀ p, E0 (degreewiseCompletionCanonicalMap data.quotData p) =
      degreewiseCompletionCanonicalMap data.quotData (Ψ' p))
    (σ : ℕ → ℤ → S0 →ₗ[R] R) (μ : M →
      (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) → ℕ → ℤ → R)
    (hφ : ∀ q mb, ∃ φ0 : S0 →ₗ[R] S0,
      (∀ p, coneTensorCoefficient (R := R) (S := S0) (M := M) d q mb (Ψ' p) =
        φ0 (coneTensorCoefficient (R := R) (S := S0) (M := M) d q mb p)) ∧
      ∀ j t s, σ j t (φ0 s) = μ q mb j t * σ j t s) :
    (∀ z q mb j t, σ j t (coneBulkCoefficient data q mb (E0 z)) =
      μ q mb j t * σ j t (coneBulkCoefficient data q mb z)) ∧
    (∀ z1 z2 w n,
      (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData z1 w) =
        (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData z2 w) →
      (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData (E0 z1) w) =
        (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData (E0 z2) w)) := by
  classical
  let q := data.quotData
  letI : Ring ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
    Algebra.TensorProduct.instRing
  letI : Algebra R ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
    Algebra.TensorProduct.instAlgebra
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  haveI : T2Space (degreewiseBulkCoordinateCompletion q) :=
    (degreewiseCompletionDenseRange q).1
  have hgrade' : ∀ (w : ℤ) (x : ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))),
      x ∈ data.grading w → Ψ' x ∈ data.grading (w + 0) := by
    intro w x hx
    simpa using hgrade w x hx
  obtain ⟨ψq, limMap, Φ', hψqπ', hlimMapπ', hΦof', hcomp'⟩ :=
    degreewiseCompletion_scalarShift_exists q Ψ' 0 hgrade' hJ
  -- Casts along `a = b` in the homogeneous towers, proved by substitution.
  have hcast_limπ : ∀ {a b : ℤ} (h : a = b) (s : (q.quotientTower a).lim) (n : ℕ),
      (q.quotientTower b).limπ n
          (cast (congrArg (fun u => ↥((q.quotientTower u).lim)) h) s) =
        cast (congrArg (fun u => ↥((q.quotientTower u).obj (Opposite.op n))) h)
          ((q.quotientTower a).limπ n s) := by
    intro a b h s n
    subst h
    rfl
  have hcast_quotientsπ : ∀ {a b : ℤ} (h : a = b) (n : ℕ) (y : data.grading a),
      cast (congrArg (fun u => ↥((q.quotientTower u).obj (Opposite.op n))) h)
          (TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone a) n y) =
        TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone b) n
          (cast (congrArg (fun u => ↥(data.grading u)) h) y) := by
    intro a b h n y
    subst h
    rfl
  have hcast_of : ∀ {a b : ℤ} (h : a = b) (s : (q.quotientTower a).lim),
      degreewiseCompletionOf q a s =
        degreewiseCompletionOf q b
          (cast (congrArg (fun u => ↥((q.quotientTower u).lim)) h) s) := by
    intro a b h s
    subst h
    rfl
  have hcast_comp : ∀ {a b : ℤ} (h : a = b) (x : degreewiseBulkCoordinateCompletion q),
      cast (congrArg (fun u => ↥((q.quotientTower u).lim)) h)
          (degreewiseCompletionComponent q x a) =
        degreewiseCompletionComponent q x b := by
    intro a b h x
    subst h
    rfl
  have hcast_subtype_val : ∀ {a b : ℤ} (h : a = b) (y : data.grading a),
      (cast (congrArg (fun u => ↥(data.grading u)) h) y).val = y.val := by
    intro a b h y
    subst h
    rfl
  let limMap0 : ∀ w : ℤ, (q.quotientTower w).lim → (q.quotientTower w).lim :=
    fun w t => cast (congrArg (fun u => ↥((q.quotientTower u).lim)) (add_zero w)) (limMap w t)
  let ψq0 : ∀ (w : ℤ) (n : ℕ), ↥((q.quotientTower w).obj (Opposite.op n)) →
      ↥((q.quotientTower w).obj (Opposite.op n)) :=
    fun w n y => cast (congrArg (fun u => ↥((q.quotientTower u).obj (Opposite.op n)))
      (add_zero w)) (ψq w n y)
  have hlimMapπ0 : ∀ (w : ℤ) (n : ℕ) (t : (q.quotientTower w).lim),
      (q.quotientTower w).limπ n (limMap0 w t) =
        ψq0 w n ((q.quotientTower w).limπ n t) := by
    intro w n t
    show (q.quotientTower w).limπ n
        (cast (congrArg (fun u => ↥((q.quotientTower u).lim)) (add_zero w)) (limMap w t)) =
      cast (congrArg (fun u => ↥((q.quotientTower u).obj (Opposite.op n))) (add_zero w))
        (ψq w n ((q.quotientTower w).limπ n t))
    rw [hcast_limπ (add_zero w) (limMap w t) n, hlimMapπ' w n]
  have hψqπ0 : ∀ (w : ℤ) (n : ℕ) (x : data.grading w),
      ψq0 w n (TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone w) n x) =
        TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone w) n
          ⟨Ψ' (x : _), hgrade w _ x.2⟩ := by
    intro w n x
    show cast (congrArg (fun u => ↥((q.quotientTower u).obj (Opposite.op n))) (add_zero w))
        (ψq w n (TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone w) n x)) = _
    exact (congrArg _ (hψqπ' w n x)).trans
      ((hcast_quotientsπ (add_zero w) n _).trans (by
        congr 1
        apply Subtype.ext
        exact hcast_subtype_val (add_zero w) _))
  have hΦof0 : ∀ (w : ℤ) (t : (q.quotientTower w).lim),
      Φ' (degreewiseCompletionOf q w t) = degreewiseCompletionOf q w (limMap0 w t) := by
    intro w t
    rw [hΦof' w t]
    exact hcast_of (add_zero w) (limMap w t)
  have hcomp0 : ∀ (x : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (Φ' x) w =
        limMap0 w (degreewiseCompletionComponent q x w) := by
    intro x w
    rw [← hcast_comp (add_zero w) (Φ' x), hcomp' x w]
  -- The scalar-shift map agrees with `E0` on the canonical image.
  have hΦcan : ∀ p, Φ' (degreewiseCompletionCanonicalMap q p) =
      degreewiseCompletionCanonicalMap q (Ψ' p) := by
    intro p
    let eG : (⨁ w : ℤ, data.grading w) ≃ₗ[R]
        ((S0 ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
            ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap data.grading) q.internal
    have hp : (∑ w ∈ (eG.symm p).support, ((eG.symm p w : data.grading w) : _)) = p := by
      calc (∑ w ∈ (eG.symm p).support, ((eG.symm p w : data.grading w) : _))
          = eG (∑ w ∈ (eG.symm p).support, DirectSum.of _ w (eG.symm p w)) := by
            rw [← LinearEquiv.coe_coe eG, map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            show ((eG.symm p w : data.grading w) : _) =
              DirectSum.coeLinearMap data.grading (DirectSum.of _ w (eG.symm p w))
            exact (DirectSum.coeLinearMap_of _ w (eG.symm p w)).symm
        _ = eG (eG.symm p) := by rw [DirectSum.sum_support_of]
        _ = p := LinearEquiv.apply_symm_apply eG p
    calc Φ' (degreewiseCompletionCanonicalMap q p)
        = ∑ w ∈ (eG.symm p).support,
            Φ' (degreewiseCompletionCanonicalMap q ((eG.symm p w : data.grading w) : _)) := by
          conv_lhs => rw [← hp]
          rw [map_sum, map_sum]
      _ = ∑ w ∈ (eG.symm p).support,
            degreewiseCompletionCanonicalMap q (Ψ' ((eG.symm p w : data.grading w) : _)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have h1 : degreewiseCompletionCanonicalMap q ((eG.symm p w : data.grading w) : _) =
              degreewiseCompletionOf q w
                (TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone w) (eG.symm p w)) :=
            (degreewiseCompletionCanonicalMap_of_mem q w (eG.symm p w)).trans
              (degreewiseCompletionOf_apply q w _).symm
          have h2 : degreewiseCompletionCanonicalMap q
                (Ψ' ((eG.symm p w : data.grading w) : _)) =
              degreewiseCompletionOf q w
                (TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone w)
                  ⟨Ψ' ((eG.symm p w : data.grading w) : _),
                    hgrade w _ (eG.symm p w).2⟩) :=
            (degreewiseCompletionCanonicalMap_of_mem q w
              ⟨Ψ' ((eG.symm p w : data.grading w) : _),
                hgrade w _ (eG.symm p w).2⟩).trans
              (degreewiseCompletionOf_apply q w _).symm
          calc Φ' (degreewiseCompletionCanonicalMap q ((eG.symm p w : data.grading w) : _))
              = degreewiseCompletionOf q w
                  (limMap0 w (TauCeti.ModuleTower.toLimQuotients _
                    (q.kernel_antitone w) (eG.symm p w))) := by
                rw [h1]
                exact hΦof0 w _
            _ = degreewiseCompletionOf q w
                  (TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone w)
                    ⟨Ψ' ((eG.symm p w : data.grading w) : _),
                      hgrade w _ (eG.symm p w).2⟩) := by
                congr 1
                apply TauCeti.ModuleTower.lim_ext
                intro n
                exact (hlimMapπ0 w n _).trans
                  ((congrArg _ ((TauCeti.ModuleTower.limπ_apply (q.quotientTower w) n _).trans
                    (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ n))).trans
                    ((hψqπ0 w n (eG.symm p w)).trans
                      (((TauCeti.ModuleTower.limπ_apply (q.quotientTower w) n _).trans
                        (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ n)).symm)))
            _ = degreewiseCompletionCanonicalMap q
                  (Ψ' ((eG.symm p w : data.grading w) : _)) := h2.symm
      _ = degreewiseCompletionCanonicalMap q (Ψ' p) := by
          rw [← map_sum, ← map_sum Ψ', hp]
  -- Continuity of the scalar-shift map in the degreewise topology.
  have hΦcont : Continuous Φ' := by
    have htop : degreewiseCompletionTopology q =
        ⨅ n : ℕ, TopologicalSpace.induced
          (fun (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) =>
            (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥ :=
      degreewiseCompletionTopology_eq_iInf q
    show @Continuous _ _ (degreewiseCompletionTopology q)
      (degreewiseCompletionTopology q) Φ'
    rw [htop, continuous_iInf_rng]
    intro n
    rw [continuous_induced_rng]
    have hcomp_eq : ((fun (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) =>
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∘ Φ') =
        (fun (y : ∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) (w : ℤ) =>
          ψq0 w n (y w)) ∘
          (fun (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) =>
            (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) := by
      funext x w
      simp only [Function.comp_apply]
      rw [hcomp0 x w, hlimMapπ0 w n]
    rw [hcomp_eq]
    letI : TopologicalSpace (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) := ⊥
    haveI : DiscreteTopology (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    apply Continuous.comp
    · exact continuous_of_discreteTopology
    · exact continuous_iInf_dom continuous_induced_dom
  have hdense : Dense ((degreewiseCompletionCanonicalMap q) '' Set.univ) := by
    intro x
    have hx : degreewiseLimitIn q ⊤ x := by
      intro w n
      obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep q n w
        (degreewiseCompletionComponent q x w)
      refine ⟨g, Submodule.mem_top, ?_⟩
      have h1 : (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) =
          (degreewiseCompletionComponent q x w).val n := by simp
      have h2 : (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone w) g) =
          TauCeti.ModuleTower.quotientsπ _ (q.kernel_antitone w) n g :=
        (TauCeti.ModuleTower.limπ_apply (q.quotientTower w) n _).trans
          (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ n)
      rw [h1, h2]
      apply (TauCeti.ModuleTower.quotientsObjEquiv _ (q.kernel_antitone w) n).injective
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
      exact hg
    have hmem := degreewiseLimitIn_mem_closure q ⊤ x hx
    simpa using hmem
  have hΦeq : Φ' = E0 := by
    apply LinearMap.ext
    intro x
    exact congrFun (Continuous.ext_on hdense hΦcont hE0cont (by
      rintro x ⟨p, _, rfl⟩
      rw [hΦcan p, hcan p])) x
  refine ⟨fun z q' mb j t => ?_, fun z1 z2 w n h => ?_⟩
  · obtain ⟨φ0, hfΨ, hσφ⟩ := hφ q' mb
    have h1 := degreewiseCompletion_scalarShift_levelLift q Ψ' 0
      (fun w g => by simpa using hgrade w (g : _) g.2) ψq hψqπ'
      limMap hlimMapπ' Φ' hΦof' (coneBulkCoefficientLevel wt q' mb)
      (coneTensorCoefficient (R := R) (S := S0) (M := M) d q' mb)
      (coneTensorCoefficient_eq_zero_of_mem data q' mb) φ0 hfΨ z
    rw [hΦeq] at h1
    rw [coneBulkCoefficient_eq_levelLift data q' mb (E0 z),
      coneBulkCoefficient_eq_levelLift data q' mb z, h1, hσφ j t]
  · rw [← hΦeq, hcomp0 z1 w, hcomp0 z2 w, hlimMapπ0 w n, hlimMapπ0 w n, h]

end HodgeAtoms
