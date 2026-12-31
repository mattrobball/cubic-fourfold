module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_self_intersection_degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_open_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_cap_bridge
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

@[expose] public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Self-intersection formula for a closed embedding of even real codimension `c`.

Let `D` and `B` be compact Hausdorff topological manifolds of dimensions `nD` and `nB = nD + c` for an even natural number `c`,
with Tau Ceti homological orientations `oD`, `oB`, and let `j : D → B` be a closed embedding.
Write `H^a(-; ℚ) = 0` for `a < 0`, `j_*` for the oriented Gysin map
`complexOrientedGysinPushforward` (degree `+c`), `j^*` for restriction, and
`e = j^*(j_*(1)) ∈ H^c(D; ℚ)`, where `1 ∈ H⁰(D; ℚ)` is the constant class (dual of the
augmentation `H₀(D; ℚ) → ℚ`). Then for every integer `m` and every `x ∈ H^m(D; ℚ)`,
`j^*(j_*(x)) = x ∪ e` in `H^{m+c}(D; ℚ)`, where `∪` is `rationalCohomologyCupOnHC`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_self_intersection"]
theorem codim_two_gysin_self_intersection
    (nD nB c : ℕ) (hc : Even c) (hn : nD + c = nB)
    (D B : Type) [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin nB → ℝ) B] [CompactSpace B]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oB : TauCeti.HomologicalOrientation B (Fin nB → ℝ) nB)
    (j : TopCat.of D ⟶ TopCat.of B) (hj : Topology.IsClosedEmbedding j) :
    let TD : TopCat.{0} := TopCat.of D
    let Hq (T : TopCat.{0}) (m : ℤ) : ModuleCat ℚ :=
      if _h : 0 ≤ m then Cohomology ℚ T m.toNat else ModuleCat.of ℚ PUnit
    let pullMap {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (m : ℤ) :
        (Hq T₂ m : Type) →ₗ[ℚ] (Hq T₁ m : Type) :=
      if hm : 0 ≤ m then
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom.comp
          ((cohomologyMap ℚ m.toNat f).comp
            (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom)
      else 0
    let one : Cohomology ℚ TD 0 := AlgebraicTopology.Singular.cohomologyUnitZero ℚ TD
    let e : Cohomology ℚ TD c :=
      cohomologyMap ℚ c j
        (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j 0 c (by omega) one)
    let mulRight (e' : Cohomology ℚ TD c) (a b : ℤ) (hab : a + c = b) (x : (Hq TD a : Type)) :
        (Hq TD b : Type) :=
      if ha : 0 ≤ a then
        let xa : Cohomology ℚ TD a.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ha)).hom x
        let hb : 0 ≤ b := by omega
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hb).symm).hom
          (Eq.mp (congrArg (fun i => (Cohomology ℚ TD i : Type)) (by omega))
            (rationalCohomologyCupOnHC TD a.toNat c xa e'))
      else 0
    ∀ (m t : ℤ) (ht : m - ((nD : ℤ) - (nB : ℤ)) = t) (x : (Hq TD m : Type)),
      pullMap j t ((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq (TopCat.of B)) ht)).hom
          (complexOrientedGysinPushforward ℚ nD nB D B oD oB j m x)) =
        mulRight e m t (by omega) x := by
  open scoped MonoidalCategory in
  refine codim_two_self_intersection_degree_transport nD nB c hc hn D B oD oB j hj ?_
  intro a x
  show cohomologyMap ℚ (a + c) j
        (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a (a + c) (by omega) x) =
      rationalCohomologyCupOnHC (TopCat.of D) a c x
        (cohomologyMap ℚ c j
          (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j 0 c (by omega)
            (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D))))
  by_cases ha : a ≤ nD
  swap
  · have hsub : Subsingleton (Cohomology ℚ (TopCat.of D) (a + c) : Type) := by
      have hfin : Module.finrank ℝ (Fin nD → ℝ) = nD := Module.finrank_fin_fun ℝ
      have hH : Subsingleton (Homology ℚ (TopCat.of D) (a + c) : Type) :=
        ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_singularHomology_of_lt (Λ := ℚ) (N := ModuleCat.of ℚ ℚ)
            (n := nD) (M := D) (E := Fin nD → ℝ) (k := a + c) hfin (by omega))
      have hdual : Subsingleton (Module.Dual ℚ (Homology ℚ (TopCat.of D) (a + c))) :=
        ⟨fun φ ψ => LinearMap.ext fun z => by rw [hH.elim z 0, map_zero, map_zero]⟩
      exact (cohomologyEquivDualHomology ℚ (TopCat.of D) (a + c)).toEquiv.subsingleton
    exact Subsingleton.elim _ _
  have hinv : ∀ (T : TopCat.{0}) (n : ℕ) (w : Cohomology ℚ T n),
      (cochainModelComparison ℚ T n).inv (rationalCohomologyTauCetiEquiv T n w) = w := by
    intro T n w
    rw [rationalCohomologyTauCetiEquiv_apply]
    exact Iso.hom_inv_id_apply (cochainModelComparison ℚ T n) w
  have hD : ∀ (p q : ℕ) (h : p + q = nD) (w : Cohomology ℚ (TopCat.of D) p),
      capFundamentalClass ℚ nD D oD p q h w =
        ((TopCat.of D).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nD h (rationalCohomologyTauCetiEquiv _ p w))
          (oD.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ) := by
    intro p q h w
    refine Eq.trans ?_ (codim_two_cap_bridge nD D oD p q h
      (rationalCohomologyTauCetiEquiv (TopCat.of D) p w)).symm
    rw [hinv]
  have hB : ∀ (p q : ℕ) (h : p + q = nB) (w : Cohomology ℚ (TopCat.of B) p),
      ((TopCat.of B).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q nB h (rationalCohomologyTauCetiEquiv _ p w))
          (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ) =
        capFundamentalClass ℚ nB B oB p q h w := by
    intro p q h w
    refine (codim_two_cap_bridge nB B oB p q h
      (rationalCohomologyTauCetiEquiv (TopCat.of B) p w)).trans ?_
    rw [hinv]
  have hone : rationalCohomologyTauCetiEquiv (TopCat.of D) 0
        (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D)) =
      TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of D) := by
    rw [← cochainModelComparison_symm_singularCohomologyZeroOne ℚ (TopCat.of D),
      rationalCohomologyTauCetiEquiv_apply]
    exact Iso.inv_hom_id_apply (cochainModelComparison ℚ (TopCat.of D) 0) _
  obtain ⟨V, i, f, r, zV, hfi, hfr, hz, hy⟩ :=
    codim_two_open_gysin nD nB c hc hn D B oB j.hom hj
      (oD.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ)
  have hz' := hz (rationalCohomologyTauCetiEquiv (TopCat.of B) c
    (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j 0 c (by omega)
      (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D)))) (by
    refine (hB c nD (by omega) _).trans ?_
    refine (complexOrientedGysinPushforwardNat_cap ℚ nD nB D B oD oB j 0 c (by omega)
      (Nat.zero_le nD) _).trans ?_
    refine congrArg (homologyMap ℚ nD j) ((hD 0 nD (by omega) _).trans ?_)
    rw [hone, TopCat.singularCohomologyZeroOne_def, ← MonoidalCategory.unitors_equal]
    exact ConcreteCategory.congr_hom
      (TauCeti.singularCap_unit (X := TopCat.of D) ℚ (𝟙_ (ModuleCat.{0} ℚ)) nD)
      (oD.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ))
  have hy' := hy a ha (rationalCohomologyTauCetiEquiv (TopCat.of D) a x)
    (rationalCohomologyTauCetiEquiv (TopCat.of B) (a + c)
      (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a (a + c) (by omega) x)) (by
    refine (hB (a + c) (nD - a) (by omega) _).trans ?_
    refine (complexOrientedGysinPushforwardNat_cap ℚ nD nB D B oD oB j a (a + c) (by omega)
      ha x).trans ?_
    exact congrArg (homologyMap ℚ (nD - a) j) (hD a (nD - a) (by omega) x))
  have hj' : j = f ≫ i := hfi.symm
  have hpull : ∀ (n : ℕ)
      (w : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) n),
      TopCat.singularCohomologyMap j n w =
        TopCat.singularCohomologyMap f n (TopCat.singularCohomologyMap i n w) := by
    intro n w
    rw [hj']
    have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) f i n) w
    simpa only [ConcreteCategory.comp_apply] using h
  have hret : ∀ w : (TopCat.of D).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ)) a,
      TopCat.singularCohomologyMap f a (TopCat.singularCohomologyMap r a w) = w := by
    intro w
    have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ) (M := 𝟙_ (ModuleCat.{0} ℚ)) f r a) w
    simp only [ConcreteCategory.comp_apply] at h
    rw [hfr] at h
    simpa using h.symm
  apply (rationalCohomologyTauCetiEquiv (TopCat.of D) (a + c)).injective
  refine (rationalCohomologyTauCetiEquiv_naturality j (a + c) _).trans ?_
  refine Eq.trans ?_ (rationalCohomologyTauCetiEquiv_cup (TopCat.of D) a c x _).symm
  rw [rationalCohomologyTauCetiEquiv_naturality]
  have hu : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom :=
    MonoidalCategory.unitors_equal
  show TopCat.singularCohomologyMap j (a + c) _ =
    (TopCat.of D).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a c (a + c) rfl
      (rationalCohomologyTauCetiEquiv (TopCat.of D) a x) (TopCat.singularCohomologyMap j c _)
  rw [hu, hpull, hpull, hy', hz', ← TopCat.singularCup_naturality, hret]

end HodgeAtoms
