module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.pack
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.projective_space_cohomology_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cup_power_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.weight_one_chern_eq
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Nonvanishing on a fibre, in the cochain model used for Leray–Hirsch. -/
theorem linesFiberPowerNeZero {T A : TopCat.{0}} (i : A ⟶ T)
    (p : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (r : ℕ) (hr : 2 ≤ r) (e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ A)
    (he : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom ⟨e, e.continuous⟩) 2
        (TopCat.singularCohomologyMap i 2 p) = projectiveSpaceRationalHyperplane (r - 1))
    (l : Fin (r - 1)) :
    cohomologyMap ℚ (2 * (l.val + 1)) i
      (localTrivRationalCohomologyPowers T ((cochainModelComparison ℚ T 2).inv p) l.val) ≠ 0 := by
  let q := (cochainModelComparison ℚ T 2).inv p
  let x := localTrivRationalCohomologyPowers T q l.val
  let pA := TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) i 2 p
  have he' := he.trans ((projectiveSpaceRationalHyperplane_eq (r - 1)).trans
    (weightOneLineBundle_rationalHyperplane_eq (r - 1)).symm)
  obtain ⟨b, hb⟩ := (projectiveSpaceCohomologyTransport r (by omega) A e pA he').2
  let j : Fin r := ⟨l.val + 1, by omega⟩
  intro hz
  apply b.ne_zero j
  rw [(hb j).1]
  have hp : (cochainModelComparison ℚ T 2).hom q = p :=
    (cochainModelComparison ℚ T 2).inv_hom_id_apply p
  have h := rationalCohomologyCupOnHC_pow_comparison T q l.val
  dsimp only at h
  rw [hp] at h
  have hmap := congrArg (ordinaryCohomologyPullback ℚ i.hom) h
  rw [map_pow] at hmap
  have hleft : ordinaryCohomologyPullback ℚ i.hom
      (DirectSum.of (fun j => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * (l.val + 1)) ((cochainModelComparison ℚ T _).hom x)) = 0 := by
    refine (Stack.ordinaryCohomologyPullback_lof ℚ i _ _).trans ?_
    rw [← rationalCochainModelComparison_naturality, show cohomologyMap ℚ _ i x = 0 from hz,
      map_zero, map_zero]
  have hright : ordinaryCohomologyPullback ℚ i.hom (DirectSum.of (fun j => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) 2 p) =
      (DirectSum.of (fun j => (A.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) 2 pA : OrdinaryCohomologyRing A ℚ) :=
    Stack.ordinaryCohomologyPullback_lof ℚ i 2 p
  rw [hright] at hmap
  exact hmap.symm.trans hleft

/-- In top degree only the last Leray–Hirsch summand survives. -/
theorem linesTopSpanning {TD TZ : TopCat.{0}} (πTop : TD ⟶ TZ)
    (p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (d r : ℕ) (hr : 2 ≤ r) (m : ℕ) (U : Fin m → Set TZ)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : (⋃ i, U i) = Set.univ)
    (hTriv : ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅
        TopCat.of (U i × TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))),
      ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val)
    (hf : ∀ z : TZ, ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
        {x : TD // πTop.hom x = z},
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom ⟨e, e.continuous⟩) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p) =
        projectiveSpaceRationalHyperplane (r - 1))
    (hv : ∀ n, 2 * d < n → ∀ x : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n, x = 0)
    (η : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * (d + (r - 1)))) :
    ∃ a : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d),
      (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * (d + (r - 1))) η : OrdinaryCohomologyRing TD ℚ) =
        (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) 2 p : OrdinaryCohomologyRing TD ℚ) ^ (r - 1) *
          DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * d) ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) πTop (2 * d)).hom a) := by
  classical
  have hConn : ConnectedSpace (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) :=
    inferInstance
  have hfin : ∀ d, Module.finrank ℚ
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d) =
      if ∃ a : Fin r, d = 2 * a.val then 1 else 0 := by
    intro d
    have h1 := (cochainModelComparison ℚ
      (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d).toLinearEquiv.finrank_eq
    rw [h1, TauCeti.ComplexProjectiveSpace.finrank_singularCohomology]
    by_cases hd : ∃ a : Fin r, d = 2 * a.val
    · obtain ⟨a, rfl⟩ := hd
      have hmem : Even (2 * a.val) ∧ 2 * a.val ≤ 2 * (r - 1) :=
        ⟨⟨a.val, by ring⟩, by have := a.isLt; omega⟩
      rw [ite_eq_left hmem, ite_eq_left ⟨a, rfl⟩]
    · have hmem : ¬ (Even d ∧ d ≤ 2 * (r - 1)) := by
        intro h
        apply hd
        obtain ⟨a, rfl⟩ := h.1
        exact ⟨⟨a, by omega⟩, by ring⟩
      rw [ite_eq_right hmem, ite_eq_right hd]
  have hFinite : ∀ d, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d) := by
    intro d
    by_cases hd : ∃ a : Fin r, d = 2 * a.val
    · exact Module.finite_of_finrank_pos (by rw [hfin d]; simp [hd])
    · have hmem : ¬ (Even d ∧ d ≤ 2 * (r - 1)) := by
        intro h
        apply hd
        obtain ⟨a, rfl⟩ := h.1
        exact ⟨⟨a, by omega⟩, by ring⟩
      rw [not_and_or, Nat.not_even_iff_odd, not_le] at hmem
      have hzero := hmem.elim
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := r - 1)
          (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ))
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := r - 1)
          (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ))
      haveI := ModuleCat.subsingleton_of_isZero hzero
      haveI : Subsingleton
          (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d) :=
        ⟨fun x y => (cochainModelComparison ℚ
          (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d).toLinearEquiv.injective
          (Subsingleton.elim _ _)⟩
      exact ⟨⟨∅, by
        simp only [Finset.coe_empty, Submodule.span_empty]
        apply Eq.symm
        apply eq_bot_iff.mpr
        intro x _
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _⟩⟩
  have hPow : ∀ z : TZ, ∀ l : Fin (r - 1),
      cohomologyMap ℚ (2 * (l.val + 1))
        (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
        (localTrivRationalCohomologyPowers TD ((cochainModelComparison ℚ TD 2).inv p) l.val) ≠ 0 := by
    intro z l
    obtain ⟨e, he⟩ := hf z
    exact @linesFiberPowerNeZero TD (TopCat.of {x : TD | πTop.hom x = z})
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z})) p r hr e he l
  obtain ⟨γ, hγ⟩ := projectiveBundleFormula_surjective.pack πTop p r hr
    (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) m U hConn hFinite
    hfin hOpen hCover hTriv hPow (2 * (d + (r - 1))) η
  let j : Fin r := ⟨r - 1, by omega⟩
  rw [Finset.sum_eq_single j] at hγ
  · rw [dite_eq_left (show 2 * j.val ≤ 2 * (d + (r - 1)) by dsimp [j]; omega)] at hγ
    have liftDegree : ∀ n, n = 2 * d → ∀ x : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n, ∃ a : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) (2 * d),
        (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) n ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) πTop n).hom x) :
          OrdinaryCohomologyRing TD ℚ) =
          DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) (2 * d) ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) πTop (2 * d)).hom a) := by
      rintro _ rfl x
      exact ⟨x, rfl⟩
    let x : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
        (2 * (d + (r - 1)) - 2 * j.val) := Eq.mp (dite_eq_left (show 2 * j.val ≤ 2 * (d + (r - 1)) by
      dsimp [j]; omega)) (γ j)
    obtain ⟨a, ha⟩ := liftDegree (2 * (d + (r - 1)) - 2 * j.val) (by dsimp [j]; omega) x
    exact ⟨a, hγ.trans (congrArg (fun b => (DirectSum.of (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) 2 p :
      OrdinaryCohomologyRing TD ℚ) ^ (r - 1) * b) ha)⟩
  · intro i _ hi
    have hi' : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
    rw [dite_eq_left (show 2 * i.val ≤ 2 * (d + (r - 1)) by omega)]
    dsimp only
    let xi : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
        (2 * (d + (r - 1)) - 2 * i.val) :=
      Eq.mp (dite_eq_left (show 2 * i.val ≤ 2 * (d + (r - 1)) by omega)) (γ i)
    have hxi := hv (2 * (d + (r - 1)) - 2 * i.val) (by omega) xi
    dsimp only [xi] at hxi
    rw [hxi, map_zero, map_zero, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end HodgeAtoms
