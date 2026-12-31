module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_term_gysin_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_term_pullback_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.fixed_oriented_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.orientation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.connected_complex_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Mathlib.Algebra.Module.Rat
import Hironaka.Scheme.Resolution.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Hironaka.Scheme.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

local notation "HDℂ" X:max => fun n : ℕ =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of X) n : Type)

/-- Transfer of a rational exceptional self-intersection formula to complex Betti
cohomology: if, for every rational class `β` on `Z`, the restriction along `j` of the rational
oriented Gysin pushforward of `p^ℓ ∪ π^* β` is `u` times `p^(ℓ+1) ∪ π^* β`, and the complex
class `pC` is the complexification of `pQ`, then for every complex class `c` on `Z` the same
identity holds in complex Betti cohomology with scalar `(u : ℂ)`, provided the rational
homology of `Z` is finite dimensional. -/
private theorem selfIntersection_complexify_of_rational
    {D B Z : Type} [TopologicalSpace D] [T2Space D] [TopologicalSpace B] [T2Space B]
    [TopologicalSpace Z] {dR nR : ℕ} [ChartedSpace (Fin dR → ℝ) D]
    [ChartedSpace (Fin nR → ℝ) B] [CompactSpace D] [CompactSpace B]
    (oD : TauCeti.HomologicalOrientation D (Fin dR → ℝ) dR)
    (oB : TauCeti.HomologicalOrientation B (Fin nR → ℝ) nR)
    (hdim : nR = dR + 2)
    (j : TopCat.of D ⟶ TopCat.of B) (π : TopCat.of D ⟶ TopCat.of Z)
    (pQ : Cohomology ℚ (TopCat.of D) 2)
    (pC : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hclass : rationalToComplexCohomology (TopCat.of D) 2
      ((cochainModelComparison ℚ (TopCat.of D) 2).hom pQ) = pC)
    (hfinZ : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Z)).homology m))
    (u : ℚ) (ℓ k t : ℕ) (hk : k = t - 2 * ℓ - 2) (hkt : 2 * ℓ + 2 ≤ t)
    (hrat : ∀ β : Cohomology ℚ (TopCat.of Z) (t - 2 * ℓ - 2),
      let pPow : ∀ s : ℕ, Cohomology ℚ (TopCat.of D) (2 * (s + 1)) :=
        fun s => Nat.rec (motive := fun s => Cohomology ℚ (TopCat.of D) (2 * (s + 1))) pQ
          (fun s prev => rationalCohomologyCupOnHC (TopCat.of D) (2 * (s + 1)) 2 prev pQ) s
      let gysin (γ : Cohomology ℚ (TopCat.of D) (t - 2)) : Cohomology ℚ (TopCat.of B) t :=
        Eq.mp (by
            have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
            have htarget : (0 : ℤ) ≤ (t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ)) := by omega
            have hout : (((t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ))).toNat) = t := by omega
            simp only [dite_eq_left htarget, hout])
          (complexOrientedGysinPushforward ℚ dR nR D B oD oB j (t - 2 : ℤ)
            (Eq.mp (by
              have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
              have hin : ((t - 2 : ℤ).toNat) = t - 2 := by omega
              simp only [dite_eq_left hm, hin]) γ))
      let d := t - 2 * ℓ - 2
      let βD : Cohomology ℚ (TopCat.of D) d := cohomologyMap ℚ d π β
      let classOnD : Cohomology ℚ (TopCat.of D) (t - 2) :=
        if hl : ℓ = 0 then
          Eq.mp (by
            have hd : d = t - 2 := by dsimp [d]; omega
            rw [hd]) βD
        else
          let pow : Cohomology ℚ (TopCat.of D) (2 * ℓ) :=
            Eq.mp (by
              have hl0 : 1 ≤ ℓ := by omega
              have : 2 * ((ℓ - 1) + 1) = 2 * ℓ := by omega
              exact congrArg (fun j => (Cohomology ℚ (TopCat.of D) j : Type)) this)
              (pPow (ℓ - 1))
          Eq.mp (by
            have hcup : 2 * ℓ + d = t - 2 := by dsimp [d]; omega
            exact congrArg (fun j => (Cohomology ℚ (TopCat.of D) j : Type)) hcup)
            (rationalCohomologyCupOnHC (TopCat.of D) (2 * ℓ) d pow βD)
      let nextClass : Cohomology ℚ (TopCat.of D) t :=
        Eq.mp (congrArg (fun j => (Cohomology ℚ (TopCat.of D) j : Type))
          (by dsimp [d]; omega : 2 * (ℓ + 1) + d = t))
          (rationalCohomologyCupOnHC (TopCat.of D) (2 * (ℓ + 1)) d (pPow ℓ) βD)
      cohomologyMap ℚ t j (gysin classOnD) = u • nextClass)
    (c : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    TopCat.singularCohomologyMap j (2 * ℓ + k + 2)
        (bettiOrientedGysinPushforward ℂ dR nR D B oD oB j (2 * ℓ + k) (2 * ℓ + k + 2)
          (by omega)
          ((TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
            ((λ_ (ModuleCat.of ℂ ℂ)).hom) (2 * ℓ) k (2 * ℓ + k) rfl
            ((singularCohomologyCupPower (TopCat.of D) pC).1 ℓ)
            (TopCat.singularCohomologyMap π k c))) =
      (u : ℂ) • (TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
          ((λ_ (ModuleCat.of ℂ ℂ)).hom) (2 * (ℓ + 1)) k (2 * ℓ + k + 2) (by omega)
          ((singularCohomologyCupPower (TopCat.of D) pC).1 (ℓ + 1))
          (TopCat.singularCohomologyMap π k c) := by
  subst hk
  classical
  let HDC : ℕ → Type := fun i =>
    (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i
  let HBC : ℕ → Type := fun i =>
    (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i
  let kk : ℕ := t - 2 * ℓ - 2
  let pPowC := (singularCohomologyCupPower (TopCat.of D) pC).1
  let L1 : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) kk →ₗ[ℂ]
      HDC (2 * ℓ + kk + 2) :=
    (TopCat.singularCohomologyMap j (2 * ℓ + kk + 2)).hom ∘ₗ
      (bettiOrientedGysinPushforward ℂ dR nR D B oD oB j (2 * ℓ + kk) (2 * ℓ + kk + 2)
        (by omega)) ∘ₗ
      ((TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
        ((λ_ (ModuleCat.of ℂ ℂ)).hom) (2 * ℓ) kk (2 * ℓ + kk) rfl (pPowC ℓ)) ∘ₗ
      (TopCat.singularCohomologyMap π kk).hom
  let L2 : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) kk →ₗ[ℂ]
      HDC (2 * ℓ + kk + 2) :=
    ((TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
        ((λ_ (ModuleCat.of ℂ ℂ)).hom) (2 * (ℓ + 1)) kk (2 * ℓ + kk + 2) (by omega)
        (pPowC (ℓ + 1))) ∘ₗ
      (TopCat.singularCohomologyMap π kk).hom
  suffices key : ∀ β : Cohomology ℚ (TopCat.of Z) kk,
      L1 (rationalToComplexCohomology (TopCat.of Z) kk
          ((cochainModelComparison ℚ (TopCat.of Z) kk).hom β)) =
        (u : ℂ) • L2 (rationalToComplexCohomology (TopCat.of Z) kk
          ((cochainModelComparison ℚ (TopCat.of Z) kk).hom β)) by
    have hgen : L1 c = (u : ℂ) • L2 c := by
      obtain ⟨w, rfl⟩ := (hodgeRationalTensorComplexEquiv (TopCat.of Z) kk hfinZ).surjective c
      induction w using TensorProduct.inductionOn with
      | tmul z β =>
        rw [hodgeRationalTensorComplexEquiv_tmul, map_smul, map_smul, key, smul_comm]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
    exact hgen
  intro β
  have hr := hrat β
  have hpull1 := exceptionalTermPullbackPowers (π := π) pQ pC hclass ℓ (t - 2 * ℓ - 2) t rfl
    hkt β
  have hpull2 := exceptionalTermPullbackPowers (π := π) pQ pC hclass (ℓ + 1) (t - 2 * ℓ - 2)
    (t + 2) (by omega) (by omega) β
  have hgysAll := fun γ => exceptionalTermGysinPushforward oD oB hdim j t (by omega) γ
  dsimp only at hr hpull1 hpull2 hgysAll
  rw [dite_eq_right (show ℓ + 1 ≠ 0 by omega)] at hpull2
  have hnat : ∀ y : Cohomology ℚ (TopCat.of B) t,
      rationalToComplexCohomology (TopCat.of D) t
          ((cochainModelComparison ℚ (TopCat.of D) t).hom (cohomologyMap ℚ t j y)) =
        (TopCat.singularCohomologyMap j t).hom
          (rationalToComplexCohomology (TopCat.of B) t
            ((cochainModelComparison ℚ (TopCat.of B) t).hom y)) := by
    intro y
    rw [rationalCochainModelComparison_naturality, rationalToComplexCohomology_naturality]
  have hsmul : ∀ x : Cohomology ℚ (TopCat.of D) t,
      rationalToComplexCohomology (TopCat.of D) t
          ((cochainModelComparison ℚ (TopCat.of D) t).hom (u • x)) =
        (u : ℂ) • (rationalToComplexCohomology (TopCat.of D) t
          ((cochainModelComparison ℚ (TopCat.of D) t).hom x) :
            (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t) := by
    intro x
    let _ : Module ℚ ((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) t) := Module.compHom _ (algebraMap ℚ ℂ)
    rw [map_smul, map_rat_smul]
    exact congrArg (fun z : ℂ => z • (rationalToComplexCohomology (TopCat.of D) t
      ((cochainModelComparison ℚ (TopCat.of D) t).hom x) :
        (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t))
      (eq_ratCast (algebraMap ℚ ℂ) u)
  have castJ : ∀ (b b' : ℕ) (hb : b = b')
      (y : (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b),
      Eq.mp (congrArg (HDℂ D) hb) ((TopCat.singularCohomologyMap j b).hom y) =
        (TopCat.singularCohomologyMap j b').hom (Eq.mp (congrArg (HDℂ B) hb) y) := by
    intro b b' hb y
    subst hb
    rfl
  have castG : ∀ (a b a' b' : ℕ) (ha : a = a') (hb : b = b') (h : a + nR = b + dR)
      (h' : a' + nR = b' + dR)
      (x : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a),
      Eq.mp (congrArg (HDℂ B) hb) (bettiOrientedGysinPushforward ℂ dR nR D B oD oB j a b h x) =
        bettiOrientedGysinPushforward ℂ dR nR D B oD oB j a' b' h'
          (Eq.mp (congrArg (HDℂ D) ha) x) := by
    intro a b a' b' ha hb h h' x
    subst ha
    subst hb
    rfl
  have castCup : ∀ (i i' k₁ k₂ : ℕ) (hk : k₁ = k₂) (h₁ : i + i' = k₁) (h₂ : i + i' = k₂)
      (x : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)
      (y : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i'),
      Eq.mp (congrArg (HDℂ D) hk)
          ((TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
            ((λ_ (ModuleCat.of ℂ ℂ)).hom) i i' k₁ h₁ x y) =
        (TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
          ((λ_ (ModuleCat.of ℂ ℂ)).hom) i i' k₂ h₂ x y := by
    intro i i' k₁ k₂ hk h₁ h₂ x y
    subst hk
    rfl
  have castSmul : ∀ (a b : ℕ) (h : a = b) (z : ℂ)
      (x : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a),
      Eq.mp (congrArg (HDℂ D) h) (z • x) = z • Eq.mp (congrArg (HDℂ D) h) x := by
    intro a b h z x
    subst h
    rfl
  have castInj : ∀ (a b : ℕ) (h : a = b)
      (x y : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a),
      Eq.mp (congrArg (HDℂ D) h) x = Eq.mp (congrArg (HDℂ D) h) y → x = y := by
    intro a b h x y hxy
    subst h
    exact hxy
  have hT : 2 * ℓ + (t - 2 * ℓ - 2) + 2 = t := by omega
  have h2 : 2 * ℓ + (t - 2 * ℓ - 2) = t - 2 := by omega
  apply castInj _ _ hT
  simp only [L1, L2, LinearMap.comp_apply]
  rw [castJ _ _ hT, castG _ _ (t - 2) t h2 hT _ (by omega), ← hpull1, ← hgysAll, ← hnat, hr,
    hsmul, castSmul]
  rw [castCup _ _ _ t hT _ (by omega)]
  congr 1
  exact hpull2.trans (castCup (2 * (ℓ + 1)) (t - 2 * ℓ - 2) _ t (by omega) rfl (by omega) _ _)
  show 2 * ℓ + (t - 2 * ℓ - 2) + 2 = t
  omega

/-- Self-intersection for the exceptional Gysin classes: restriction to `D` of
the Gysin pushforward of `p^ℓ ∪ π^* c_Z,m` is a nonzero scalar multiple of
`p^(ℓ+1) ∪ π^* c_Z,m`. The scalar is independent of `ℓ` and `m`. No further
identification of the scalar is asserted in this formal statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.candidateExceptional_selfIntersection"]
lemma candidateExceptional_selfIntersection
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsGrothendieckProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hI : I ≠ ⊥)
    {ιZ : Type} (degZ : ιZ → ℕ)
    (cZ : (m : ιZ) → (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degZ m))
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hCompactD : CompactSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (chartD : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (oD : @TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))) (Fin (2 * (n - 1)) → ℝ)
      inferInstance hT2D inferInstance inferInstance inferInstance chartD
      (2 * (n - 1)))
    (hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (chartB : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ)
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (oB : @TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))) (Fin (2 * (n - 1 + 1)) → ℝ)
      inferInstance hT2B inferInstance inferInstance inferInstance chartB (2 * (n - 1 + 1))) :
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by
        dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ CategoryTheory.Limits.pullback.snd I.blowUpπ I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD]
      have hπ : πSch ≫ I.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
      calc
        πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let p : TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      ordinaryExceptionalHyperplaneClass fX n r I hrn hT2D hSCD
    let pPow : (k : ℕ) → TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k) :=
      (singularCohomologyCupPower TD p).1
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ (ℓ : Fin (r - 1)) (m : ιZ),
      TopCat.singularCohomologyMap jTop (2 * ℓ.val + degZ m + 2)
          ((@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
              (ComplexPoint YD) (ComplexPoint YB)
              inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
              oD oB jTop (2 * ℓ.val + degZ m) (2 * ℓ.val + degZ m + 2) (by omega))
            (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
              (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl (pPow ℓ.val)
              (TopCat.singularCohomologyMap πTop (degZ m) (cZ m)))) =
        ε • (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * (ℓ.val + 1)) (degZ m) (2 * ℓ.val + degZ m + 2) (by omega) (pPow (ℓ.val + 1))
          (TopCat.singularCohomologyMap πTop (degZ m) (cZ m))) := by
  intro YZ YD YB jOver πSch πOver TZ TD TB jTop πTop p pPow
  classical
  -- HodgeConjecture projectivity of `fX`, from Grothendieck projectivity over `Spec ℂ`.
  let hSpecAlg : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom (𝟙 (Spec (CommRingCat.of ℂ))) inferInstance inferInstance
  have : IsProjective hSpecAlg.hom :=
    complexSpecIdentity_isProjective
  have hProjX : IsProjective fX :=
    hironakaGrothendieckProjectiveToHC hSpecAlg fX
  -- Codimension from the two relative dimensions.
  have hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r := by
    have h1 := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := fX) (n := n)
    have h2 := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := I.subschemeι ≫ fX) (n := n - r)
    rw [h1, h2]
    exact_mod_cast (Nat.sub_add_cancel hrn).symm
  -- Finite dimensionality of the rational homology of `Z(ℂ)`.
  have : IsProjective YZ.hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  have hSmoothZ : SmoothOfRelativeDimension (n - r) YZ.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  have hfinZ : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TZ).homology k) := by
    intro k
    have : T2Space (ComplexPoint YZ) :=
      IsProjective.complexPoint_t2Space (X := YZ)
    have : CompactSpace (ComplexPoint YZ) :=
      IsProjective.complexPoint_compactSpace (X := YZ)
    have hman : IsManifold (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) ⊤
        (ComplexPoint YZ) := by
      have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin (n - r) → ℂ)) ⊤
          (ComplexPoint YZ) :=
        ComplexPoint.isManifold_omega YZ (n - r)
      exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
    exact finiteDimensional_singularHomology_of_compactManifold
      (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) k (ComplexPoint YZ)
  -- The rational hyperplane class and its complexification.
  have hSmoothD : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  have : T2Space (ComplexPoint YD) := hT2D
  have : SecondCountableTopology (ComplexPoint YD) := hSCD
  have : CompactSpace (ComplexPoint YD) := hCompactD
  have : T2Space (ComplexPoint YB) := hT2B
  have : CompactSpace (ComplexPoint YB) := hCompactB
  let E := I.exceptionalDivisor
  have hCart : E.IsEffectiveCartier := blowupExceptionalDivisor_isEffectiveCartier I
  let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
  let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
  let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
    I.exceptionalDivisor.subschemeι).obj OD
  let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
  let pQ0 : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2)
      (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  have hint : exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD =
      algebraicLineBundleFirstChernClass YD (n - 1) O1 := by
    show algebraicLineBundleFirstChernClass YD (n - 1)
        (cartierDivisorRestrictedBundle I.exceptionalDivisor hCart) =
      algebraicLineBundleFirstChernClass YD (n - 1) O1
    exact congrArg (algebraicLineBundleFirstChernClass YD (n - 1))
      (cartierDivisorRestrictedBundle_def I.exceptionalDivisor hCart)
  have hcoeff : ∀ a : AlgebraicTopology.Singular.Cohomology ℤ TD 2,
      rationalToComplexCohomology TD 2 ((cochainModelComparison ℚ TD 2).hom
        (integralToRationalCohomology TD 2 a)) =
        complexIntegralClass TD 2 a := by
    intro a
    rw [integralToRationalCohomology_apply]
    change rationalToComplexCohomology TD 2
      (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).hom
        (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).inv
          ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)))) =
      complexIntegralClass TD 2 a
    have hcancel := CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℚ TD 2)
      ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a))
    calc rationalToComplexCohomology TD 2
          (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).hom
            (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).inv
              ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)))) =
        rationalToComplexCohomology TD 2
          ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)) :=
        congrArg _ hcancel
      _ = complexIntegralClass TD 2 a := rfl
  have hclass : rationalToComplexCohomology TD 2
      ((cochainModelComparison ℚ TD 2).hom pQ0) = p := by
    show rationalToComplexCohomology TD 2 ((cochainModelComparison ℚ TD 2).hom
        ((integralToRationalCohomology TD 2)
          (algebraicLineBundleFirstChernClass YD (n - 1) O1))) =
      complexIntegralClass TD 2
        (exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD)
    rw [hcoeff, ← hint]
  -- Complex-normalized orientations and the rational self-intersection formula.
  have hm : n - 1 + 1 = n := by omega
  have : SmoothOfRelativeDimension (n - 1 + 1) YB.hom := by
    rw [hm]
    exact AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  obtain ⟨chartD', oD', hoD'⟩ := complexChartTauOrientation (n - 1) (ComplexPoint YD)
  obtain ⟨chartB', oB', hoB'⟩ := complexChartTauOrientation (n - 1 + 1) (ComplexPoint YB)
  have hFormula := blowup_selfIntersection_fixed_oriented_formula fX n (n - 1 + 1) r I hr hrn
    hm hcodim hT2D hSCD hCompactD hT2B hCompactB chartD' chartB' oD' oB' hoD' hoB'
  -- Changing to the given orientations rescales the rational Gysin maps.
  obtain ⟨hconnD, hconnB⟩ := smoothBlowup_connectedComplexPoints fX n r I hr hrn hcodim
  obtain ⟨u, hu, hcomp⟩ := rationalGysin_orientation_comparison (2 * (n - 1)) (2 * (n - 1 + 1))
    (ComplexPoint YD) (ComplexPoint YB) jTop chartD chartD' chartB chartB' oD oD' oB oB'
  refine ⟨((-u : ℚ) : ℂ), by exact_mod_cast neg_ne_zero.mpr hu, ?_⟩
  intro ℓ m
  have hℓ := ℓ.isLt
  refine @selfIntersection_complexify_of_rational (ComplexPoint YD) (ComplexPoint YB)
    (ComplexPoint YZ) _ hT2D _ hT2B _ (2 * (n - 1)) (2 * (n - 1 + 1)) chartD chartB hCompactD
    hCompactB oD oB (by omega) jTop πTop pQ0 p hclass hfinZ (-u) ℓ.val (degZ m)
    (2 * ℓ.val + degZ m + 2) (by omega) (by omega) (fun β => ?_) (cZ m)
  have hc := hFormula (2 * ℓ.val + degZ m + 2) ℓ.val (by omega) (by omega) β
  dsimp only at hc ⊢
  have castSmulQ : ∀ {M N : ModuleCat ℚ} (H : (M : Type) = (N : Type)) (e : M = N) (c : ℚ)
      (y : M), Eq.mp H (c • y) = c • Eq.mp H y := by
    intro M N H e c y
    subst e
    rfl
  have castSmulDite : ∀ (T : TopCat.{0}) (z : ℤ) (s : ℕ) (hz : 0 ≤ z) (hs : z.toNat = s)
      (H : ((if _h : 0 ≤ z then Cohomology ℚ T z.toNat else ModuleCat.of ℚ PUnit :
        ModuleCat ℚ) : Type) = (Cohomology ℚ T s : Type)) (c : ℚ) (y : _),
      Eq.mp H (c • y) = c • Eq.mp H y :=
    fun T z s hz hs H c y => castSmulQ H ((dite_eq_left hz).trans (congrArg _ hs)) c y
  rw [hcomp, LinearMap.smul_apply, castSmulDite TB _ (2 * ℓ.val + degZ m + 2) (by omega)
    (by omega), map_smul, hc, smul_neg, neg_smul]

end HodgeAtoms
