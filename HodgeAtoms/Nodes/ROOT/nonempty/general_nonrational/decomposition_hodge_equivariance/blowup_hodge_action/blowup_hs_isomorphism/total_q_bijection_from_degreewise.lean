module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.dec_eq_graded_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_graded_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The degreewise exceptional maps of the blowup decomposition, assembled from
`blowupDecompositionExceptional` after the degree cast. -/
private noncomputable def centerDegMapAux
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∀ ℓ : Fin (r - 1), ∀ k : ℕ,
      Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k →ₗ[ℚ]
        Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
          (k + 2 * (ℓ.val + 1)) :=
  fun ℓ k => blowupDecompositionExceptional fX n r I hr hrn ℓ.val (k + 2 * (ℓ.val + 1))
      (by omega) ∘ₗ
    (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))))
      (show k = k + 2 * ℓ.val + 2 - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap

/-- Generic degreewise blocks for graded assembly: from bijectivity of the
`dite`-packaged degreewise maps, the active-subtype packaged maps are bijective
with the pullback-plus-exceptional formula. -/
private theorem blowupDecompositionMap_bijective_hblock_generic
    {R : Type*} [CommSemiring R] {r : ℕ}
    {Xfam Zfam Bfam : ℕ → Type*}
    [∀ k, AddCommMonoid (Xfam k)] [∀ k, Module R (Xfam k)]
    [∀ k, AddCommMonoid (Zfam k)] [∀ k, Module R (Zfam k)]
    [∀ k, AddCommMonoid (Bfam k)] [∀ k, Module R (Bfam k)]
    (φ : ∀ k, Xfam k →ₗ[R] Bfam k)
    (centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ, Zfam k →ₗ[R] Bfam (k + 2 * (ℓ.val + 1)))
    (hsrc : ∀ t : ℕ, Function.Bijective
      (fun p : (Xfam t) × (Π ℓ : Fin (r - 1),
          if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) =>
        φ t p.1 + ∑ ℓ : Fin (r - 1),
          (if h : 2 * ℓ.val + 2 ≤ t then
            LinearEquiv.cast (R := R) (M := Bfam)
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                have _hi := h; omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2)
              (Eq.mp (α := if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit)
                (β := Zfam (t - 2 * ℓ.val - 2)) (dite_eq_left h) (p.2 ℓ)))
          else 0))) :
    ∀ t : ℕ, ∃ F : (Xfam t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Zfam (t - 2 * i.val.val - 2)) →ₗ[R] Bfam t,
      Function.Bijective F ∧ ∀ (a : Xfam t)
        (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}, Zfam (t - 2 * i.val.val - 2)),
        F (a, z) = φ t a + ∑ i, LinearEquiv.cast (R := R) (M := Bfam)
          (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
            have _hi := i.property; omega)
          (centerDegMap i.val (t - 2 * i.val.val - 2) (z i)) := by
  intro t
  classical
  let castDite : ∀ {ℓ : Fin (r - 1)} (h : 2 * ℓ.val + 2 ≤ t)
      (w : if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit),
      Zfam (t - 2 * ℓ.val - 2) :=
    fun {ℓ} h w => Eq.mp (dite_eq_left (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h) w
  let castDiteSymm : ∀ {ℓ : Fin (r - 1)} (h : 2 * ℓ.val + 2 ≤ t)
      (x : Zfam (t - 2 * ℓ.val - 2)),
      (if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) :=
    fun {ℓ} h x => Eq.mp (dite_eq_left (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h).symm x
  let castDiteUnit : ∀ {ℓ : Fin (r - 1)} (h : ¬ 2 * ℓ.val + 2 ≤ t),
      (if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) :=
    fun {ℓ} h => Eq.mp (dite_eq_right (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h).symm PUnit.unit
  have hcast1 : ∀ {ℓ : Fin (r - 1)} (h : 2 * ℓ.val + 2 ≤ t)
      (x : Zfam (t - 2 * ℓ.val - 2)), castDite h (castDiteSymm h x) = x := by
    intro ℓ h x
    have key : ∀ {α β : Type u_3} (h : α = β) (x : β), Eq.mp h (Eq.mp h.symm x) = x := by
      intro α β h x
      cases h
      rfl
    exact key (dite_eq_left (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h) x
  have hcast2 : ∀ {ℓ : Fin (r - 1)} (h : 2 * ℓ.val + 2 ≤ t)
      (w : if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit),
      castDiteSymm h (castDite h w) = w := by
    intro ℓ h w
    have key : ∀ {α β : Type u_3} (h : α = β) (x : α), Eq.mp h.symm (Eq.mp h x) = x := by
      intro α β h x
      cases h
      rfl
    exact key (dite_eq_left (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h) w
  have hcastUnit : ∀ {ℓ : Fin (r - 1)} (h : ¬ 2 * ℓ.val + 2 ≤ t)
      (w : if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit),
      castDiteUnit h = w := by
    intro ℓ h w
    have hw : Eq.mp (dite_eq_right (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
        (e := fun _ => PUnit) h) w = PUnit.unit := Subsingleton.elim _ _
    show Eq.mp (dite_eq_right (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
        (e := fun _ => PUnit) h).symm PUnit.unit = w
    rw [← hw]
    have key : ∀ {α β : Type u_3} (h : α = β) (x : α), Eq.mp h.symm (Eq.mp h x) = x := by
      intro α β h x
      cases h
      rfl
    exact key (dite_eq_right (t := fun _ => Zfam (t - 2 * ℓ.val - 2))
      (e := fun _ => PUnit) h) w
  let termG : ∀ ℓ : Fin (r - 1),
      (if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) → Bfam t :=
    fun ℓ w => if h : 2 * ℓ.val + 2 ≤ t then
      LinearEquiv.cast (R := R) (M := Bfam)
        (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
          have _hi := h; omega)
        (centerDegMap ℓ (t - 2 * ℓ.val - 2) (castDite h w))
      else 0
  let e2 : (∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Zfam (t - 2 * i.val.val - 2)) ≃
      (Π ℓ : Fin (r - 1), if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) :=
    { toFun := fun z ℓ => if h : 2 * ℓ.val + 2 ≤ t then castDiteSymm h (z ⟨ℓ, h⟩)
        else castDiteUnit h
      invFun := fun w i => castDite i.property (w i.val)
      left_inv := by
        intro z
        funext ⟨ℓ, h⟩
        have h1 : (if h' : 2 * ℓ.val + 2 ≤ t then castDiteSymm h' (z ⟨ℓ, h'⟩)
            else castDiteUnit h') = castDiteSymm h (z ⟨ℓ, h⟩) := dite_eq_left h
        show castDite h (if h' : 2 * ℓ.val + 2 ≤ t then castDiteSymm h' (z ⟨ℓ, h'⟩)
            else castDiteUnit h') = z ⟨ℓ, h⟩
        rw [h1]
        exact hcast1 h _
      right_inv := by
        intro w
        funext ℓ
        by_cases h : 2 * ℓ.val + 2 ≤ t
        · have h1 : (if h' : 2 * ℓ.val + 2 ≤ t then
              castDiteSymm h' (castDite h' (w ℓ)) else castDiteUnit h') =
              castDiteSymm h (castDite h (w ℓ)) := dite_eq_left h
          show (if h' : 2 * ℓ.val + 2 ≤ t then
              castDiteSymm h' (castDite h' (w ℓ)) else castDiteUnit h') = w ℓ
          rw [h1]
          exact hcast2 h _
        · have h1 : (if h' : 2 * ℓ.val + 2 ≤ t then
              castDiteSymm h' (castDite h' (w ℓ)) else castDiteUnit h') =
              castDiteUnit h := dite_eq_right h
          show (if h' : 2 * ℓ.val + 2 ≤ t then
              castDiteSymm h' (castDite h' (w ℓ)) else castDiteUnit h') = w ℓ
          rw [h1]
          exact hcastUnit h _ }
  let F : (Xfam t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Zfam (t - 2 * i.val.val - 2)) →ₗ[R] Bfam t :=
    (φ t).comp (LinearMap.fst R _ _) +
      ∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        ((LinearEquiv.cast (R := R) (M := Bfam)
          (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
            have _hi := i.property; omega)).toLinearMap.comp
          (centerDegMap i.val (t - 2 * i.val.val - 2))).comp
          ((LinearMap.proj i).comp (LinearMap.snd R _ _))
  have hFformula : ∀ (a : Xfam t)
      (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}, Zfam (t - 2 * i.val.val - 2)),
      F (a, z) = φ t a + ∑ i, LinearEquiv.cast (R := R) (M := Bfam)
        (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
          have _hi := i.property; omega)
        (centerDegMap i.val (t - 2 * i.val.val - 2) (z i)) := by
    intro a z
    simp [F]
  refine ⟨F, ?_, hFformula⟩
  have hterm : ∀ (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Zfam (t - 2 * i.val.val - 2)) (ℓ : Fin (r - 1)),
      termG ℓ (e2 z ℓ) =
        if h : 2 * ℓ.val + 2 ≤ t then
          LinearEquiv.cast (R := R) (M := Bfam)
            (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
              have _hi := h; omega)
            (centerDegMap ℓ (t - 2 * ℓ.val - 2) (z ⟨ℓ, h⟩))
        else 0 := by
    intro z ℓ
    by_cases h : 2 * ℓ.val + 2 ≤ t
    · have hβ : castDite h (e2 z ℓ) = z ⟨ℓ, h⟩ := by
        have h1 : e2 z ℓ = castDiteSymm h (z ⟨ℓ, h⟩) := dite_eq_left h
        rw [h1]
        exact hcast1 h _
      have h2 : termG ℓ (e2 z ℓ) =
          LinearEquiv.cast (R := R) (M := Bfam)
            (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
              have _hi := h; omega)
            (centerDegMap ℓ (t - 2 * ℓ.val - 2) (castDite h (e2 z ℓ))) :=
        dite_eq_left h
      rw [h2, hβ, dite_eq_left h]
    · have h2 : termG ℓ (e2 z ℓ) = 0 := dite_eq_right h
      rw [h2, dite_eq_right h]
  have hFun : ∀ p, F p = (fun q : (Xfam t) × (Π ℓ : Fin (r - 1),
      if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) =>
      φ t q.1 + ∑ ℓ : Fin (r - 1), termG ℓ (q.2 ℓ)) (p.1, e2 p.2) := by
    intro ⟨a, z⟩
    rw [hFformula a z]
    congr 1
    calc ∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
          LinearEquiv.cast (R := R) (M := Bfam)
            (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
              have _hi := i.property; omega)
            (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))
        = ∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
            (if h : 2 * i.val.val + 2 ≤ t then
              LinearEquiv.cast (R := R) (M := Bfam)
                (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
                  have _hi := h; omega)
                (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))
            else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [dif_pos i.property]
      _ = ∑ ℓ : Fin (r - 1), (if h : 2 * ℓ.val + 2 ≤ t then
            LinearEquiv.cast (R := R) (M := Bfam)
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                have _hi := h; omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2) (z ⟨ℓ, h⟩))
          else 0) := by
          have h1 : (∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
              (if h : 2 * i.val.val + 2 ≤ t then
                LinearEquiv.cast (R := R) (M := Bfam)
                  (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
                    have _hi := h; omega)
                  (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))
              else 0)) =
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ => 2 * ℓ.val + 2 ≤ t),
                (if h : 2 * ℓ.val + 2 ≤ t then
                  LinearEquiv.cast (R := R) (M := Bfam)
                    (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                      have _hi := h; omega)
                    (centerDegMap ℓ (t - 2 * ℓ.val - 2) (z ⟨ℓ, h⟩))
                else 0) := by
            rw [← Finset.sum_subtype_eq_sum_filter
              (f := fun ℓ => if h : 2 * ℓ.val + 2 ≤ t then
                LinearEquiv.cast (R := R) (M := Bfam)
                  (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                    have _hi := h; omega)
                  (centerDegMap ℓ (t - 2 * ℓ.val - 2) (z ⟨ℓ, h⟩))
                else 0)
              (p := fun ℓ => 2 * ℓ.val + 2 ≤ t) (s := Finset.univ)]
            have huniv : (Finset.univ : Finset {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =
                Finset.subtype (fun ℓ : Fin (r - 1) => 2 * ℓ.val + 2 ≤ t) Finset.univ := by
              ext ⟨ℓ, hℓ⟩
              simp
            rw [huniv]
          rw [h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          by_cases hℓ : 2 * ℓ.val + 2 ≤ t <;> simp [hℓ]
      _ = ∑ ℓ : Fin (r - 1), termG ℓ (e2 z ℓ) :=
          Finset.sum_congr rfl fun ℓ _ => (hterm z ℓ).symm
  have hcomp : (fun p => F p) = (fun q : (Xfam t) × (Π ℓ : Fin (r - 1),
      if _h : 2 * ℓ.val + 2 ≤ t then Zfam (t - 2 * ℓ.val - 2) else PUnit) =>
      φ t q.1 + ∑ ℓ : Fin (r - 1), termG ℓ (q.2 ℓ)) ∘ (fun p => (p.1, e2 p.2)) :=
    funext hFun
  show Function.Bijective F
  rw [show (⇑F) = (fun p => F p) from rfl, hcomp]
  exact (hsrc t).comp (Equiv.prodCongr (Equiv.refl _) e2).bijective


/-- Total Q-linear bijectivity of the rational blowup decomposition map, assembled from
degreewise active-subtype bijections, the identification of `blowupDecompositionMap`
with the graded splitting, and graded assembly. -/
@[blueprint "blowup_hs_isomorphism.total_q_bijection_from_degreewise"]
theorem blowupDecompositionMap_bijective
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r) :
    Function.Bijective (blowupDecompositionMap fX n r I hr hrn) := by
  classical
  let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
  let YD : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
  let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
  let TX := TopCat.of (ComplexPoint YX)
  let TZ := TopCat.of (ComplexPoint YZ)
  let TD := TopCat.of (ComplexPoint YD)
  let TB := TopCat.of (ComplexPoint YB)
  let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap
    (Over.homMk I.blowUpπ rfl : YB ⟶ YX))
  let φ : ∀ k : ℕ, Cohomology ℚ TX k →ₗ[ℚ] Cohomology ℚ TB k :=
    fun k => cohomologyMap ℚ k φTop
  let centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ,
      Cohomology ℚ TZ k →ₗ[ℚ] Cohomology ℚ TB (k + 2 * (ℓ.val + 1)) :=
    centerDegMapAux fX n r I hr hrn
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YX.hom :=
    inferInstanceAs (IsProjective fX)
  letI : IsProjective YB.hom :=
    (blowup_projectivity (X := YX) I).2
  letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  letI : IsProjective YD.hom :=
    closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
  letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace
  letI : SecondCountableTopology (ComplexPoint YD) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
  letI : SecondCountableTopology (ComplexPoint YB) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint YB)
  let orientedD := complexChartTauOrientation (n - 1) (ComplexPoint YD)
  let orientedB := complexChartTauOrientation n (ComplexPoint YB)
  letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB) := orientedB.choose
  letI : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint YD) := orientedD.choose
  let oD := orientedD.choose_spec.choose
  let oB := orientedB.choose_spec.choose
  let ambientPack : Σ' (c : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ) (ComplexPoint YB)),
      TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * (n - 1 + 1)) → ℝ)
        (2 * (n - 1 + 1)) :=
    Eq.rec (motive := fun a _ =>
      Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)),
        TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a))
      (⟨orientedB.choose, oB⟩ :
        Σ' (c : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB)),
          TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * n) → ℝ) (2 * n))
      (show n = n - 1 + 1 by omega)
  letI : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ) (ComplexPoint YB) := ambientPack.1
  let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
    (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
  let πOver : YD ⟶ YZ := Over.homMk πSch (by
    dsimp [YZ, YD]
    have hπ : πSch ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
    calc πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX :=
          (Category.assoc _ _ _).symm
      _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
      _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
  let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
  let jOver : YD ⟶ YB := Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
  let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
  let hCart : I.exceptionalDivisor.IsEffectiveCartier :=
    blowupExceptionalDivisor_isEffectiveCartier I
  let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
        (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart)))
  let pQ : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  let pPow : ∀ s : ℕ, Cohomology ℚ TD (2 * (s + 1)) :=
    fun s => Nat.rec (motive := fun s => Cohomology ℚ TD (2 * (s + 1))) pQ
      (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev pQ) s
  let classOnDOf : ∀ (t : ℕ) (ℓ : Fin (r - 1)) (_h : 2 * ℓ.val + 2 ≤ t)
      (β : Cohomology ℚ TZ (t - 2 * ℓ.val - 2)), Cohomology ℚ TD (t - 2) :=
    fun t ℓ _h β =>
      let βD : Cohomology ℚ TD (t - 2 * ℓ.val - 2) :=
        cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTop β
      if hl : ℓ.val = 0 then
        Eq.mp (by
          have hd : t - 2 * ℓ.val - 2 = t - 2 := by omega
          rw [hd]) βD
      else
        let pow : Cohomology ℚ TD (2 * ℓ.val) :=
          Eq.mp (by
            have hl0 : 1 ≤ ℓ.val := by omega
            have hcast : 2 * ((ℓ.val - 1) + 1) = 2 * ℓ.val := by omega
            exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcast) (pPow (ℓ.val - 1))
        Eq.mp (by
          have hcup : 2 * ℓ.val + (t - 2 * ℓ.val - 2) = t - 2 := by omega
          exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup)
          (rationalCohomologyCupOnHC TD (2 * ℓ.val) (t - 2 * ℓ.val - 2) pow βD)
  let gysinQ : ∀ (t : ℕ) (hdeg : 2 ≤ t) (γ : Cohomology ℚ TD (t - 2)),
      Cohomology ℚ TB t :=
    fun t hdeg γ =>
      Eq.mp (by
        have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
        have htarget : (0 : ℤ) ≤ (t - 2 : ℤ) -
            (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ)) := by omega
        have hout : (((t - 2 : ℤ) -
            (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ))).toNat) = t := by omega
        simp only [dite_eq_left htarget, hout, TB])
      (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
        (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ)
        (Eq.mp (by
          have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
          have hin : ((t - 2 : ℤ).toNat) = t - 2 := by omega
          simp only [dite_eq_left hm, hin, TD]) γ))
  let termQ : ∀ (t : ℕ) (ℓ : Fin (r - 1)),
      (if _h : 2 * ℓ.val + 2 ≤ t then (Cohomology ℚ TZ (t - 2 * ℓ.val - 2) : Type)
        else PUnit) → (Cohomology ℚ TB t : Type) :=
    fun t ℓ w => if h : 2 * ℓ.val + 2 ≤ t then
      gysinQ t (by omega) (classOnDOf t ℓ h (Eq.mp (dite_eq_left h) w)) else 0
  have hQbij : ∀ t : ℕ, Function.Bijective
      (fun p : (Cohomology ℚ TX t : Type) ×
        (Π ℓ : Fin (r - 1), if _h : 2 * ℓ.val + 2 ≤ t then
          (Cohomology ℚ TZ (t - 2 * ℓ.val - 2) : Type) else PUnit) =>
        cohomologyMap ℚ t φTop p.1 + ∑ ℓ : Fin (r - 1), termQ t ℓ (p.2 ℓ)) := by
    intro t
    have h := underlying_q_bijection_v1 (X := X) (fX := fX) (n := n) (r := r) I hr hrn hcodim
      (hT2D := IsProjective.complexPoint_t2Space)
      (hSCD := ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD))
      (hCompactD := IsProjective.complexPoint_compactSpace)
      orientedD.choose oD
      (hT2B := IsProjective.complexPoint_t2Space)
      (hCompactB := IsProjective.complexPoint_compactSpace)
      ambientPack.1 ambientPack.2
      (Int.ofNat t)
    exact h.1
  have hmatch : ∀ (t : ℕ) (ℓ : Fin (r - 1)) (h : 2 * ℓ.val + 2 ≤ t)
      (β : Cohomology ℚ TZ (t - 2 * ℓ.val - 2)),
      gysinQ t (by omega) (classOnDOf t ℓ h β) =
        LinearEquiv.cast (R := ℚ) (M := fun k => (Cohomology ℚ TB k : Type))
          (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by omega)
          (centerDegMap ℓ (t - 2 * ℓ.val - 2) β) := by
    intro t ℓ h β
    let β₁ : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) (t - 2 * ℓ.val - 2) := β
    have castEq : ∀ {α β : Type} (h₁ h₂ : α = β) (x : α), Eq.mp h₁ x = Eq.mp h₂ x := by
      intro α β h₁ h₂ x
      cases h₁
      rfl
    have castTrans : ∀ {α β γ : Type} (h₁ : α = β) (h₂ : β = γ) (x : α),
        Eq.mp h₂ (Eq.mp h₁ x) = Eq.mp (h₁.trans h₂) x := by
      intro α β γ h₁ h₂ x
      cases h₁
      cases h₂
      rfl
    have castEqToHom : ∀ {A B : ModuleCat ℚ} (h : A = B) (x : A),
        (@eqToHom (ModuleCat ℚ) _ A B h).hom x =
          Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) h) x := by
      intro A B h x
      cases h
      rfl
    have castEqToIso : ∀ {a b : ℕ} (e : a = b) (x : (Cohomology ℚ TD a : Type)),
        (eqToIso (congrArg (Cohomology ℚ TD) e)).toLinearEquiv x =
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) e) x := by
      intro a b e x
      subst e
      rfl
    have castCast : ∀ {M : ℕ → Type} [∀ k, AddCommMonoid (M k)] [∀ k, Module ℚ (M k)]
        {a b : ℕ} (e : a = b) (x : M a),
        LinearEquiv.cast (R := ℚ) (M := M) e x =
          Eq.mp (congrArg (fun k => (M k : Type)) e) x := by
      intro M _ _ a b e x
      cases e
      rfl
    have castIsoEquiv : ∀ {M N : ModuleCat ℚ} (e : M = N) (x : M),
        (eqToIso e).toLinearEquiv x =
          Eq.mp (congrArg (fun P : ModuleCat ℚ => (P : Type)) e) x := by
      intro M N e x
      cases e
      rfl
    have castIsoMap : ∀ {M N : ModuleCat ℚ} (e : M = N) (x : M),
        (eqToIso e).toLinearEquiv.toLinearMap x =
          Eq.mp (congrArg (fun P : ModuleCat ℚ => (P : Type)) e) x := by
      intro M N e x
      rw [LinearEquiv.coe_toLinearMap, castIsoEquiv]
    have hcenter : centerDegMap ℓ (t - 2 * ℓ.val - 2) β =
        blowupDecompositionExceptional fX n r I hr hrn ℓ.val ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) (by omega) ((eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))) (show (t - 2 * ℓ.val - 2) = ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap β₁ : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)) := rfl
    have hexc := LinearMap.congr_fun
      (blowupDecompositionExceptional_eq fX n r I hr hrn ℓ.val ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) (by omega)) ((eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))) (show (t - 2 * ℓ.val - 2) = ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap β₁ : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2))
    dsimp only at hexc
    have hgysinQform : ∀ γ : Cohomology ℚ TD (t - 2),
        gysinQ t (by omega) γ =
          Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
                (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) := by
      intro γ
      show Eq.mp _ (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
          (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ) (Eq.mp _ γ)) = _
      calc Eq.mp _ (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
            (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ) (Eq.mp _ γ))
          = Eq.mp ((Eq.trans (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) -
                  (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ)) by omega)))
              (congrArg (fun k => (Cohomology ℚ TB k : Type))
                (show (((t - 2 : ℤ) -
                  (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ))).toNat) = t by omega))))
            (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
              (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ) (Eq.mp _ γ)) :=
          castEq _ _ _
        _ = Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show (((t - 2 : ℤ) -
                (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) -
                  (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
                (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ) (Eq.mp _ γ))) := by
          rw [← castTrans]
        _ = _ := by
          congr 1
          rw [castEq _ ((congrArg (fun k => (Cohomology ℚ TD k : Type))
              (show t - 2 = ((t - 2 : ℤ)).toNat by omega)).trans
            (congrArg (fun M : ModuleCat ℚ => (M : Type))
              (dite_eq_left (t := fun _ => Cohomology ℚ TD (((t - 2 : ℤ)).toNat))
                (e := fun _ => ModuleCat.of ℚ PUnit)
                (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm), castTrans]
    have hGpack : ∀ γ : Cohomology ℚ TD (t - 2),
        Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * (n - 1 + 1) : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * (n - 1 + 1))
                (ComplexPoint YD) (ComplexPoint YB) oD ambientPack.2 jTop (t - 2 : ℤ)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) =
        Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (t - 2 : ℤ)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) := by
      intro γ
      have htrans : ∀ {a b : ℕ} (e : a = b)
          (q : Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)), TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a))
          (ha : (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * a : ℕ) : ℤ))).toNat) = t)
          (hb : (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * b : ℕ) : ℤ))).toNat) = t)
          (hta : (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * a : ℕ) : ℤ)))
          (htb : (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * b : ℕ) : ℤ)))
          (γ : Cohomology ℚ TD (t - 2)),
          Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              ha)
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left hta))
              (@complexOrientedGysinPushforward ℚ _ (2 * (n - 1)) (2 * a) (ComplexPoint YD) (ComplexPoint YB) _ _ _ _ _ _ q.1 _ oD q.2 jTop (t - 2 : ℤ) (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) =
          Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              hb)
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left htb))
              (@complexOrientedGysinPushforward ℚ _ (2 * (n - 1)) (2 * b) (ComplexPoint YD) (ComplexPoint YB) _ _ _ _ _ _ (Eq.rec (motive := fun a _ => Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)), TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a)) q e).1 _ oD (Eq.rec (motive := fun a _ => Σ' (c : ChartedSpace (Fin (2 * a) → ℝ) (ComplexPoint YB)), TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin (2 * a) → ℝ) (2 * a)) q e).2 jTop (t - 2 : ℤ) (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) := by
        intro a b e q ha hb hta htb γ
        subst e
        rfl
      exact (htrans (show n = n - 1 + 1 by omega) ⟨orientedB.choose, oB⟩ (by omega) (by omega) (by omega) (by omega) γ).symm
    have hGdeg : ∀ γ : Cohomology ℚ TD (t - 2),
        Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show (((t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (t - 2 : ℤ)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (t - 2 : ℤ) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = ((t - 2 : ℤ)).toNat by omega)) γ)))) =
        Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show ((((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ))
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat by omega)) γ)))) := by
      intro γ
      have htransZ : ∀ {m₁ m₂ : ℤ} (e : m₁ = m₂)
          (h₁ : ((m₁ - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t) (h₂ : ((m₂ - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t)
          (ht₁ : (0 : ℤ) ≤ m₁ - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))) (ht₂ : (0 : ℤ) ≤ m₂ - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)))
          (hin₁ : t - 2 = m₁.toNat) (hin₂ : t - 2 = m₂.toNat)
          (hm₁ : (0 : ℤ) ≤ m₁) (hm₂ : (0 : ℤ) ≤ m₂)
          (γ : Cohomology ℚ TD (t - 2)),
          Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type)) h₁)
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left ht₁))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (m₁)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left hm₁)).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hin₁) γ)))) =
          Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type)) h₂)
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left ht₂))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (m₂)
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) (dite_eq_left hm₂)).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hin₂) γ)))) := by
        intro m₁ m₂ e h₁ h₂ ht₁ ht₂ hin₁ hin₂ hm₁ hm₂ γ
        subst e
        rfl
      exact htransZ (show (t - 2 : ℤ) = ((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ) by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) γ
    have hγ : classOnDOf t ℓ h β = (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) (show (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat = t - 2 by omega)) ((eqToIso (congrArg (Cohomology ℚ TD) (show 2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) = (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat by omega))).toLinearEquiv.toLinearMap ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2))).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).toLinearMap (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * ℓ.val) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) (2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)) rfl ((singularCohomologyCupPower TD (K := ℚ) ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).symm ((integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) (cartierDivisorRestrictedBundle I.exceptionalDivisor (blowupExceptionalDivisor_isEffectiveCartier I)))))).1 ℓ.val) ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).symm.toLinearMap (cohomologyMap ℚ (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) (TopCat.ofHom (Point.continuousMap (masterExceptionalProj YX I))) ((eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))) (show (t - 2 * ℓ.val - 2) = ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap β₁ : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ YX.hom)))) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)))))))) := by
      -- Degree transports depend on the proof of the numeral equation only through
      -- `Eq.mp`. Generalise the equation and `subst`, as in `htransZ` above.
      have mpIrr : ∀ {α β : Type} (e₁ e₂ : α = β) (x : α), Eq.mp e₁ x = Eq.mp e₂ x := by
        intro _ _ e₁ e₂ x
        subst e₁
        cases e₂
        rfl
      have cupH : ∀ {p q n : ℕ} (h₁ h₂ : p + q = n)
          (a : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
          (b : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
          TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q n h₁ a b =
            TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q n h₂ a b := by
        intro p q n h₁ h₂ a b
        subst h₁
        cases h₂
        rfl
      let cT := Classical.choose (betti_hc_cochain_comparison ℚ) TD
      have hcT := Classical.choose_spec (betti_hc_cochain_comparison ℚ)
      have hhom : cT.hom = (bettiHcCochainIso ℚ TD).hom := by
        ext j φ
        exact hcT.1 TD j φ
      let e (j : ℕ) :
          TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j ≃ₗ[ℚ]
            Cohomology ℚ TD j :=
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
            cT)).toLinearEquiv
      have hκ : ∀ j
          (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j),
          e j x = HomologicalComplex.homologyMap cT.hom j x := by
        intro j x
        rfl
      have hEqv : ∀ j (a : Cohomology ℚ TD j),
          rationalCohomologyTauCetiEquiv TD j a =
            HomologicalComplex.homologyMap (bettiHcCochainIso ℚ TD).inv j a := by
        intro j a
        rw [rationalCohomologyTauCetiEquiv_apply, cochainModelComparison_eq_homologyMapIso,
          HomologicalComplex.homologyMapIso_hom, Iso.symm_hom]
      have hcancel2 : ∀ j (a : Cohomology ℚ TD j),
          e j (rationalCohomologyTauCetiEquiv TD j a) = a := by
        intro j a
        rw [hEqv j a, hκ j]
        have hm : HomologicalComplex.homologyMap (bettiHcCochainIso ℚ TD).inv j ≫
            HomologicalComplex.homologyMap cT.hom j = 𝟙 _ := by
          rw [← HomologicalComplex.homologyMap_comp, hhom, Iso.inv_hom_id,
            HomologicalComplex.homologyMap_id]
        simpa using CategoryTheory.ConcreteCategory.congr_hom hm a
      have hB : ∀ j (a : Cohomology ℚ TD j),
          (e j).symm a = rationalCohomologyTauCetiEquiv TD j a := by
        intro j a
        calc (e j).symm a
            = (e j).symm (e j (rationalCohomologyTauCetiEquiv TD j a)) := by rw [hcancel2]
          _ = rationalCohomologyTauCetiEquiv TD j a := (e j).symm_apply_apply _
      have hcupU : ∀ (p q : ℕ) (a : Cohomology ℚ TD p) (b : Cohomology ℚ TD q),
          (e (p + q)).symm (rationalCohomologyCupOnHC TD p q a b) =
            TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl
              ((e p).symm a) ((e q).symm b) := by
        intro p q a b
        simp only [hB, rationalCohomologyTauCetiEquiv_cup]
      have hO1 : pQ =
          (integralToRationalCohomology TD 2)
            (algebraicLineBundleFirstChernClass YD (n - 1)
              (cartierDivisorRestrictedBundle I.exceptionalDivisor hCart)) := by
        change (integralToRationalCohomology TD 2)
          (algebraicLineBundleFirstChernClass YD (n - 1) O1) = _
        exact congrArg
          ((integralToRationalCohomology TD 2) ∘
            algebraicLineBundleFirstChernClass YD (n - 1))
          (cartierDivisorRestrictedBundle_def I.exceptionalDivisor hCart).symm
      have hπOver : πOver = masterExceptionalProj YX I := by
        apply Over.OverMorphism.ext
        change πSch = (masterExceptionalProj YX I).left
        exact (masterExceptionalProj_left YX I).symm
      have hπ : πTop =
          TopCat.ofHom (Point.continuousMap (masterExceptionalProj YX I)) := by
        simp only [πTop, hπOver]
      have hpow : ∀ s : ℕ,
          (e (2 * (s + 1))).symm (pPow s) =
            (singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).1 (s + 1) := by
        intro s
        induction s with
        | zero =>
            have lhs0 : (e (2 * (0 + 1))).symm (pPow 0) = (e 2).symm pQ := rfl
            rw [lhs0, singularCohomologyCupPower_succ]
            have h0 : (singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).1 0 =
                TD.singularCohomologyZeroOne (k := ℚ) := by
              rw [TopCat.singularCohomologyZeroOne_def]
              exact (singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).2.1
            rw [h0]
            exact (TD.singularCup_singularCohomologyZeroOne_left (by ring)
              ((e 2).symm pQ)).symm
        | succ s ih =>
            -- `(2 * (s + 1)) + 2` is definitionally `2 * (s + 1 + 1)`, and `pPow`
            -- at the successor is definitionally the cup, so no degree cast is required.
            have same :
                (e (2 * (s + 1 + 1))).symm (pPow (s + 1)) =
                  (e ((2 * (s + 1)) + 2)).symm
                    (rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 (pPow s) pQ) := rfl
            rw [same, hcupU, ih]
            exact (singularCohomologyCupPower_succ TD ((e 2).symm pQ) (s + 1)).symm
      have eCastS : ∀ {m m' : ℕ} (eqm : m = m') (x : Cohomology ℚ TD m),
          (e m').symm (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eqm) x) =
            Eq.mp (congrArg (fun k =>
                (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) eqm)
              ((e m).symm x) := by
        intro m m' eqm x
        subst eqm
        rfl
      have mapCast : ∀ {m m' : ℕ} (eqm : m = m') (f : TD ⟶ TZ) (x : Cohomology ℚ TZ m),
          cohomologyMap ℚ m' f
              (Eq.mp (congrArg (fun k => (Cohomology ℚ TZ k : Type)) eqm) x) =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eqm)
              (cohomologyMap ℚ m f x) := by
        intro m m' eqm f x
        subst eqm
        rfl
      have cupCastQ : ∀ {p q q' : ℕ} (eqq : q = q')
          (a : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
          (b : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
          TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q' (p + q') rfl a
              (Eq.mp (congrArg (fun k =>
                  (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) eqq) b) =
            Eq.mp (congrArg (fun k =>
                (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type))
              (congrArg (fun q => p + q) eqq))
              (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
                (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl a b) := by
        intro p q q' eqq a b
        subst eqq
        rfl
      have bridge : ∀ {a b c : ℕ} (eac : a = c) (eab : a = b) (ebc : b = c)
          (x : Cohomology ℚ TD a),
          Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eac) x =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) ebc)
              ((eqToIso (congrArg (Cohomology ℚ TD) eab)).toLinearEquiv.toLinearMap x) := by
        intro a b c eac eab ebc x
        subst eab
        subst ebc
        cases eac
        rw [LinearEquiv.coe_toLinearMap]
        rfl
      have mapIsoIn : ∀ {m m' : ℕ} (eqm : m = m') (f : TD ⟶ TZ) (x : Cohomology ℚ TZ m),
          Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eqm) (cohomologyMap ℚ m f x) =
            cohomologyMap ℚ m' f
              ((eqToIso (congrArg (Cohomology ℚ TZ) eqm)).toLinearEquiv.toLinearMap x) := by
        intro m m' eqm f x
        subst eqm
        rw [LinearEquiv.coe_toLinearMap]
        rfl
      have cupFromSing : ∀ (p q : ℕ) (a : Cohomology ℚ TD p) (b : Cohomology ℚ TD q),
          rationalCohomologyCupOnHC TD p q a b =
            (e (p + q)).toLinearMap
              (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
                (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl
                ((e p).symm a) ((e q).symm b)) := by
        intro p q a b
        have happ := (e (p + q)).apply_symm_apply (rationalCohomologyCupOnHC TD p q a b)
        rw [hcupU p q a b] at happ
        rw [← happ, LinearEquiv.coe_toLinearMap]
      have pullGoal : ∀ {m m' : ℕ} (eqm : m = m')
          (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)
          (y : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m'),
          y = Eq.mp (congrArg (fun k =>
              (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) eqm) x →
          (e m).toLinearMap x =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eqm.symm)
              ((e m').toLinearMap y) := by
        intro m m' eqm x y hy
        subst eqm
        rw [LinearEquiv.coe_toLinearMap, hy]
        rfl
      have castSquare : ∀ {a b c : ℕ} (eac : a = c) (ecb : c = b) (eab : a = b)
          (x : Cohomology ℚ TD a),
          Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) ecb)
              (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eac) x) =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eab) x := by
        intro a b c eac ecb eab x
        subst eac
        subst ecb
        cases eab
        rfl
      have zeroEnd : ∀ {a b c : ℕ} (eab : a = b) (ebc : b = c) (eac : a = c)
          (x : Cohomology ℚ TD a) (y : Cohomology ℚ TD b),
          y = Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eab) x →
          Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) eac) x =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) ebc) y := by
        intro a b c eab ebc eac x y hy
        subst eab
        subst ebc
        cases eac
        rw [hy]
        rfl
      have pow0 : ∀ {m : ℕ} (hm : m = 0) (hp : 2 * m = 0)
          (P : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
          Eq.mp (congrArg (fun k =>
              (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hp)
            ((singularCohomologyCupPower TD (K := ℚ) P).1 m) =
          TD.singularCohomologyZeroOne (k := ℚ) := by
        intro m hm hp P
        subst hm
        cases hp
        rw [TopCat.singularCohomologyZeroOne_def]
        exact (singularCohomologyCupPower TD (K := ℚ) P).2.1
      have cupToMap : ∀ {p q n : ℕ} (ep : p = 0) (en : n = q) (hsum : p + q = n)
          (a : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
          (b : Cohomology ℚ TD q)
          (ha : Eq.mp (congrArg (fun k =>
              (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) ep) a =
            TD.singularCohomologyZeroOne (k := ℚ)),
          (e n).toLinearMap
            (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q n hsum a
              ((e q).symm.toLinearMap b)) =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) en.symm) b := by
        intro p q n ep en hsum a b ha
        cases ep
        cases en
        have ha' : a = TD.singularCohomologyZeroOne (k := ℚ) := ha
        rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ha']
        have hcup :
            TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
                (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom 0 q q hsum
                TD.singularCohomologyZeroOne ((e q).symm b) =
              (e q).symm b :=
          TD.singularCup_singularCohomologyZeroOne_left hsum ((e q).symm b)
        rw [hcup]
        exact (e q).apply_symm_apply b
      by_cases hl0 : ℓ.val = 0
      · have hstd : classOnDOf t ℓ h β =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
              (show t - 2 * ℓ.val - 2 = t - 2 by omega))
            (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTop β) := by
          dsimp only [classOnDOf]
          rw [dite_eq_left hl0]
        rw [hstd, hπ]
        let fπ : TD ⟶ TZ :=
          TopCat.ofHom (Point.continuousMap (masterExceptionalProj YX I))
        let q0 : ℕ := t - 2 * ℓ.val - 2
        let qExc : ℕ := ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2
        let dCup : ℕ := 2 * ℓ.val + qExc
        let dNat : ℕ := ((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ).toNat
        let P : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
          (e 2).symm
            ((integralToRationalCohomology TD 2)
              (algebraicLineBundleFirstChernClass YD (n - 1)
                (cartierDivisorRestrictedBundle I.exceptionalDivisor hCart)))
        let pow := (singularCohomologyCupPower TD (K := ℚ) P).1 ℓ.val
        let map0 : Cohomology ℚ TD q0 := cohomologyMap ℚ q0 fπ β
        have hq : q0 = qExc := by omega
        have hq0t : q0 = t - 2 := by omega
        have hdq : dCup = qExc := by omega
        have hqd : q0 = dCup := by omega
        have hcupT : dCup = t - 2 := by omega
        have hcupNat : dCup = dNat := by omega
        have hnat : dNat = t - 2 := by omega
        have hep : 2 * ℓ.val = 0 := by omega
        let goalMap : Cohomology ℚ TD qExc :=
          cohomologyMap ℚ qExc fπ
            ((eqToIso (congrArg (Cohomology ℚ TZ) hq)).toLinearEquiv.toLinearMap β)
        have hmap : Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hq) map0 = goalMap :=
          mapIsoIn hq fπ β
        have ha : Eq.mp (congrArg (fun k =>
            (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hep) pow =
            TD.singularCohomologyZeroOne (k := ℚ) :=
          pow0 hl0 hep P
        let goalCup :=
          TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            (2 * ℓ.val) qExc dCup rfl pow ((e qExc).symm.toLinearMap goalMap)
        have hunit := cupToMap hep hdq rfl pow goalMap ha
        have hy : (e dCup).toLinearMap goalCup =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hqd) map0 := by
          calc (e dCup).toLinearMap goalCup
              = Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hdq.symm) goalMap := hunit
            _ = Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hdq.symm)
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hq) map0) := by
                  rw [← hmap]
            _ = Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hqd) map0 :=
                  castSquare hq hdq.symm hqd map0
        have hflat : Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hq0t) map0 =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hcupT)
              ((e dCup).toLinearMap goalCup) :=
          zeroEnd hqd hcupT hq0t map0 _ hy
        exact hflat.trans (bridge hcupT hcupNat hnat ((e dCup).toLinearMap goalCup))
      · have hstd : classOnDOf t ℓ h β =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
              (show 2 * ℓ.val + (t - 2 * ℓ.val - 2) = t - 2 by omega))
            (rationalCohomologyCupOnHC TD (2 * ℓ.val) (t - 2 * ℓ.val - 2)
              (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                (show 2 * ((ℓ.val - 1) + 1) = 2 * ℓ.val by omega)) (pPow (ℓ.val - 1)))
              (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTop β)) := by
          dsimp only [classOnDOf]
          rw [dite_eq_right hl0]
        rw [hstd, hπ]
        let fπ : TD ⟶ TZ :=
          TopCat.ofHom (Point.continuousMap (masterExceptionalProj YX I))
        let q0 : ℕ := t - 2 * ℓ.val - 2
        let qExc : ℕ := ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2
        let dCup : ℕ := (2 * ℓ.val) + qExc
        let dNat : ℕ := ((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ).toNat
        let powC : Cohomology ℚ TD (2 * ℓ.val) :=
          Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
            (show 2 * ((ℓ.val - 1) + 1) = 2 * ℓ.val by omega)) (pPow (ℓ.val - 1))
        let map0 : Cohomology ℚ TD q0 := cohomologyMap ℚ q0 fπ β
        have hs : (ℓ.val - 1) + 1 = ℓ.val := by omega
        have hp : 2 * ((ℓ.val - 1) + 1) = 2 * ℓ.val := by omega
        have hq : q0 = qExc := by omega
        have hsum : (2 * ℓ.val) + q0 = dCup := by omega
        have houter : (2 * ℓ.val) + q0 = t - 2 := by omega
        have hcupT : dCup = t - 2 := by omega
        have hcupNat : dCup = dNat := by omega
        have hnat : dNat = t - 2 := by omega
        let goalPower :=
          (singularCohomologyCupPower TD (K := ℚ)
            ((e 2).symm
              ((integralToRationalCohomology TD 2)
                (algebraicLineBundleFirstChernClass YD (n - 1)
                  (cartierDivisorRestrictedBundle I.exceptionalDivisor hCart))))).1 ℓ.val
        have hleft : (e (2 * ℓ.val)).symm powC = goalPower := by
          have hpowIdx : ∀ {a b : ℕ} (eab : a = b)
              (P : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
              Eq.mp (congrArg (fun k =>
                  (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type))
                (congrArg (fun k : ℕ => 2 * k) eab))
                ((singularCohomologyCupPower TD (K := ℚ) P).1 a) =
              (singularCohomologyCupPower TD (K := ℚ) P).1 b := by
            intro a b eab P
            subst eab
            rfl
          have hcongP : ∀ {P Q : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2},
              P = Q →
              (singularCohomologyCupPower TD (K := ℚ) P).1 ℓ.val =
                (singularCohomologyCupPower TD (K := ℚ) Q).1 ℓ.val := by
            intro P Q ePQ
            subst ePQ
            rfl
          have hpowC : powC =
              Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hp) (pPow (ℓ.val - 1)) :=
            mpIrr _ (congrArg (fun k => (Cohomology ℚ TD k : Type)) hp) _
          calc (e (2 * ℓ.val)).symm powC
              = (e (2 * ℓ.val)).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hp)
                    (pPow (ℓ.val - 1))) := by rw [hpowC]
            _ = Eq.mp (congrArg (fun k =>
                    (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hp)
                  ((e (2 * ((ℓ.val - 1) + 1))).symm (pPow (ℓ.val - 1))) := eCastS hp _
            _ = Eq.mp (congrArg (fun k =>
                    (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hp)
                  ((singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).1 ((ℓ.val - 1) + 1)) := by
                  rw [hpow]
            _ = Eq.mp (congrArg (fun k =>
                    (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type))
                  (congrArg (fun k : ℕ => 2 * k) hs))
                  ((singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).1 ((ℓ.val - 1) + 1)) :=
                  mpIrr _ _ _
            _ = (singularCohomologyCupPower TD (K := ℚ) ((e 2).symm pQ)).1 ℓ.val := hpowIdx hs _
            _ = goalPower := hcongP (congrArg (e 2).symm hO1)
        let goalMap : Cohomology ℚ TD qExc :=
          cohomologyMap ℚ qExc fπ
            ((eqToIso (congrArg (Cohomology ℚ TZ) hq)).toLinearEquiv.toLinearMap β)
        have hmap : goalMap =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hq) map0 :=
          (mapIsoIn hq fπ β).symm
        let ourCup :=
          TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            (2 * ℓ.val) q0 ((2 * ℓ.val) + q0) rfl goalPower ((e q0).symm map0)
        let goalCup :=
          TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            (2 * ℓ.val) qExc ((2 * ℓ.val) + qExc) rfl goalPower
            ((e qExc).symm.toLinearMap goalMap)
        have hfrom : rationalCohomologyCupOnHC TD (2 * ℓ.val) q0 powC map0 =
            (e ((2 * ℓ.val) + q0)).toLinearMap ourCup := by
          rw [cupFromSing, hleft]
        have hright : (e qExc).symm.toLinearMap goalMap =
            Eq.mp (congrArg (fun k =>
                (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hq)
              ((e q0).symm map0) := by
          rw [LinearEquiv.coe_toLinearMap]
          calc (e qExc).symm goalMap
              = (e qExc).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hq) map0) := by rw [hmap]
            _ = Eq.mp (congrArg (fun k =>
                  (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hq)
                  ((e q0).symm map0) := eCastS hq _
        have hcups : goalCup =
            Eq.mp (congrArg (fun k =>
                (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hsum)
              ourCup := by
          have raw := cupCastQ hq goalPower ((e q0).symm map0)
          rw [← hright] at raw
          calc goalCup
              = Eq.mp (congrArg (fun k =>
                    (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type))
                  (congrArg (fun q => (2 * ℓ.val) + q) hq)) ourCup := raw
            _ = Eq.mp (congrArg (fun k =>
                    (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) hsum)
                  ourCup := mpIrr _ _ _
        have hmid : (e ((2 * ℓ.val) + q0)).toLinearMap ourCup =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hsum.symm)
              ((e dCup).toLinearMap goalCup) :=
          pullGoal hsum ourCup goalCup hcups
        have houterEq : Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) houter)
              ((e ((2 * ℓ.val) + q0)).toLinearMap ourCup) =
            Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) hcupT)
              ((e dCup).toLinearMap goalCup) := by
          rw [hmid, castTrans]
        exact (congrArg (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type)) houter)) hfrom).trans
          (houterEq.trans (bridge hcupT hcupNat hnat ((e dCup).toLinearMap goalCup)))
    have hγ' : Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
          (show t - 2 = (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat by omega)) (classOnDOf t ℓ h β) =
        (eqToIso (congrArg (Cohomology ℚ TD) (show 2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) = (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat by omega))).toLinearEquiv.toLinearMap ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2))).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).toLinearMap (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * ℓ.val) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) (2 * ℓ.val + (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)) rfl ((singularCohomologyCupPower TD (K := ℚ) ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).symm ((integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) (cartierDivisorRestrictedBundle I.exceptionalDivisor (blowupExceptionalDivisor_isEffectiveCartier I)))))).1 ℓ.val) ((((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv).symm.toLinearMap (cohomologyMap ℚ (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2) (TopCat.ofHom (Point.continuousMap (masterExceptionalProj YX I))) ((eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX))))) (show (t - 2 * ℓ.val - 2) = ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap β₁ : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ YX.hom)))) (((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 * ℓ.val - 2)))))) := by
      have hcollapse : ∀ {α β : Type} (e₁ : α = β) (e₂ : β = α) (y : α),
          Eq.mp e₂ (Eq.mp e₁ y) = y := by
        intro _ _ e₁ e₂ y
        subst e₁
        cases e₂
        rfl
      rw [hγ]
      exact hcollapse _ _ _
    refine Eq.trans (hgysinQform _) ?_
    refine Eq.trans (b := Eq.mp (congrArg (fun k => (Cohomology ℚ TB k : Type))
              (show ((((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat) = t by omega))
            (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                (dite_eq_left (show (0 : ℤ) ≤ (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)) - (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) by omega)))
              (complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n)
                (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ))
                (Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type))
                    (dite_eq_left (show (0 : ℤ) ≤ (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)) by omega))).symm
                  (Eq.mp (congrArg (fun k => (Cohomology ℚ TD k : Type))
                    (show t - 2 = (((((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) - 2 : ℕ) : ℤ)).toNat by omega)) (classOnDOf t ℓ h β)))))) ?_ ?_
    · rw [hGpack, hGdeg]
    · rw [hγ', hcenter, hexc, castCast]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castIsoMap,
        castEqToHom, castTrans]
      rfl
  have hsrc : ∀ t : ℕ, Function.Bijective
      (fun p : (Cohomology ℚ TX t : Type) ×
        (Π ℓ : Fin (r - 1), if _h : 2 * ℓ.val + 2 ≤ t then
          (Cohomology ℚ TZ (t - 2 * ℓ.val - 2) : Type) else PUnit) =>
        φ t p.1 + ∑ ℓ : Fin (r - 1),
          (if h : 2 * ℓ.val + 2 ≤ t then
            LinearEquiv.cast (R := ℚ) (M := fun k => (Cohomology ℚ TB k : Type))
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                have _hi := h; omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2)
              (Eq.mp (α := if _h : 2 * ℓ.val + 2 ≤ t then Cohomology ℚ TZ (t - 2 * ℓ.val - 2) else PUnit)
                (β := Cohomology ℚ TZ (t - 2 * ℓ.val - 2)) (dite_eq_left h) (p.2 ℓ)))
          else 0)) := by
    intro t
    have hfun : (fun p : (Cohomology ℚ TX t : Type) ×
        (Π ℓ : Fin (r - 1), if _h : 2 * ℓ.val + 2 ≤ t then
          (Cohomology ℚ TZ (t - 2 * ℓ.val - 2) : Type) else PUnit) =>
        cohomologyMap ℚ t φTop p.1 + ∑ ℓ : Fin (r - 1), termQ t ℓ (p.2 ℓ)) =
        (fun p : (Cohomology ℚ TX t : Type) ×
        (Π ℓ : Fin (r - 1), if _h : 2 * ℓ.val + 2 ≤ t then
          (Cohomology ℚ TZ (t - 2 * ℓ.val - 2) : Type) else PUnit) =>
        φ t p.1 + ∑ ℓ : Fin (r - 1),
          (if h : 2 * ℓ.val + 2 ≤ t then
            LinearEquiv.cast (R := ℚ) (M := fun k => (Cohomology ℚ TB k : Type))
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                have _hi := h; omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2)
              (Eq.mp (α := if _h : 2 * ℓ.val + 2 ≤ t then Cohomology ℚ TZ (t - 2 * ℓ.val - 2) else PUnit)
                (β := Cohomology ℚ TZ (t - 2 * ℓ.val - 2)) (dite_eq_left h) (p.2 ℓ)))
          else 0)) := by
      funext ⟨a, w⟩
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : 2 * ℓ.val + 2 ≤ t
      · have hterm : termQ t ℓ (w ℓ) =
            gysinQ t (by omega)
              (classOnDOf t ℓ h (Eq.mp (dite_eq_left h) (w ℓ))) :=
          dite_eq_left h
        have h1 : (if h' : 2 * ℓ.val + 2 ≤ t then
            LinearEquiv.cast (R := ℚ) (M := fun k => (Cohomology ℚ TB k : Type))
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by
                have _hi := h'; omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2) (Eq.mp (dite_eq_left h') (w ℓ)))
          else 0) =
            LinearEquiv.cast (R := ℚ) (M := fun k => (Cohomology ℚ TB k : Type))
              (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by omega)
              (centerDegMap ℓ (t - 2 * ℓ.val - 2) (Eq.mp (dite_eq_left h) (w ℓ))) :=
          dite_eq_left h
        rw [hterm, hmatch t ℓ h (Eq.mp (dite_eq_left h) (w ℓ)), h1]
      · have hterm : termQ t ℓ (w ℓ) = 0 := dite_eq_right h
        rw [hterm, dite_eq_right h]
    rw [← hfun]
    exact hQbij t
  have hblock := blowupDecompositionMap_bijective_hblock_generic φ centerDegMap hsrc
  have hsplit := ordinaryBlowupGradedAssembly (R := ℚ) (r := r)
    (X := fun k => (Cohomology ℚ TX k : Type))
    (Z := fun k => (Cohomology ℚ TZ k : Type))
    (B := fun k => (Cohomology ℚ TB k : Type)) φ centerDegMap hblock
  have hdec := blowupDecompositionMap_eq_graded_splitting fX n r I hr hrn
  rw [hdec]
  exact hsplit.comp (LinearEquiv.prodCongr (LinearEquiv.refl ℚ _)
    (DirectSum.linearEquivFunOnFintype ℚ (Fin (r - 1))
      (fun _ => ⨁ k : ℕ, (Cohomology ℚ TZ k : Type))).symm).bijective

end HodgeAtoms
