module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.controlled_into_completion_component_map

public section
namespace HodgeAtoms
open CategoryTheory
open scoped DirectSum

/-- A graded algebra map into an already completed target with uniform truncation control
extends to a truncation-continuous algebra map between completions, and every value in its
image is approximated at any target precision by the image of a polynomial. -/
@[blueprint "controlled_into_completion_alg_hom"]
theorem controlledIntoCompletionAlgHom
    {R : Type} [CommRing R]
    {P Q : Type} [Ring P] [Ring Q]
    [Algebra R P] [Algebra R Q]
    {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
    {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
    {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
    {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
    {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
    {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
    {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
    {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
    (sQ : QuotientComponentProductData GP KP JP algP mulP)
    (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
    (φ : P →ₐ[R] degreewiseBulkCoordinateCompletion tQ)
    (hgraded : ∀ (w : ℤ) (p : GP w) (u : ℤ), u ≠ w →
      degreewiseCompletionComponent tQ (φ p.val) u = 0)
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ JP m, ∀ w : ℤ,
      (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (φ x) w) = 0) :
    ∃ σ : degreewiseBulkCoordinateCompletion sQ →ₐ[R] degreewiseBulkCoordinateCompletion tQ,
      (∀ p : P, σ (degreewiseCompletionCanonicalMap sQ p) = φ p) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion sQ,
        (∀ w : ℤ, (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) = 0) →
        ∀ w : ℤ, (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (σ x) w) = 0) ∧
      (∀ (x : degreewiseBulkCoordinateCompletion sQ) (n : ℕ), ∃ p : P,
        ∀ w : ℤ, (tQ.quotientTower w).limπ n
          (degreewiseCompletionComponent tQ (σ x - φ p) w) = 0) := by
  classical
  let : ∀ w : ℤ, AddCommGroup ↥((tQ.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let : ∀ w : ℤ, AddCommGroup ↥((sQ.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  obtain ⟨G, hGS, hGM, hGC, hGP⟩ :=
    controlledIntoCompletionComponentMap sQ tQ φ hgraded hcontrol
  let σ : degreewiseBulkCoordinateCompletion sQ →ₐ[R] degreewiseBulkCoordinateCompletion tQ :=
    (BlowupCoefficientRings.degreewiseCompletionAlgHom sQ tQ G hGS hGM).hom
  have hσLin : ∀ x : degreewiseBulkCoordinateCompletion sQ,
      (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from σ x) =
        DirectSum.lmap (R := R) G x := by
    intro x
    have hEq : (DirectSum.toModule R ℤ _
        (fun w => (DirectSum.lof R ℤ (fun j => ↥((tQ.quotientTower j).lim)) w).comp (G w))) =
        DirectSum.lmap (R := R) G := by
      apply DirectSum.linearMap_ext R
      intro i
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof]
    exact LinearMap.congr_fun hEq x
  have hσComp : ∀ (x : degreewiseBulkCoordinateCompletion sQ) (w : ℤ),
      degreewiseCompletionComponent tQ (σ x) w =
        G w (degreewiseCompletionComponent sQ x w) := by
    intro x w
    change (show ⨁ i : ℤ, ↥((tQ.quotientTower i).lim) from σ x) w = _
    rw [hσLin x]
    exact DirectSum.lmap_apply G x w
  have hext : ∀ p : P, σ (degreewiseCompletionCanonicalMap sQ p) = φ p := by
    intro p
    let eG : (⨁ w : ℤ, ↥(GP w)) ≃ₗ[R] P :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap GP) sQ.internal
    obtain ⟨y, hy⟩ := eG.surjective p
    subst hy
    induction y using DirectSum.induction_on with
    | zero => simp
    | of w g =>
      have he : eG (DirectSum.of (fun u => ↥(GP u)) w g) = (g : P) := by
        change DirectSum.coeLinearMap GP (DirectSum.of (fun u => ↥(GP u)) w g) = _
        rw [DirectSum.coeLinearMap_of]
      rw [he, degreewiseCompletionCanonicalMap_of_mem sQ w g]
      apply DFinsupp.ext
      intro u
      have hcu : degreewiseCompletionComponent tQ
          (σ (DirectSum.of (fun v => ↥((sQ.quotientTower v).lim)) w
            (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) g))) u =
          G u (degreewiseCompletionComponent sQ
            (DirectSum.of (fun v => ↥((sQ.quotientTower v).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) g)) u) :=
        hσComp _ u
      change degreewiseCompletionComponent tQ _ u = degreewiseCompletionComponent tQ (φ g.val) u
      rw [hcu]
      by_cases hu : u = w
      · subst hu
        have e1 : degreewiseCompletionComponent sQ
            (DirectSum.of (fun v => ↥((sQ.quotientTower v).lim)) u
              (TauCeti.ModuleTower.toLimQuotients (KP u) (sQ.kernel_antitone u) g)) u =
            TauCeti.ModuleTower.toLimQuotients (KP u) (sQ.kernel_antitone u) g :=
          DirectSum.of_eq_same u _
        rw [e1, hGP u g]
      · have e1 : degreewiseCompletionComponent sQ
            (DirectSum.of (fun v => ↥((sQ.quotientTower v).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) g)) u = 0 :=
          DirectSum.of_eq_of_ne w u _ hu
        rw [e1, map_zero, hgraded w g u hu]
    | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  have hcont : ∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion sQ,
      (∀ w : ℤ, (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) = 0) →
      ∀ w : ℤ, (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (σ x) w) = 0 := by
    intro n
    obtain ⟨m, hm⟩ := hGC n
    exact ⟨m, fun x hx w => by rw [hσComp x w]; exact hm w _ (hx w)⟩
  refine ⟨σ, hext, hcont, ?_⟩
  intro x n
  obtain ⟨m, hm⟩ := hcont n
  -- Choose a level-m representative in each supporting degree of x.
  let supp := (show ⨁ i : ℤ, ↥((sQ.quotientTower i).lim) from x).support
  have hrep : ∀ w : ℤ, ∃ g : GP w,
      TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m g =
        (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) := fun w =>
    TauCeti.ModuleTower.quotientsπ_surjective (KP w) (sQ.kernel_antitone w) m _
  let g : ∀ w : ℤ, GP w := fun w => Classical.choose (hrep w)
  have hg : ∀ w : ℤ, TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m (g w) =
      (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) := fun w =>
    Classical.choose_spec (hrep w)
  let p : P := ∑ w ∈ supp, (g w : P)
  refine ⟨p, ?_⟩
  have hcanon : ∀ w : ℤ, (sQ.quotientTower w).limπ m
      (degreewiseCompletionComponent sQ (x - degreewiseCompletionCanonicalMap sQ p) w) = 0 := by
    intro w
    have hcomp_add : degreewiseCompletionComponent sQ
        (x - degreewiseCompletionCanonicalMap sQ p) w +
        degreewiseCompletionComponent sQ (degreewiseCompletionCanonicalMap sQ p) w =
        degreewiseCompletionComponent sQ x w := by
      have h1 : (DirectSum.component R ℤ (fun i => ↥((sQ.quotientTower i).lim)) w)
          ((x - degreewiseCompletionCanonicalMap sQ p) + degreewiseCompletionCanonicalMap sQ p) =
          degreewiseCompletionComponent sQ x w :=
        congrArg (fun z => degreewiseCompletionComponent sQ z w) (sub_add_cancel _ _)
      exact (map_add (DirectSum.component R ℤ (fun i => ↥((sQ.quotientTower i).lim)) w) _ _).symm.trans h1
    have hcomp_sub : (sQ.quotientTower w).limπ m
        (degreewiseCompletionComponent sQ (x - degreewiseCompletionCanonicalMap sQ p) w) +
        (sQ.quotientTower w).limπ m
          (degreewiseCompletionComponent sQ (degreewiseCompletionCanonicalMap sQ p) w) =
        (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) := by
      rw [← map_add, hcomp_add]
    suffices h : (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) =
        (sQ.quotientTower w).limπ m
          (degreewiseCompletionComponent sQ (degreewiseCompletionCanonicalMap sQ p) w) by
      rw [h] at hcomp_sub
      exact (add_right_cancel (hcomp_sub.trans (zero_add _).symm))
    have hcp : degreewiseCompletionComponent sQ (degreewiseCompletionCanonicalMap sQ p) w =
        ∑ u ∈ supp, degreewiseCompletionComponent sQ
          (degreewiseCompletionCanonicalMap sQ (g u : P)) w := by
      simp only [p, map_sum]
      exact map_sum (DirectSum.component R ℤ (fun i => ↥((sQ.quotientTower i).lim)) w) _ supp
    rw [hcp]
    by_cases hw : w ∈ supp
    · rw [Finset.sum_eq_single w]
      · rw [degreewiseCompletionCanonicalMap_of_mem sQ w (g w)]
        have e1 : degreewiseCompletionComponent sQ
            (DirectSum.of (fun v => ↥((sQ.quotientTower v).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) (g w))) w =
            TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) (g w) :=
          DirectSum.of_eq_same w _
        rw [e1]
        have hcomp := LinearMap.congr_fun
          (TauCeti.ModuleTower.limπ_comp_toLimQuotients (KP w) (sQ.kernel_antitone w) m) (g w)
        exact (hg w).symm.trans hcomp.symm
      · intro u _ huw
        rw [degreewiseCompletionCanonicalMap_of_mem sQ u (g u)]
        exact DirectSum.of_eq_of_ne u w _ huw.symm
      · intro h; exact absurd hw h
    · have hx0 : degreewiseCompletionComponent sQ x w = 0 :=
        DFinsupp.notMem_support_iff.mp hw
      rw [hx0, Finset.sum_eq_zero]
      intro u hu
      have huw : w ≠ u := fun h => hw (h ▸ hu)
      rw [degreewiseCompletionCanonicalMap_of_mem sQ u (g u)]
      exact DirectSum.of_eq_of_ne u w _ huw
  have hres := hm (x - degreewiseCompletionCanonicalMap sQ p) hcanon
  intro w
  have hsub : σ x - φ p = σ (x - degreewiseCompletionCanonicalMap sQ p) := by
    rw [map_sub, hext p]
  rw [hsub]
  exact hres w

end HodgeAtoms
