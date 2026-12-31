module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coordinate_eq_zero_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Extension of one graded Laurent scalar coordinate from a source degree piece to the
source quotient tower limit, under coefficient control at every Laurent cutoff. -/
@[blueprint "cone_laurent_extend_one_scalar_coordinate"]
theorem coneLaurentExtendOneScalarCoordinate
    (R : Type) [CommRing R] (P : Type) [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (src : HodgeAtoms.QuotientComponentProductData G K J algG mulG)
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (w r : ℤ) (g : G w →ₗ[R] GS r)
    (hg : ∀ M : ℕ, ∃ K₀ : ℕ, ∀ a : G w, a ∈ K w K₀ →
      ∀ (j : ℕ) (k : ℤ), k < (M : ℤ) → laur.coefficient j k ((g a : GS r) : S) = 0) :
    ∃ f : (src.quotientTower w).lim →ₗ[R] GS r,
      ∀ M : ℕ, ∃ K₀ : ℕ, ∀ (x : (src.quotientTower w).lim) (a : G w),
        (src.quotientTowerLimEquiv w x).1 K₀ = Submodule.Quotient.mk a →
        ((laur.degreeEquiv r).symm (f x)).1 M =
          ((laur.degreeEquiv r).symm (g a)).1 M := by
  classical
  choose K0 hK0 using hg
  -- The level-`M` Laurent projection of `g`, through the inverse degree equivalence.
  let proj (M : ℕ) := ((TauCeti.ModuleTower.quotients _ _).limπ M).comp
    ((laur.degreeEquiv r).symm.toLinearMap.comp g)
  have hproj_apply : ∀ (M : ℕ) (a : G w),
      proj M a = ((laur.degreeEquiv r).symm (g a)).1 M := by
    intro M a
    simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TauCeti.ModuleTower.limπ_apply]
  have hker : ∀ M : ℕ, K w (K0 M) ≤ LinearMap.ker (proj M) := by
    intro M a ha
    rw [LinearMap.mem_ker, hproj_apply]
    exact (laur.coordinate_eq_zero_iff r (g a) M).2
      (fun j k hk => hK0 M a ha j k hk)
  let φ (M : ℕ) := (K w (K0 M)).liftQ (proj M) (hker M)
  have hφ_mk : ∀ (M : ℕ) (a : G w),
      φ M (Submodule.Quotient.mk a) = proj M a := fun M a => rfl
  let coord (n : ℕ) : (src.quotientTower w).lim →ₗ[R] (G w ⧸ K w n) :=
    (LinearMap.proj n).comp
      ((Submodule.subtype _).comp (src.quotientTowerLimEquiv w).toLinearMap)
  have hcoord_apply : ∀ (n : ℕ) (x : (src.quotientTower w).lim),
      coord n x = (src.quotientTowerLimEquiv w x).1 n := fun n x => rfl
  let θ (M : ℕ) := (φ M).comp (coord (K0 M))
  have hθ_rep : ∀ (M : ℕ) (x : (src.quotientTower w).lim) (a : G w),
      (src.quotientTowerLimEquiv w x).1 (K0 M) = Submodule.Quotient.mk a →
      θ M x = proj M a := by
    intro M x a ha
    simp only [θ, LinearMap.comp_apply, hcoord_apply, ha, hφ_mk]
  have hcomp : ∀ M : ℕ,
      (TauCeti.ModuleTower.quotients _ _).transition M ∘ₗ θ (M + 1) = θ M := by
    intro M
    ext x
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (K w (max (K0 M) (K0 (M + 1))))
      ((src.quotientTowerLimEquiv w x).1 (max (K0 M) (K0 (M + 1))))
    have hrep : ∀ (n : ℕ) (h : n ≤ max (K0 M) (K0 (M + 1))),
        (src.quotientTowerLimEquiv w x).1 n = Submodule.Quotient.mk a := by
      intro n hn
      have hfact := src.quotientTowerLimEquiv_factor w x hn
      have hmk : Submodule.Quotient.mk a =
          (K w (max (K0 M) (K0 (M + 1)))).mkQ a :=
        (Submodule.mkQ_apply _ a).symm
      rw [← ha, hmk, Submodule.factor_mk] at hfact
      exact hfact.symm
    rw [LinearMap.comp_apply,
      hθ_rep (M + 1) x a (hrep (K0 (M + 1)) (le_max_right _ _)),
      hθ_rep M x a (hrep (K0 M) (le_max_left _ _)),
      hproj_apply, hproj_apply]
    exact (TauCeti.ModuleTower.mem_lim _).1
      ((laur.degreeEquiv r).symm (g a)).2 M
  let compatMap := (TauCeti.ModuleTower.quotients _ _).limLift θ hcomp
  refine ⟨(laur.degreeEquiv r).toLinearMap.comp compatMap, ?_⟩
  intro M
  refine ⟨K0 M, ?_⟩
  intro x a ha
  have h1 : (laur.degreeEquiv r).symm
      ((laur.degreeEquiv r).toLinearMap.comp compatMap x) = compatMap x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  have h2 : (compatMap x).1 M = θ M x :=
    (TauCeti.ModuleTower.quotients _ _).coe_limLift_apply θ hcomp x M
  rw [h1, h2, hθ_rep M x a ha, hproj_apply]

end HodgeAtoms.BlowupCoefficientRings
