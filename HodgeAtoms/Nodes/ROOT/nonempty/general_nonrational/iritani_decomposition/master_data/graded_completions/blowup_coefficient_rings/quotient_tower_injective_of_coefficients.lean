module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches


@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- A map of quotient tower limits is injective if its matched coefficients detect membership
in each source submodule and descend to the corresponding source quotient. -/
@[blueprint "quotient_tower_injective_of_coefficients"]
theorem quotientTowerInjectiveOfCoefficients
    {R : Type*} [CommRing R]
    {P Q : Type*} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {G : ℤ → Submodule R P} {H : ℤ → Submodule R Q}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {L : ∀ w : ℤ, ℕ → Submodule R (H w)}
    {J : ℕ → Ideal P} {I : ℕ → Ideal Q}
    {algG : ∀ a : R, algebraMap R P a ∈ G 0}
    {algH : ∀ a : R, algebraMap R Q a ∈ H 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    {mulH : ∀ u v (x : H u) (y : H v), (x : Q) * y ∈ H (u + v)}
    (source : QuotientComponentProductData G K J algG mulG)
    (target : QuotientComponentProductData H L I algH mulH)
    (w : ℤ) (f : (source.quotientTower w).lim →ₗ[R] (target.quotientTower w).lim)
    {C : Type*} (survives : ℕ → C → Prop) (oldCoefficient : C → G w →ₗ[R] R)
    (hsep : ∀ n a, a ∈ K w n ↔ ∀ c, survives n c → oldCoefficient c a = 0)
    (hmatch : ∀ n c, survives n c →
      ∃ N : ℕ, ∃ newCoefficient : H w →ₗ[R] R,
        quotientTowerCoefficientMatches source target w f N
          (oldCoefficient c) newCoefficient) :
    Function.Injective f := by
  classical
  let e := source.quotientTowerLimEquiv w
  let eTgt := target.quotientTowerLimEquiv w
  let g := (eTgt.toLinearMap.comp f).comp e.symm.toLinearMap
  suffices hg : Function.Injective g by
    intro u v huv
    apply e.injective
    apply hg
    change eTgt (f (e.symm (e u))) = eTgt (f (e.symm (e v)))
    simp only [e.symm_apply_apply, huv]
  let V := (source.quotientTower w).lim.map
    (LinearEquiv.piCongrRight (TauCeti.ModuleTower.quotientsObjEquiv (K w)
      (source.kernel_antitone w))).toLinearMap
  let T := (target.quotientTower w).lim.map
    (LinearEquiv.piCongrRight (TauCeti.ModuleTower.quotientsObjEquiv (L w)
      (target.kernel_antitone w))).toLinearMap
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup T := Module.addCommMonoidToAddCommGroup R
  suffices hkernel : ∀ y, g y = 0 → y = 0 by
    intro u v huv
    have huv₀ : g (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (hkernel (u - v) huv₀)
  intro y hy
  refine Subtype.ext (funext fun n => ?_)
  change y.1 n = (0 : G w ⧸ K w n)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (K w n) (y.1 n)
  let x := e.symm y
  have he : e x = y := e.apply_symm_apply y
  have lower {i j : ℕ} (hij : i ≤ j) (b : G w)
      (hb : y.1 j = Submodule.Quotient.mk b) :
      y.1 i = Submodule.Quotient.mk b := by
    have h := (source.quotientTower w).transitionOfLE_coe_lim x hij
    have ht := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w)
      (source.kernel_antitone w) i) h
    change TauCeti.ModuleTower.quotientsObjEquiv (K w) (source.kernel_antitone w) i
      ((TauCeti.ModuleTower.quotients (K w) (source.kernel_antitone w)).transitionOfLE hij
        (x.1 j)) = _ at ht
    have hfactor := TauCeti.ModuleTower.quotientsObjEquiv_transitionOfLE (K w)
      (source.kernel_antitone w) hij (x.1 j)
    have hcompat := hfactor.symm.trans ht
    change Submodule.factor (source.kernel_antitone w hij) ((e x).1 j) = (e x).1 i at hcompat
    rw [he, hb] at hcompat
    exact hcompat.symm.trans (Submodule.factor_mk (source.kernel_antitone w hij) b)
  have haK : a ∈ K w n := by
    apply (hsep n a).mpr
    intro c hc
    obtain ⟨N, new, hm⟩ := hmatch n c hc
    obtain ⟨k, hk⟩ := hm
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (K w (max n k)) (y.1 (max n k))
    have hbn := lower (le_max_left n k) b hb.symm
    have hbk := lower (le_max_right n k) b hb.symm
    have hzero := hk y b 0 hbk (by
      change (g y).1 N = Submodule.Quotient.mk 0
      rw [hy, Submodule.Quotient.mk_zero]
      rfl)
    have hb0 : oldCoefficient c b = 0 := by simpa using hzero.symm
    have hsub : a - b ∈ K w n := (Submodule.Quotient.eq (K w n)).mp (ha.trans hbn)
    have h := (hsep n (a - b)).mp hsub c hc
    rwa [map_sub, hb0, sub_zero] at h
  exact ha.symm.trans ((Submodule.Quotient.mk_eq_zero (K w n)).mpr haK)

end HodgeAtoms.BlowupCoefficientRings
