module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.borel_projective_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.relation_specialization
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.borel_fibre_nonzero
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.borel_stage_atlas

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- In a projective bundle, a class vanishing on a fixed hyperplane gives
an ordinary relation on that hyperplane via the coefficients on a section. -/
theorem borel_projective_section_relation
    {Y Z D : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    (hD : ∀ (t : ℂˣ) (x : D), t • x = x) (hZ : ∀ (t : ℂˣ) (x : Z), t • x = x)
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (x : Y), f (t • x) = t • f x)
    (j : C(D, Y)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    (s : C(Z, Y)) (hs : ∀ (t : ℂˣ) (x : Z), s (t • x) = t • s x)
    (hfs : f.comp s = ContinuousMap.id Z)
    (r : ℕ) (hr : 2 ≤ r) (c : borelRingFamily Y 2) (a : borelRingFamily Y (2 * r))
    (p₂ : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (u : Fin (r + 1) → OrdinaryCohomologyRing Z ℂ)
    (hp : ∀ z : Z, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : D | f (j x) = z})) 2 p₂ ≠ 0) :
    let p : OrdinaryCohomologyRing D ℂ := DirectSum.of _ 2 p₂
    let h := DirectSum.of (borelRingFamily Y) 2 c
    let V := DirectSum.of (borelRingFamily Y) (2 * r) a
    let S := borelCohomologyRingPullback (R := ℂ) s hs
    let J := borelCohomologyRingPullback (R := ℂ) j hj
    S h = -borelLambda Z ℂ → J h = ordinaryToBorelCohomology D hD p →
    S V = (∑ i : Fin (r + 1), ordinaryToBorelCohomology Z hZ (u i) *
      (-borelLambda Z ℂ) ^ (r - i.val)) → J V = 0 →
    ∀ (m : ℕ) (U : Fin m → Set Z),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      (∀ i, ∃ e : TopCat.of (f ⁻¹' U i) ≅ TopCat.of (U i × TauCeti.ComplexProjectiveSpace r),
        ∀ x, ((e.hom x).1 : Z) = f x.val) →
    (∑ i : Fin (r + 1), ordinaryCohomologyPullback ℂ (f.comp j) (u i) * p ^ (r - i.val)) = 0 := by
  intro p h V S J hS hJ hSV hJV l W hwo hwc hwt
  obtain ⟨m, U, ho, hc, ht⟩ := borel_stage_finite_atlas f hf
    (TauCeti.ComplexProjectiveSpace r) l W hwo hwc hwt (2 * r)
  have hne := borel_fibre_nonzero_of_fixed_pullback hD f hf j hj
    (show 2 < 2 * r by omega) c p₂ hJ hp
  obtain ⟨v, hv⟩ := borel_projective_power_expansion f hf (r + 1) (2 * r)
    (by omega) c a hne m U ho hc ht
  change V = ∑ i, borelCohomologyRingPullback (R := ℂ) f hf (v i) * h ^ i.val at hv
  have hfj : ∀ (t : ℂˣ) (x : D), (f.comp j) (t • x) = t • (f.comp j) x := by
    intro t x
    simp only [ContinuousMap.comp_apply, hj, hf]
  have he : ∀ (t : ℂˣ) (x : Z), (f.comp s) (t • x) = t • (f.comp s) x := by
    intro t x
    simp only [ContinuousMap.comp_apply, hs, hf]
  have sec (x : BorelCohomologyRing Z ℂ) : S (borelCohomologyRingPullback f hf x) = x :=
    (borelCohomologyRingPullback_comp f hf s hs he x).symm.trans
      (borelCohomologyRingPullback_eq_id_apply _ he (fun _ _ => rfl) hfs x)
  have hyp (x : BorelCohomologyRing Z ℂ) : J (borelCohomologyRingPullback f hf x) =
      borelCohomologyRingPullback (f.comp j) hfj x :=
    (borelCohomologyRingPullback_comp f hf j hj hfj x).symm
  refine borel_relation_of_two_restrictions hD hZ (f.comp j) hfj p₂ r u v Fin.val ?_ ?_
  · refine hSV.symm.trans ((congrArg S hv).trans ?_)
    simp only [map_sum, map_mul, map_pow, sec, hS]
  · refine Eq.trans ?_ ((congrArg J hv).symm.trans hJV)
    simp only [map_sum, map_mul, map_pow, hyp, hJ, p]

end HodgeAtoms
