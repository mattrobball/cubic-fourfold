module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
import Mathlib.Tactic.Abel
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.projective_section_relation
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The pullback of a class along a composite can be evaluated using any equal map. -/
theorem borelPullback_factor
    {A B W : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (f : C(B, W)) (hf : ∀ (t : ℂˣ) (x : B), f (t • x) = t • f x)
    (g : C(A, B)) (hg : ∀ (t : ℂˣ) (x : A), g (t • x) = t • g x)
    (h : C(A, W)) (hh : ∀ (t : ℂˣ) (x : A), h (t • x) = t • h x)
    (eq : f.comp g = h) (x : BorelCohomologyRing W ℂ) :
    borelCohomologyRingPullback g hg (borelCohomologyRingPullback f hf x) =
      borelCohomologyRingPullback h hh x := by
  subst h
  exact (borelCohomologyRingPullback_comp f hf g hg hh x).symm

/-- Restrict two ambient classes to a projective bundle. Subtracting the
parameter from the divisor class gives a generator on the fibres. -/
theorem borel_projective_ambient_relation
    {W Y Z D B : Type} [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (hD : ∀ (t : ℂˣ) (x : D), t • x = x) (hZ : ∀ (t : ℂˣ) (x : Z), t • x = x)
    (hB : ∀ (t : ℂˣ) (x : B), t • x = x)
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (x : Y), f (t • x) = t • f x)
    (j : C(D, Y)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    (s : C(Z, Y)) (hs : ∀ (t : ℂˣ) (x : Z), s (t • x) = t • s x)
    (i : C(Y, W)) (hi : ∀ (t : ℂˣ) (x : Y), i (t • x) = t • i x)
    (k : C(D, B)) (hk : ∀ (t : ℂˣ) (x : D), k (t • x) = t • k x)
    (b : C(B, W)) (hb : ∀ (t : ℂˣ) (x : B), b (t • x) = t • b x)
    (z : C(Z, W)) (hz : ∀ (t : ℂˣ) (x : Z), z (t • x) = t • z x)
    (π : C(D, Z)) (hfs : f.comp s = ContinuousMap.id Z) (hfj : f.comp j = π)
    (his : i.comp s = z) (hij : i.comp j = b.comp k)
    (r : ℕ) (hr : 2 ≤ r) (c : borelRingFamily W 2) (a : borelRingFamily W (2 * r))
    (q : OrdinaryCohomologyRing B ℂ)
    (p₂ : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (u : Fin (r + 1) → OrdinaryCohomologyRing Z ℂ)
    (hp : ∀ x : Z, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {y : D | π y = x})) 2 p₂ ≠ 0) :
    let p : OrdinaryCohomologyRing D ℂ := DirectSum.of _ 2 p₂
    let H := DirectSum.of (borelRingFamily W) 2 c
    let V := DirectSum.of (borelRingFamily W) (2 * r) a
    let S := borelCohomologyRingPullback (R := ℂ) z hz
    let J := borelCohomologyRingPullback (R := ℂ) b hb
    ordinaryCohomologyPullback ℂ k q = -p →
    S H = 0 → J H = borelLambda B ℂ - ordinaryToBorelCohomology B hB q →
    S V = (∑ l : Fin (r + 1), ordinaryToBorelCohomology Z hZ (u l) *
      (-borelLambda Z ℂ) ^ (r - l.val)) → J V = 0 →
    ∀ (m : ℕ) (U : Fin m → Set Z),
      (∀ l, IsOpen (U l)) → (⋃ l, U l) = Set.univ →
      (∀ l, ∃ e : TopCat.of (f ⁻¹' U l) ≅ TopCat.of (U l × TauCeti.ComplexProjectiveSpace r),
        ∀ x, ((e.hom x).1 : Z) = f x.val) →
    (∑ l : Fin (r + 1), ordinaryCohomologyPullback ℂ π (u l) * p ^ (r - l.val)) = 0 := by
  intro p H V S J hq hS hJ hSV hJV m U ho hc ht
  subst π
  let I := borelCohomologyRingPullback (R := ℂ) i hi
  let K := borelCohomologyRingPullback (R := ℂ) k hk
  have sec (x : BorelCohomologyRing W ℂ) :
      borelCohomologyRingPullback s hs (I x) = S x := borelPullback_factor i hi s hs z hz his x
  have hyp (x : BorelCohomologyRing W ℂ) :
      borelCohomologyRingPullback j hj (I x) = K (J x) := by
    have hbk : ∀ (t : ℂˣ) (x : D), (b.comp k) (t • x) = t • (b.comp k) x := by
      intro t x
      simp only [ContinuousMap.comp_apply, hk, hb]
    exact (borelPullback_factor i hi j hj _ hbk hij x).trans
      (borelCohomologyRingPullback_comp b hb k hk hbk x)
  obtain ⟨l, hl⟩ := borelLambda_degree_two W ℂ
  let R := borelRestriction (ModuleCat.of ℂ ℂ) i hi
  have hgen : DirectSum.of (borelRingFamily Y) 2 ((R 2).hom (c - l)) =
      I (H - borelLambda W ℂ) := by
    rw [hl]
    dsimp only [H]
    rw [← map_sub]
    exact (borelCohomologyRingPullback_apply_of (R := ℂ) i hi 2 (c - l)).symm
  have htop : DirectSum.of (borelRingFamily Y) (2 * r) ((R (2 * r)).hom a) = I V :=
    (borelCohomologyRingPullback_apply_of (R := ℂ) i hi (2 * r) a).symm
  refine borel_projective_section_relation hD hZ f hf j hj s hs hfs r hr
    ((R 2).hom (c - l)) ((R (2 * r)).hom a) p₂ u hp ?_ ?_ ?_ ?_ m U ho hc ht
  · rw [hgen, sec, map_sub, hS, zero_sub]
    exact congrArg Neg.neg (borelCohomologyRingPullback_lambda (R := ℂ) z hz)
  · rw [hgen, hyp, map_sub J, hJ]
    dsimp only [K, J]
    rw [borelCohomologyRingPullback_lambda, map_sub, map_sub,
      borelCohomologyRingPullback_lambda, borelCohomologyRingPullback_ordinaryToBorel hD hB k hk,
      hq, map_neg]
    change _ = ordinaryToBorelCohomology D hD p
    abel
  · rw [htop, sec, hSV]
  · rw [htop, hyp, hJV, map_zero]

end HodgeAtoms
