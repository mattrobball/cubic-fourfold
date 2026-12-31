module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.projective_leray_hirsch_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- A projective-space atlas on the stage of the degree being computed suffices
for expansion in Borel cohomology in powers of a fibrewise nonzero class. -/
theorem borel_projective_power_expansion
    {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (R N : ℕ) (hR : 2 ≤ R)
    (c : borelRingFamily Y 2) (a : borelRingFamily Y N) :
    let F := borelApproximationMap f hf N
    let u := borelStageComponent Y N 2 c
    (∀ z : borelApproximation Z N, TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : borelApproximation Y N | F.hom x = z})) 2 u ≠ 0) →
    ∀ (m : ℕ) (U : Fin m → Set (borelApproximation Z N)),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      (∀ i, ∃ e : TopCat.of (F.hom ⁻¹' U i) ≅
        TopCat.of (U i × TauCeti.ComplexProjectiveSpace (R - 1)),
        ∀ x, ((e.hom x).1 : borelApproximation Z N) = F.hom x.val) →
      ∃ v : Fin R → BorelCohomologyRing Z ℂ,
        DirectSum.of (borelRingFamily Y) N a =
          ∑ i, borelCohomologyRingPullback (R := ℂ) f hf (v i) *
            DirectSum.of (borelRingFamily Y) 2 c ^ i.val := by
  intro F u hu m U ho hc ht
  let h : BorelCohomologyRing Y ℂ := DirectSum.of (borelRingFamily Y) 2 c
  let p : OrdinaryCohomologyRing (borelApproximation Y N) ℂ :=
    DirectSum.of (borelStageFamily Y N) 2 u
  let g := borelCohomologyRingPullback (R := ℂ) f hf
  have hstage (d : ℕ) (x : borelRingFamily Y d) :
      borelStageRestriction Y N (DirectSum.of (borelRingFamily Y) d x) =
        DirectSum.of (borelStageFamily Y N) d (borelStageComponent Y N d x) :=
    borelStageRestriction_of Y N d x
  have hp (j : ℕ) : borelStageRestriction Y N (h ^ j) = p ^ j := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, ← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
      exact borelStageRestriction_one Y N
    | succ j ih =>
      rw [pow_succ, borelStageRestriction_mul, ih, pow_succ, show
        borelStageRestriction Y N h = p from hstage 2 c]
  have hpure (j : ℕ) : ∃ b : borelRingFamily Y (2 * j),
      h ^ j = DirectSum.of (borelRingFamily Y) (2 * j) b := by
    induction j with
    | zero => exact ⟨_, (pow_zero h).trans (DirectSum.one_def _)⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      rw [pow_succ, hb]
      unfold h
      rw [DirectSum.of_mul_of]
      exact ⟨_, rfl⟩
  have liftBase (q : ℕ) (hq : q ≤ N) (x : borelStageFamily Z N q) :
      ∃ y : borelRingFamily Z q, borelStageComponent Z N q y = x := by
    by_cases hq' : N ≤ q
    · have he : q = N := by omega
      subst q
      rw [borelStageComponent_of_le le_rfl, finiteModelInclusion_self,
        TopCat.singularCohomologyMap_id]
      exact ⟨x, rfl⟩
    · rw [borelStageComponent_of_lt hq']
      exact LinearEquiv.surjective _ x
  have hinj (x y : borelRingFamily Y N)
      (he : borelStageRestriction Y N (DirectSum.of (borelRingFamily Y) N x) =
        borelStageRestriction Y N (DirectSum.of (borelRingFamily Y) N y)) : x = y := by
    rw [hstage, hstage, borelStageComponent_of_le le_rfl, finiteModelInclusion_self,
      TopCat.singularCohomologyMap_id] at he
    exact DirectSum.of_injective (β := borelStageFamily Y N) N he
  let J (d : ℕ) := {i : Fin R // 2 * i.val = d}
  let e (d : ℕ) (i : J d) := (p ^ i.val.val) d
  obtain ⟨w, hw⟩ := (nonzeroProjectiveLerayHirschAt F R N hR u hu m U ho hc ht).surjective a
  change TopCat.lerayHirsch (k := ℂ) F N e w = a at hw
  rw [← hw]
  clear hw
  induction w using DirectSum.induction_on with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp
    exact map_zero (DirectSum.of (borelRingFamily Y) N)
  | add x y hx hy =>
    obtain ⟨vx, hx⟩ := hx
    obtain ⟨vy, hy⟩ := hy
    refine ⟨fun i => vx i + vy i, ?_⟩
    rw [map_add]
    refine (map_add (DirectSum.of (borelRingFamily Y) N)
      (TopCat.lerayHirsch (k := ℂ) F N e x) (TopCat.lerayHirsch (k := ℂ) F N e y)).trans ?_
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | of j x =>
    obtain ⟨⟨⟨d, q⟩, hdq⟩, i, hi⟩ := j
    change 2 * i.val = d at hi
    subst d
    obtain ⟨y, hy⟩ := liftBase q (by omega) x
    let b := DirectSum.of (borelRingFamily Z) q y
    refine ⟨fun j => if j = i then b else 0, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
    simp only [ite_true]
    have hdeg : ∃ z : borelRingFamily Y N, g b * h ^ i.val =
        DirectSum.of (borelRingFamily Y) N z := by
      obtain ⟨z, hz⟩ := hpure i.val
      have gb : g b = DirectSum.of (borelRingFamily Y) q
          ((borelRestriction (ModuleCat.of ℂ ℂ) f hf q).hom y) :=
        borelCohomologyRingPullback_apply_of (R := ℂ) f hf q y
      rw [hz, gb, DirectSum.of_mul_of]
      have hq : q + 2 * i.val = N := by omega
      have transport (k t : ℕ) (he : k = t) (x : borelRingFamily Y k) :
          ∃ z : borelRingFamily Y t,
            DirectSum.of (borelRingFamily Y) k x = DirectSum.of (borelRingFamily Y) t z := by
        subst t
        exact ⟨x, rfl⟩
      exact transport _ _ hq _
    obtain ⟨z, hz⟩ := hdeg
    change _ = g b * h ^ i.val
    rw [hz]
    apply congrArg (DirectSum.of (borelRingFamily Y) N)
    apply hinj
    refine (hstage N _).trans ?_
    rw [← hz, borelStageRestriction_mul, hp, borelStageComponent_of_le le_rfl,
      finiteModelInclusion_self, TopCat.singularCohomologyMap_id]
    have hbase : borelStageRestriction Y N (g b) = DirectSum.of (borelStageFamily Y N) q
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          F q).hom x) := by
      refine (LinearMap.congr_fun (borelStageRestriction_naturality f hf N) b).trans ?_
      change ordinaryCohomologyPullback ℂ F.hom (borelStageRestriction Z N b) = _
      have hb : borelStageRestriction Z N b = DirectSum.of (borelStageFamily Z N) q x :=
        (borelStageRestriction_of Z N q y).trans (congrArg (DirectSum.of _ q) hy)
      rw [hb]
      exact Stack.ordinaryCohomologyPullback_lof ℂ F q x
    have hpi : p ^ i.val = DirectSum.of (borelStageFamily Y N) (2 * i.val)
        (e (2 * i.val) ⟨i, rfl⟩) := by
      obtain ⟨z, hz⟩ := hpure i.val
      change p ^ i.val = DirectSum.of (borelStageFamily Y N) (2 * i.val) ((p ^ i.val) (2 * i.val))
      rw [← hp, hz, hstage, DirectSum.of_eq_same]
    rw [hbase, hpi, ordinaryCohomologyRing_of_mul_of _ (show q + 2 * i.val = N by omega)]
    exact congrArg (DirectSum.of (borelStageFamily Y N) N)
      (TopCat.lerayHirsch_lof F N e _ q hdq ⟨i, rfl⟩ x)

end HodgeAtoms
