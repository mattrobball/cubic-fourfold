module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.indicator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_open
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id

public section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj Topology
namespace HodgeAtoms

/-- A connected component embedded in a locally connected space admits a retraction. -/
theorem bigJFixed_fixed_retract {F Z : Type} [TopologicalSpace F] [TopologicalSpace Z]
    [LocallyConnectedSpace Z] (j : C(F,Z)) (he : Topology.IsEmbedding j)
    (c : ConnectedComponents Z) (hc : ∀ z, ConnectedComponents.mk z = c ↔ ∃ v, j v = z) :
    ∃ r : C(Z,F), r.comp j = ContinuousMap.id F := by
  classical
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  obtain ⟨v, hv⟩ := (hc z).mp rfl
  have ho : IsClopen (Set.range j) := by
    have h : Set.range j = connectedComponent z :=
      Set.ext fun w => (hc w).symm.trans ConnectedComponents.coe_eq_coe'
    rw [h]
    exact isClopen_connectedComponent
  let r (x : Z) := if h : x ∈ Set.range j then h.choose else v
  have hr (x : Z) (h : x ∈ Set.range j) : j (r x) = x := by
    unfold r
    rw [dite_eq_left h]
    exact h.choose_spec
  have hcont : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Set.range j
    · apply he.isInducing.continuousAt_iff.mpr
      apply continuousAt_id.congr
      filter_upwards [ho.isOpen.mem_nhds hx] with y hy
      exact (hr y hy).symm
    · apply (continuousAt_const (y := v)).congr
      filter_upwards [ho.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [r, dite_eq_right (show y ∉ Set.range j from hy)]
  refine ⟨⟨r,hcont⟩, ContinuousMap.ext fun x => he.injective ?_⟩
  exact hr (j x) ⟨x,rfl⟩

/-- Lift any Borel test on a single fixed component with zero restriction to all
other fixed components. One character power works uniformly for every test. -/
theorem bigJFixed_lift_test (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] (d : ℕ) [SmoothOfRelativeDimension d Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
    ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (tr : ∀ (t : ℂˣ) (v : F), t • v = v)
      (j : C(F,ComplexPoint Y)) (hj : ∀ (t : ℂˣ) (v : F), j (t • v) = t • j v)
      (_he : Topology.IsEmbedding j) (c : ConnectedComponents Z)
      (_hc : ∀ z : Z, ConnectedComponents.mk z = c ↔ ∃ v, j v = z.val),
    ∃ N : ℕ, ∀ y : BorelCohomologyRing F ℂ, ∃ x : BorelCohomologyRing (ComplexPoint Y) ℂ,
      borelCohomologyRingPullback (R := ℂ) j hj x = borelLambda F ℂ ^ N * y ∧
    ∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (f : C(A,ComplexPoint Y)) (hf : ∀ (t : ℂˣ) (v : A), f (t • v) = t • f v)
      (hz : ∀ v, f v ∈ Z),
      (∀ v, ConnectedComponents.mk (⟨f v, hz v⟩ : Z) ≠ c) →
        borelCohomologyRingPullback (R := ℂ) f hf x = 0 := by
  let _ := a
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
  intro Z F _ _ _ tr j hj he c hc
  let : MulAction ℂˣ Z := Action.instMulAction (Action.trivial (V := Type) ℂˣ Z)
  let : ContinuousSMul ℂˣ Z := ⟨continuous_snd⟩
  let i : C(Z,ComplexPoint Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hi (t : ℂˣ) (z : Z) : i (t • z) = t • i z := (z.property t).symm
  obtain ⟨N, hN⟩ := borelRankOneFixedLocalization_cokernel_torsion Y a ℂ Z i hi
    Topology.IsEmbedding.subtypeVal (Set.ext fun y => ⟨by rintro ⟨w,rfl⟩; exact w.property, fun h => ⟨⟨y,h⟩,rfl⟩⟩)
  obtain ⟨u, hu⟩ := bigJFixed_indicator Z (fun _ _ => rfl) c
  have : LocallyConnectedSpace Z := bigJFixed_fixed_open Y d a
  have hzj (v : F) : j v ∈ Z := fun t => (hj t v).symm.trans (congrArg j (tr t v))
  let k : C(F,Z) := ⟨fun v => ⟨j v, hzj v⟩, j.continuous.subtype_mk _⟩
  have hk (t : ℂˣ) (v : F) : k (t • v) = t • k v := congrArg k (tr t v)
  have hkc (z : Z) : ConnectedComponents.mk z = c ↔ ∃ v, k v = z :=
    (hc z).trans (exists_congr fun v => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  obtain ⟨r, hr⟩ := bigJFixed_fixed_retract k
    (Topology.IsEmbedding.of_comp k.continuous continuous_subtypeVal he) c hkc
  have hr' (t : ℂˣ) (z : Z) : r (t • z) = t • r z := (tr t _).symm
  refine ⟨N, fun y => ?_⟩
  let w := borelCohomologyRingPullback (R := ℂ) r hr' y
  obtain ⟨x, hx⟩ := hN (u*w)
  refine ⟨x, ?_, ?_⟩
  · have hw : borelCohomologyRingPullback (R := ℂ) k hk w = y := by
      refine (borelCohomologyRingPullback_comp r hr' k hk
        (fun t v => (congrArg r (hk t v)).trans (hr' t _)) y).symm.trans ?_
      have hid (q : C(F,F)) (hq : q = ContinuousMap.id F)
          (h : ∀ (t : ℂˣ) (v : F), q (t • v) = t • q v) :
          borelCohomologyRingPullback (R := ℂ) q h y = y := by
        subst q
        exact borelCohomologyRingPullback_id_apply h y
      exact hid _ hr _
    refine (borelCohomologyRingPullback_comp i hi k hk hj x).trans ?_
    rw [hx, map_mul, map_pow, borelCohomologyRingPullback_lambda, map_mul, hw,
      (hu F k hk).1 (fun v => (hkc _).mpr ⟨v,rfl⟩), one_mul]
  · intro A _ _ _ f hf hz h
    let g : C(A,Z) := ⟨fun v => ⟨f v, hz v⟩, f.continuous.subtype_mk _⟩
    have hg (t : ℂˣ) (v : A) : g (t • v) = t • g v :=
      Subtype.ext ((hf t v).trans (hz v t))
    refine (borelCohomologyRingPullback_comp i hi g hg hf x).trans ?_
    rw [hx, map_mul, map_mul, (hu A g hg).2 h, zero_mul, mul_zero]

end HodgeAtoms
