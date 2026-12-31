module

public import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.cokernel_torsion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api

public section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms

theorem bigJFixed_indicator (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (tr : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (c : ConnectedComponents Z) :
    ∃ u : BorelCohomologyRing Z ℂ,
    ∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (f : C(A,Z)) (hf : ∀ (t : ℂˣ) (a : A), f (t • a) = t • f a),
      ((∀ a, ConnectedComponents.mk (f a) = c) →
        borelCohomologyRingPullback (R := ℂ) f hf u = 1) ∧
      ((∀ a, ConnectedComponents.mk (f a) ≠ c) →
        borelCohomologyRingPullback (R := ℂ) f hf u = 0) := by
  classical
  let p := finiteModelProjection Z tr 0
  let g (x : borelApproximation Z 0) : ℂ := if ConnectedComponents.mk (p x) = c then 1 else 0
  have hg (x y : borelApproximation Z 0) (h : Joined x y) : g x = g y := by
    obtain ⟨q⟩ := h.map p.hom.continuous
    have e : ConnectedComponents.mk (p x) = ConnectedComponents.mk (p y) :=
      ConnectedComponents.coe_eq_coe'.mpr ((isPreconnected_range q.continuous).subset_connectedComponent
        ⟨1, q.target⟩ ⟨0, q.source⟩)
    unfold g
    rw [e]
  obtain ⟨u, hu⟩ := TauCeti.exists_singularCohomologyZeroEval_eq (X := borelApproximation Z 0) g hg
  refine ⟨DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) 0 u, ?_⟩
  intro A _ _ _ f hf
  erw [borelCohomologyRingPullback_apply_of (R := ℂ) f hf 0 u, borelRestriction_eq_singularCohomologyMap]
  have he (x : borelApproximation A 0) : ∃ a, p (borelApproximationMap f hf 0 x) = f a := by
    refine Quotient.inductionOn' x fun ⟨e,a⟩ => ⟨a, ?_⟩
    change finiteModelProjection Z tr 0
      (borelApproximationMap f hf 0 (TauCeti.BalancedProduct.mk ℂˣ e a)) = _
    rw [borelApproximationMap_mk, finiteModelProjection_mk]
  constructor
  · intro h
    rw [DirectSum.lof_eq_of, DirectSum.one_def, borelCohomologyGRing_one]
    apply congrArg
    apply TauCeti.singularCohomologyZero_ext
    intro x
    obtain ⟨a, ha⟩ := he x
    erw [TauCeti.singularCohomologyZeroEval_naturality, hu,
      TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne]
    simp [g, ha, h]
  · intro h
    refine (congrArg _ ?_).trans (map_zero _)
    apply TauCeti.singularCohomologyZero_ext
    intro x
    obtain ⟨a, ha⟩ := he x
    erw [TauCeti.singularCohomologyZeroEval_naturality, hu, map_zero]
    simp [g, ha, h]

/-- A character power on one fixed component, vanishing on its complement. -/
theorem bigJFixed_separator (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
    ∀ c : ConnectedComponents Z, ∃ (N : ℕ) (x : BorelCohomologyRing (ComplexPoint Y) ℂ),
    ∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (f : C(A,ComplexPoint Y)) (hf : ∀ (t : ℂˣ) (v : A), f (t • v) = t • f v)
      (hz : ∀ v, f v ∈ Z),
      ((∀ v, ConnectedComponents.mk (⟨f v, hz v⟩ : Z) = c) →
        borelCohomologyRingPullback (R := ℂ) f hf x = borelLambda A ℂ ^ N) ∧
      ((∀ v, ConnectedComponents.mk (⟨f v, hz v⟩ : Z) ≠ c) →
        borelCohomologyRingPullback (R := ℂ) f hf x = 0) := by
  let _ := a
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  let Z := MulAction.fixedPoints ℂˣ (ComplexPoint Y)
  intro Z c
  let : MulAction ℂˣ Z := Action.instMulAction (Action.trivial (V := Type) ℂˣ Z)
  let : ContinuousSMul ℂˣ Z := ⟨continuous_snd⟩
  let i : C(Z,ComplexPoint Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hi (t : ℂˣ) (z : Z) : i (t • z) = t • i z := (z.property t).symm
  obtain ⟨N, hN⟩ := borelRankOneFixedLocalization_cokernel_torsion Y a ℂ Z i hi
    Topology.IsEmbedding.subtypeVal (Set.ext fun y => ⟨by rintro ⟨w,rfl⟩; exact w.property, fun h => ⟨⟨y,h⟩,rfl⟩⟩)
  obtain ⟨u, hu⟩ := bigJFixed_indicator Z (fun _ _ => rfl) c
  obtain ⟨x, hx⟩ := hN u
  refine ⟨N,x,?_⟩
  intro A _ _ _ f hf hz
  let g : C(A,Z) := ⟨fun v => ⟨f v, hz v⟩, f.continuous.subtype_mk _⟩
  have hg (t : ℂˣ) (v : A) : g (t • v) = t • g v :=
    Subtype.ext ((hf t v).trans (hz v t))
  have he : borelCohomologyRingPullback (R := ℂ) f hf x =
      borelLambda A ℂ ^ N * borelCohomologyRingPullback (R := ℂ) g hg u := by
    refine (borelCohomologyRingPullback_comp i hi g hg hf x).trans ?_
    rw [hx, map_mul, map_pow, borelCohomologyRingPullback_lambda]
  rw [he]
  exact ⟨fun h => by rw [(hu A g hg).1 h, mul_one], fun h => by rw [(hu A g hg).2 h, mul_zero]⟩

end HodgeAtoms
