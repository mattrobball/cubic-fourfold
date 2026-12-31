module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_divisor_pairing

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A map of marking sets induces a map of evaluation products over the same
Borel base. In particular, take successor to forget the first marking. -/
theorem geometricBorelEvaluationProjections_reindex
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s m n : ℕ) (B : Over (Spec (CommRingCat.of ℂ))) (X : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eX : ComplexPoint ((Over.map B.hom).obj X) ≃ₜ borelApproximation Y s)
    (u : Fin n → Fin m) :
    let c := (Over.map B.hom).map (Pi.lift (f := fun _ : Fin n => X)
      (fun i => Pi.π (fun _ : Fin m => X) (u i)))
    complexAnalytification.map c ≫ (geometricBorelEvaluationProjections s n B X eB eX).1 =
        (geometricBorelEvaluationProjections s m B X eB eX).1 ∧
      ∀ i, complexAnalytification.map c ≫
        (geometricBorelEvaluationProjections s n B X eB eX).2 i =
          (geometricBorelEvaluationProjections s m B X eB eX).2 (u i) := by
  let f := Pi.lift (f := fun _ : Fin n => X) (fun i => Pi.π (fun _ : Fin m => X) (u i))
  intro c
  constructor
  · have h : c ≫ (Over.homMk (∏ᶜ fun _ : Fin n => X).hom rfl :
        (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => X) ⟶ B) =
        Over.homMk (∏ᶜ fun _ : Fin m => X).hom rfl := by
      apply Over.OverMorphism.ext
      exact Over.w f
    ext x
    refine (geometricBorelEvaluationProjections_fst_apply s n B X eB eX (Point.map c x)).trans ?_
    refine Eq.trans ?_ (geometricBorelEvaluationProjections_fst_apply s m B X eB eX x).symm
    exact congrArg eB ((Point.map_comp_apply _ _ x).symm.trans
      (congrArg (fun g => Point.map g x) h))
  · intro i
    have h : c ≫ (Over.map B.hom).map (Pi.π (fun _ : Fin n => X) i) =
        (Over.map B.hom).map (Pi.π (fun _ : Fin m => X) (u i)) := by
      exact ((Over.map B.hom).map_comp f _).symm.trans
        (congrArg (Over.map B.hom).map (Pi.lift_comp_π _ i))
    ext x
    refine (geometricBorelEvaluationProjections_snd_apply s n B X eB eX i (Point.map c x)).trans ?_
    refine Eq.trans ?_ (geometricBorelEvaluationProjections_snd_apply s m B X eB eX (u i) x).symm
    exact congrArg eX ((Point.map_comp_apply _ _ x).symm.trans
      (congrArg (fun g => Point.map g x) h))

/-- Integrating with a leading unit amounts to pushing the rational
evaluation class along the map dropping that factor before integrating. -/
theorem virtualBorelPushforward_cons_unit {W Z Y : TopCat.{0}} {B : Type}
    [TopologicalSpace B] [T2Space B] (b v : ℕ) [ChartedSpace (Fin b → ℝ) B]
    [CompactSpace B] (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (c : W ⟶ Z) (p : Z ⟶ TopCat.of B) (p' : W ⟶ TopCat.of B) (hp : c ≫ p = p')
    (z : Homology ℚ W v) (n : ℕ) (pr : Fin n → (Z ⟶ Y)) (pr' : Fin (n + 1) → (W ⟶ Y))
    (hpr : ∀ i : Fin n, c ≫ pr i = pr' i.succ) (g : Fin n → OrdinaryCohomologyRing Y ℂ) :
    virtualBorelPushforward ℂ b v o p' (qToCHomology W v z)
        (externalCupProduct ℂ (n + 1) pr' (Fin.cons 1 g)) =
      virtualBorelPushforward ℂ b v o p (qToCHomology Z v (homologyMap ℚ v c z))
        (externalCupProduct ℂ n pr g) := by
  rw [externalCupProduct_cons ℂ c n pr pr' (funext fun i => (hpr i).symm),
    map_one, one_mul, qToCHomology_homologyMap, ← hp]
  exact (virtualBorelPushforward_homologyMap b v o c p (qToCHomology W v z)
    (externalCupProduct ℂ n pr g)).symm

end HodgeAtoms
