module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.geometricHodgeFacts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Topology.Algebra.Module.ModuleTopology

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Step of the algebraic cycle pairing: the pairing of the ordered external cup
product with a rational cycle is `Q`-linear in the cycle and `Q`-multilinear in the
insertions. -/
@[blueprint "algebraic_cycle_pairing_multilinear_form"]
theorem algebraicCyclePairingMultilinearForm
    (Y P : SmoothProjectiveComplexVariety) (N m : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom] (hm : 0 < m)
    (pr : Fin m → (P.over ⟶ Y.over))
    (_hProduct : Nonempty (Limits.IsLimit
      (Limits.Fan.mk (f := fun _ : Fin m => Y.over) P.over pr)))
    (k : ℤ) :
    letI : IsLocallyNoetherian P.over.left := inferInstanceAs (IsLocallyNoetherian P.scheme)
    letI : LocallyOfFiniteType (P.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType P.structureMap)
    let TY := TopCat.of (ComplexPoint Y.over)
    let TP := TopCat.of (ComplexPoint P.over)
    let B (T : TopCat.{0}) (d : ℕ) : Type :=
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
    let H := DirectSum ℕ (B TY)
    let comp :
        (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    letI : FiniteDimensional ℚ H :=
      letI := ((geometricHodgeFacts).1 Y.over).1
      comp.finiteDimensional
    let A := ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k
    let evaluate (k : ℤ) :
        (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k) →
        DirectSum ℕ (B TP) → ℚ :=
      match k with
      | .negSucc _ => fun _ _ => 0
      | .ofNat d => fun a v =>
        if d ≤ m * N then
          (TP.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
            (DirectSum.component ℚ ℕ (B TP) (2 * d) v)).hom
              (projectiveCycleClass P.over (Int.ofNat d) a)
        else 0
    ∃ Φ : A →ₗ[ℚ] MultilinearMap (RingHom.id ℚ) (fun _ : Fin m => H) ℚ,
      ∀ (a : A) (α : Fin m → H), Φ a α =
        evaluate k a (externalCupProduct ℚ m (fun i => complexAnalytification.map (pr i)) α) := by
  classical
  have : IsLocallyNoetherian P.over.left :=
    inferInstanceAs (IsLocallyNoetherian P.scheme)
  have : LocallyOfFiniteType (P.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (LocallyOfFiniteType P.structureMap)
  let TY := TopCat.of (ComplexPoint Y.over)
  let TP := TopCat.of (ComplexPoint P.over)
  let B (T : TopCat.{0}) (d : ℕ) : Type :=
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
  let H := DirectSum ℕ (B TY)
  let cup := externalCupProduct ℚ m (fun i => complexAnalytification.map (pr i))
  cases k with
  | negSucc n =>
      exact ⟨0, fun _ _ => rfl⟩
  | ofNat d =>
      by_cases hd : d ≤ m * N
      · let cycle := projectiveCycleClass P.over (Int.ofNat d)
        let kr := TP.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
        let proj := DirectSum.component ℚ ℕ (B TP) (2 * d)
        let eval (a : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left (Int.ofNat d)) :
            DirectSum ℕ (B TP) →ₗ[ℚ] ℚ :=
          { toFun := fun v => (kr (proj v)).hom (cycle a)
            map_add' := by intro v w; simp [proj, kr]
            map_smul' := by intro q v; simp [proj, kr] }
        refine ⟨{ toFun := fun a => (eval a).compMultilinearMap cup
                  map_add' := ?_
                  map_smul' := ?_ }, ?_⟩
        · intro a b
          apply MultilinearMap.ext
          intro α
          change (kr (proj (cup α))).hom (cycle (a + b)) =
            (kr (proj (cup α))).hom (cycle a) + (kr (proj (cup α))).hom (cycle b)
          rw [map_add cycle, map_add]
        · intro q a
          apply MultilinearMap.ext
          intro α
          change (kr (proj (cup α))).hom (cycle (q • a)) =
            q • (kr (proj (cup α))).hom (cycle a)
          simp
        · intro a α
          change (kr (proj (cup α))).hom (cycle a) =
            if d ≤ m * N then (kr (proj (cup α))).hom (cycle a) else 0
          simp [hd]
      · refine ⟨0, ?_⟩
        intro a α
        change 0 = if d ≤ m * N then _ else 0
        simp [hd]

end HodgeAtoms
