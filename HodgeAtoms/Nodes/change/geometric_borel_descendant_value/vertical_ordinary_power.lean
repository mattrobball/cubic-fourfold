module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.perm_comparison
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Realize the marked projections into the ordinary absolute power by a
scheme map, allowing different label orders on the two standard pairs. -/
theorem verticalOrdinaryPower
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (h : IsGeometricStableMapBorelStage Y n β s stage) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint Y.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ Y.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E Y.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := Y.over))
        p₀.torsorObject.π Yb cover →
      let V := (Over.map p₀.quotient.hom).obj Yb
      ∃ f : stage.P ⟶ schemePower V n, ∀ i,
        (complexAnalytification.map f ≫ Stack.schemePowerProjTop V n i) ≫
          TopCat.ofHom eY.toContinuousMap = stage.pr i := by
  intro a₀ p₀
  let _ := p₀.action
  let _ := p₀.torsorObject.act
  intro Y₂ eB₂ eY₂ coordinates₂ labels₂ cover₂ hcoord₂ hChart₂ hAss₂ V
  have _ : IsFppfGTorsor (G := (T).X) p₀.torsorObject.π := p₀.torsorObject.isTorsor
  obtain ⟨Y₁, eB₁, eY₁, coordinates₁, labels₁, cover₁, eA, hcoord₁, hChart₁, hAss₁, _, heApr⟩ :=
    geometricBorelStage_unpack_target Y n β s stage h
  let τ : Equiv.Perm (ULift.{0} (Fin p₀.dimension)) := labels₂.trans labels₁.symm
  obtain ⟨ψU, ψB, hEquiv, hBase, hPermCoord⟩ :=
    mkStandardStablePair_rankOne_perm 1 0 s (by omega) τ
  have hCoord : ∀ u : ComplexPoint p₀.torsorObject.E,
      coordinates₂ (Point.map ψU.hom u) = coordinates₁ u := by
    intro u
    apply Subtype.ext
    funext j
    rw [hcoord₂ (Point.map ψU.hom u) j, hcoord₁ u j]
    congr 1
    change ((u ≫ ψU.hom) ≫ p₀.openTorsor.eps).left.appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels₂.symm (⟨0⟩, ⟨j⟩))) =
      (u ≫ p₀.openTorsor.eps).left.appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels₁.symm (⟨0⟩, ⟨j⟩)))
    rw [Category.assoc, Over.comp_left, Over.comp_left, Scheme.Hom.comp_appTop,
      Scheme.Hom.comp_appTop]
    change u.left.appTop ((ψU.hom ≫ p₀.openTorsor.eps).left.appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels₂.symm (⟨0⟩, ⟨j⟩)))) =
      u.left.appTop (p₀.openTorsor.eps.left.appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels₁.symm (⟨0⟩, ⟨j⟩))))
    rw [hPermCoord (labels₂.symm (⟨0⟩, ⟨j⟩))]
    have hτ : τ (labels₂.symm (⟨0⟩, ⟨j⟩)) = labels₁.symm (⟨0⟩, ⟨j⟩) := by
      dsimp [τ]
      rw [Equiv.apply_symm_apply]
    rw [hτ]
  obtain ⟨c, _, hc⟩ := borelEvaluationProjections_comparison_of_torsor_iso
    hChart₁ hChart₂ hAss₁ hAss₂ ψU ψB hEquiv hBase hCoord (id : Fin n → Fin n)
  let pr := fun i : Fin n => (Over.map p₀.quotient.hom).map (Pi.π (fun _ : Fin n => Y₂) i)
  refine ⟨schemePowerLift V n (fun i => eA.hom ≫ c ≫ pr i), fun i => ?_⟩
  unfold Stack.schemePowerProjTop
  rw [← Functor.map_comp, schemePowerLift_proj, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, ← heApr]
  apply congrArg (complexAnalytification.map eA.hom ≫ ·)
  refine Eq.trans ?_ (hc i)
  apply congrArg (complexAnalytification.map c ≫ ·)
  apply TopCat.ext
  intro x
  exact (geometricBorelEvaluationProjections_snd_apply s n p₀.quotient Y₂ eB₂ eY₂ i x).symm

end HodgeAtoms
