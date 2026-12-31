module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

/-!
# Conjugation equivariance of `singularToDeRhamComparison`

Because `singularToDeRhamComparison X n` is built by extending scalars from `ℚ` to `ℂ` on both
sides, it intertwines `HodgeAtoms.complexConjugation` with `AlgebraicGeometry.ComplexPoint.deRhamConjSemilinear`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

/-- The canonical comparison `singularToDeRhamComparison X n` intertwines complex conjugation on
singular cohomology (transported along `singularCochainULiftIso`) with `deRhamConjSemilinear X n`. -/
@[blueprint "singular_to_de_rham_conj"]
theorem singularToDeRhamComparison_conj
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hfinite : ∀ m : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology m))
    (n : ℕ)
    (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
      (Opposite.op (TopCat.of (ComplexPoint X)))) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let eULiftC :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
    let c := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
    deRhamConjSemilinear X (n : ℤ) (singularToDeRhamComparison X n x) =
      singularToDeRhamComparison X n (eULiftC.symm (c (eULiftC x))) := by
  have hTensorConj :
      ∀ {V W : Type} {Z : Type 1}
        [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
        [AddCommGroup Z] [Module ℂ Z] [Module ℚ Z] [IsScalarTower ℚ ℂ Z]
        (eQ : V ≃ₗ[ℚ] W)
        (g : W →ₗ[ℚ] Z) (hg : Function.Bijective (g.liftBaseChange ℂ))
        (cZ : Z →ₛₗ[starRingEnd ℂ] Z)
        (hcZ : ∀ w, cZ (g w) = g w)
        (t : TensorProduct ℚ ℂ V),
        cZ (LinearEquiv.ofBijective (g.liftBaseChange ℂ) hg ((eQ.baseChange ℚ ℂ V W) t)) =
          LinearEquiv.ofBijective (g.liftBaseChange ℂ) hg
            ((eQ.baseChange ℚ ℂ V W)
              (TensorProduct.map (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap LinearMap.id t)) := by
    intro V W Z _ _ _ _ _ _ _ _ eQ g hg cZ hcZ t
    let eTensor := eQ.baseChange ℚ ℂ V W
    let eDeRham := LinearEquiv.ofBijective (g.liftBaseChange ℂ) hg
    let conjQ : ℂ →ₗ[ℚ] ℂ := (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap
    induction t using TensorProduct.inductionOn with
    | tmul z v =>
      have h1 : eTensor (TensorProduct.tmul ℚ z v) = TensorProduct.tmul ℚ z (eQ v) := rfl
      have h2 : eDeRham (TensorProduct.tmul ℚ z (eQ v)) = z • g (eQ v) := by
        change (g.liftBaseChange ℂ) (TensorProduct.tmul ℚ z (eQ v)) = _
        rw [LinearMap.liftBaseChange_tmul]
      have h3 : eTensor (TensorProduct.map conjQ LinearMap.id (TensorProduct.tmul ℚ z v)) =
          TensorProduct.tmul ℚ (starRingEnd ℂ z) (eQ v) := rfl
      have h4 : eDeRham (TensorProduct.tmul ℚ (starRingEnd ℂ z) (eQ v)) =
          starRingEnd ℂ z • g (eQ v) := by
        change (g.liftBaseChange ℂ) (TensorProduct.tmul ℚ (starRingEnd ℂ z) (eQ v)) = _
        rw [LinearMap.liftBaseChange_tmul]
      rw [h1, h2, h3, h4, map_smulₛₗ, hcZ]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [map_add, ht₁, ht₂]
  intro T eULiftC c
  simp only [singularToDeRhamComparison_eq, T, eULiftC, c]
  conv_lhs => erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  conv_rhs => erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hsymm :
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv)
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv).symm
          ((HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv) x))) =
        (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1.symm).toLinearEquiv) x) :=
    LinearEquiv.apply_symm_apply _ _
  erw [hsymm]
  have hc_step : ∀ (e₂ : (TensorProduct ℚ ℂ
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X))) : Type)) ≃ₗ[ℂ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X))) : Type))
      (he₂ : ∀ t,
        (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1 (e₂ t) =
          e₂ (TensorProduct.map (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap LinearMap.id t))
      (y : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X))) : Type)),
      e₂.symm ((HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1 y) =
        TensorProduct.map (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap LinearMap.id (e₂.symm y) := by
    intro e₂ he₂ y
    apply e₂.injective
    rw [LinearEquiv.apply_symm_apply, ← he₂, LinearEquiv.apply_symm_apply]
  erw [hc_step _ (fun t => (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).2.1 t)]
  exact hTensorConj _ (fieldToDeRhamCohomologyLinear ℚ X n) _ (deRhamConjSemilinear X (n : ℤ))
    (fun w => deRhamConj_fieldToDeRhamCohomology ℚ X (fun q => by simp) n w) _

end HodgeAtoms
