module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_pair.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback.api
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_pair
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Evaluation at two separates every nonzero character from the identity on the test stack. -/
theorem bigJFixed_series_nonzero (M : StackOver (Spec (CommRingCat.of ℂ)))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X)
    (ht : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map t.left.op) (splitTorusMonomial (Spec (CommRingCat.of ℂ)) χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (X : DerivedCategory (DifferentialStackModules M.X)) (b : Fin 1 →₀ ℤ) (hb : b ≠ 0) :
    IsIso (𝟙 X - derivedUnitAction (Z := M.X)
      (dmMonomialEndo (M.toBase.vcomp (schemeStackMap t.left)) b) X) := by
  let f := M.toBase.vcomp (schemeStackMap t.left)
  have hv : (2 : ℂ) ^ ((0 : Fin 1 →₀ ℤ) 0) ≠ (2 : ℂ) ^ (b 0) := by
    intro he
    have hr : (2 : ℝ) ^ ((0 : Fin 1 →₀ ℤ) 0) = (2 : ℝ) ^ (b 0) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow,Complex.ofReal_ofNat] using he
    have h0 := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hr
    exact hb (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0.symm)
  have h : IsIso (dmMonomialEndo f (0 : Fin 1 →₀ ℤ) - dmMonomialEndo f b) := by
    apply bigJFixed_monomial_pair
    intro U j
    unfold f
    let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    let z := (M.toBase.app ⟨j.1⟩).toFunctor.obj x
    have hobj :
        (((M.toBase.vcomp (schemeStackMap t.left)).app ⟨j.1⟩).toFunctor.obj x) =
          ((schemeStackMap t.left).app ⟨j.1⟩).toFunctor.obj z := rfl
    rw [hobj,schemeStackMap_point_down_as,op_comp,Functor.map_comp]
    simp only [CommRingCat.comp_apply,ht]
    have hu {R : Type} [CommRing R] (g : ℂ →+* R) {a b : ℂ} (h : a ≠ b) :
        IsUnit (g a - g b) :=
      map_sub g a b ▸ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map g
    exact hu ((Scheme.Γ.map z.down.as.op).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) hv
  let := derivedSheafMonoidalClosedData (structureSheafCommRing M.X.toSchPseudofunctor)
  have := TauCeti.monoidalPreadditive_of_isLeftAdjoint (DerivedCategory (DifferentialStackModules M.X))
  rw [← bigJFixed_character_zero f X,derivedUnitAction_def,derivedUnitAction_def,
    ← Preadditive.comp_sub,← Preadditive.sub_comp]
  change IsIso (_ ≫ ((tensorRight X).map _ - (tensorRight X).map _) ≫ _)
  rw [← Functor.map_sub,← Preadditive.comp_sub,← Preadditive.sub_comp,← Functor.map_sub]
  infer_instance

end HodgeAtoms.Stack
