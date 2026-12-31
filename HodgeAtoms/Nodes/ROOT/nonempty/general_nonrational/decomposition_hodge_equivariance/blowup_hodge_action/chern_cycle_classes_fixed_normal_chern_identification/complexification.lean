module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.integral_to_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace HodgeAtoms

/-- The rational Grothendieck Chern classes of a topological complex vector bundle go to the
complex ones under the change of coefficients `ℚ → ℂ`. -/
@[blueprint "master_normal_chern_class_complexification"]
theorem masterNormalChernClass_rationalToComplex
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (i : Fin (Module.finrank ℂ F + 1)) :
    DirectSum.map (rationalToComplexCohomology (TopCat.of T))
        (masterNormalChernClass T F E ℚ i) =
      masterNormalChernClass T F E ℂ i := by
  let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ F E
  let π : TopCat.of P ⟶ TopCat.of T :=
    TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E)
  have h1 : ∀ (Y : Type) [TopologicalSpace Y],
      DirectSum.map (rationalToComplexCohomology (TopCat.of Y))
        (1 : OrdinaryCohomologyRing Y ℚ) = 1 := by
    intro Y _
    have h1ℚ : (1 : OrdinaryCohomologyRing Y ℚ) =
        DirectSum.of _ 0 ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) :=
      (singularCohomologyCupAlgebra (TopCat.of Y) ℚ).2.1
    have h1ℂ : (1 : OrdinaryCohomologyRing Y ℂ) =
        DirectSum.of _ 0 ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) :=
      (singularCohomologyCupAlgebra (TopCat.of Y) ℂ).2.1
    rw [h1ℚ, h1ℂ, DirectSum.map_of, ← rationalToComplexLinear_apply,
      rationalToComplexLinear_one]
  let Φ : ∀ (Y : Type) [TopologicalSpace Y],
      OrdinaryCohomologyRing Y ℚ →+* OrdinaryCohomologyRing Y ℂ := fun Y _ =>
    { toFun := DirectSum.map (rationalToComplexCohomology (TopCat.of Y))
      map_one' := h1 Y
      map_mul' := rationalToComplexMap_mul Y
      map_zero' := map_zero _
      map_add' := map_add _ }
  have specQ := masterNormalChernClass_spec T F E ℚ
  have specC := masterNormalChernClass_spec T F E ℂ
  dsimp only at specQ specC
  obtain ⟨h0, hdeg, hrel⟩ := specQ
  have U := complexVectorBundleGrothendieckChern_exists_unique T F E ℂ
  dsimp only at U
  have hmine := U.unique specC (y₂ := fun i => Φ T (masterNormalChernClass T F E ℚ i))
    ⟨by rw [h0, map_one], fun j => by
      obtain ⟨α, hα⟩ := hdeg j
      refine ⟨rationalToComplexCohomology (TopCat.of T) (2 * j.1) α, ?_⟩
      rw [hα]
      exact DirectSum.map_of _ _ _, by
      have hrel' := congrArg (Φ P) hrel
      rw [map_sum, map_zero] at hrel'
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hrel'
      rw [map_mul, map_pow]
      congr 1
      · change _ = DirectSum.map (rationalToComplexCohomology (TopCat.of P))
          (DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) π n).hom.toAddMonoidHom)
            (masterNormalChernClass T F E ℚ j))
        change DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) π n).hom.toAddMonoidHom)
            (DirectSum.map (rationalToComplexCohomology (TopCat.of T))
              (masterNormalChernClass T F E ℚ j)) = _
        refine DirectSum.induction_on (masterNormalChernClass T F E ℚ j)
          (by simp only [map_zero]) (fun m a => ?_) (fun a b ha hb => by
            simp only [map_add, ha, hb])
        rw [DirectSum.map_of, DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
        congr 1
        exact rationalToComplexCohomology_naturality π m a
      · congr 1
        change _ = DirectSum.map (rationalToComplexCohomology (TopCat.of P))
          (DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2 _)
        rw [DirectSum.map_of]
        congr 1
        rw [rationalToComplexCohomology_apply]
        refine Eq.symm ?_
        change ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
          2).mapIso (singularCochainULiftIso ℂ (TopCat.of P)).1).hom.hom
          (((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of P)).1.2 2).hom
            ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
              2).mapIso (singularCochainULiftIso ℚ (TopCat.of P)).1).inv.hom)
              ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ)
                2).mapIso (singularCochainULiftIso ℚ (TopCat.of P)).1).hom.hom)
                (((singularCoefficientChange (Int.castRingHom ℚ) (TopCat.of P)).1.2 2).hom
                  _)))) = _
        exact congrArg _ ((congrArg _ (Iso.hom_inv_id_apply
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of P)).1) _)).trans
          (rationalToComplex_comp_integralToRational (TopCat.of P) 2 _))⟩
  exact (congrFun hmine i).symm

end HodgeAtoms
