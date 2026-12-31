module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.canonical_comparison
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- On a smooth projective complex fourfold, the homological cycle class of every rational
2-cycle equals the complex-oriented rational cap product of a rational `(2, 2)` Hodge class in
degree-4 singular cohomology. -/
theorem exists_hodge_cap_eq_cycleClass
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom] [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom] [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (g : TensorProduct ℤ ℚ (ChowGroup X.left (2 : ℤ))) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    ∃ c : Cohomology ℚ (TopCat.of (ComplexPoint X)) 4,
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) 4 c) ∈
        (canonicalRationalHodgeStructure X).piece (2, 2) ∧
      complexPointRationalCap X 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 4).hom.hom c) =
        projectiveCycleClass X (2 : ℤ) g := by
  cases X with | mk Xleft Xunit Xhom =>
  cases Xunit
  let : Xleft.Over (Spec (CommRingCat.of ℂ)) := ⟨Xhom⟩
  have : LocallyOfFiniteType (Xleft ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Xhom)
  let V : SmoothProjectiveComplexVariety := ⟨Xleft, Xhom⟩
  have : AlgebraicGeometry.IsIntegral V.over.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral Xleft)
  have : IsLocallyNoetherian V.over.left :=
    inferInstanceAs (IsLocallyNoetherian Xleft)
  have : LocallyOfFiniteType (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Xhom)
  have : IsProjective V.over.hom := inferInstanceAs (IsProjective Xhom)
  have : Smooth V.over.hom := inferInstanceAs (Smooth Xhom)
  have : SmoothOfRelativeDimension 4 V.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 4 Xhom)
  have : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
    openParacompactSpace V.over
  let T := TopCat.of (ComplexPoint V.over)
  let c : Cohomology ℚ T 4 :=
    (cochainModelComparison ℚ T 4).inv.hom (projectiveCohomologicalClass V.over 4 (2 : ℤ) g)
  have hToPiece : ∀ a : H^4(V.over; ℚ), a ∈ hodgeClasses ℚ V.over 2 →
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ T k : Type)) 4
        (rationalCohomologyLinearEquivSingularCohomology V.over 4 a)) ∈
      (canonicalRationalHodgeStructure V.over).piece (2, 2) := by
    intro a ha
    change _ ∈ (canonicalRationalHodgeStructure V.over).piece ((2 : ℕ), (2 : ℕ))
    rw [canonicalRationalHodgeStructure_piece_nat]
    simp only [Submodule.mem_comap]
    rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul]
    refine ⟨fieldToDeRhamCohomologyLinear ℚ V.over 4 a, ha, ?_⟩
    congr 2
    exact ((rationalCohomologyLinearEquivSingularCohomology V.over 4).symm_apply_apply a).symm
  have hHodgeSheaf :=
    (projectiveCohomologicalClass_hodge V 4 (2 : ℤ) g).1 ⟨by decide, by decide⟩ rfl
  have hHodge0 := hToPiece _ hHodgeSheaf
  have hcancel : ∀ (k : ℕ) (hk : k = 4) (he : 2 * ((4 : ℕ) : ℤ) - 2 * (2 : ℤ) = (k : ℤ))
      (cl : ↥(show ModuleCat ℚ from match (2 * ((4 : ℕ) : ℤ) - 2 * (2 : ℤ)) with
        | .ofNat t => (TopCat.of (ComplexPoint V.over)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) t
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))),
      (rationalCohomologyLinearEquivSingularCohomology V.over 4)
        (cast (by rw [hk])
          ((rationalCohomologyLinearEquivSingularCohomology V.over k).symm
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint V.over)) k).inv.hom
              (Eq.mp (congrArg (fun j : ℤ => ↥(show ModuleCat ℚ from match j with
                | .ofNat t => (TopCat.of (ComplexPoint V.over)).singularCohomology
                    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) t
                | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) he) cl)))) =
      (cochainModelComparison ℚ T 4).inv.hom cl := by
    rintro _ rfl he cl
    exact (rationalCohomologyLinearEquivSingularCohomology V.over 4).apply_symm_apply _
  have hHodge : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k => (Cohomology ℚ T k : Type)) 4 c) ∈
      (canonicalRationalHodgeStructure V.over).piece (2, 2) := by
    have hcancel4 := hcancel (2 * (((4 : ℕ) : ℤ) - (2 : ℤ)).toNat) rfl rfl
      (projectiveCohomologicalClass V.over 4 (2 : ℤ) g)
    dsimp only [cast_eq] at hcancel4
    rw [hcancel4] at hHodge0
    exact hHodge0
  have hHom : (cochainModelComparison ℚ T 4).hom.hom c =
      projectiveCohomologicalClass V.over 4 (2 : ℤ) g :=
    ConcreteCategory.congr_hom (cochainModelComparison ℚ T 4).inv_hom_id _
  have hCapEq : complexPointRationalCap V.over 4 2 (by decide)
      ((cochainModelComparison ℚ T 4).hom.hom c) = projectiveCycleClass V.over (2 : ℤ) g := by
    rw [hHom, ← smoothProjectivePoincareDuality_eq_cap V.over 4 2 (by decide)]
    change (smoothProjectivePoincareDuality V.over 4 2 (by decide)).symm
      ((smoothProjectivePoincareDuality V.over 4 2 (by decide))
        (projectiveCycleClass V.over (2 : ℤ) g)) = _
    exact (smoothProjectivePoincareDuality V.over 4 2 (by decide)).symm_apply_apply _
  exact ⟨c, hHodge, hCapEq⟩

end HodgeAtoms
