module

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.rational_kirwan_basis.kirwan_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.rational_kirwan_basis.numbering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_link.comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

set_option quotPrecheck false
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

/-- Some Kirwan basis of the blowup is the complexification of a rational basis which has the
same degrees, in the same order, as a given homogeneous rational basis. -/
@[blueprint "rational_kirwan_basis_exists"]
theorem exists_rational_kirwanBasis
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (⨁ n : ℕ,
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint
        (smoothCenterBlowupVariety X I r hr hcodim).over)) n))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)))) :
    ∃ (ιX ιZ : ℕ → Type)
      (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
      (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
      (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (ComplexPoint X.over)))
      (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (ComplexPoint Center[X.over,I])))
      (_ : Fintype (Σ q, ιX q)) (_ : Fintype (Σ q, ιZ q))
      (_ : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)))
      (_ : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)))
      (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
        (OrdinaryCohomologyRing (ComplexPoint
          (smoothCenterBlowupVariety X I r hr hcodim).over) ℂ))
      (ψ : Module.Basis (Fin (LXt + 1)) ℚ (⨁ n : ℕ,
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (smoothCenterBlowupVariety X I r hr hcodim).over)) n))
      (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1)),
      (∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i) ∧
      (∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a) ∧
      ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))) ∧
      StrictMono iXt ∧
      (∀ i, eXt (iXt i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i) ∧
      ∀ i, DirectSum.congrLinearEquiv (fun n =>
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint
              (smoothCenterBlowupVariety X I r hr hcodim).over)))).toLinearEquiv) (bXt i) =
        (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 (iXt i) := by
  classical
  obtain ⟨ιX, ιZ, bX, bZ, hOneX, hOneZ, χ, k₀, hfX, hfZ, hχ, hdeg, hunit⟩ :=
    exists_rational_kirwanClasses_basis X I r hr hcodim gKir hKir
  let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  have hfZ' : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_injective (fun a : Σ q, Fin (r - 1) × ιZ q =>
      ((a.2.1, ⟨a.1, a.2.2⟩) : Fin (r - 1) × Σ q, ιZ q)) (by
        rintro ⟨q, l, i⟩ ⟨q', l', i'⟩ h
        simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, rfl, h⟩ := h
        obtain rfl := eq_of_heq h
        rfl)
  obtain ⟨σ, hσ, hσdeg⟩ := exists_degree_preserving_numbering χ _ hdeg φXt eXt hφXt k₀ 0
    (hunit.trans hunitXt.symm)
  let e : K ≃ Fin (LXt + 1) := σ
  let c := DirectSum.congrLinearEquiv (fun n =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint
        (smoothCenterBlowupVariety X I r hr hcodim).over)))).toLinearEquiv)
  have hc : c = (complexBettiToTauCeti (TopCat.of (ComplexPoint
      (smoothCenterBlowupVariety X I r hr hcodim).over))).symm := by
    rfl
  have hcχ (i : K) : c (finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i) =
      eulerBettiComparison (smoothCenterBlowupVariety X I r hr hcodim) (1 ⊗ₜ[ℚ] χ i) := by
    rw [hc]
    exact ((LinearEquiv.symm_apply_eq _).mp (hχ i))
  let ψ := χ.reindex e
  let bXt : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint
      (smoothCenterBlowupVariety X I r hr hcodim).over) ℂ) :=
    ((quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1.reindex e.symm).map
      c.symm
  have hψ (i : K) : (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 (e i) =
      c (finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i) := by
    rw [quantumPoincareBasis_fst_eq_eulerBettiComparison, hcχ, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
  have hbXt (i : K) : c (bXt i) =
      (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) ψ).1 (e i) := by
    simp [bXt]
  let : LinearOrder K := LinearOrder.lift' e e.injective
  refine ⟨ιX, ιZ, bX, bZ, hOneX, hOneZ, Fintype.ofFinite _, Fintype.ofFinite _,
    Fintype.ofFinite _, inferInstance, bXt, ψ, e, ?_, ?_, ?_, ?_, hσdeg, hbXt⟩
  · intro i
    exact c.injective ((hbXt i).trans (hψ i))
  · intro i
    obtain ⟨a, ha⟩ := hdeg (e.symm i)
    have hi : eXt i = _ := (congrArg eXt (e.apply_symm_apply i).symm).trans (hσdeg (e.symm i))
    refine ⟨cast (by rw [hi]) a, ?_⟩
    rw [Module.Basis.reindex_apply, ha]
    generalize Sum.elim _ _ (e.symm i) = m at a hi
    subst hi
    rfl
  · rw [Module.Basis.reindex_apply, (Equiv.symm_apply_eq e).mpr hσ.symm]
    exact hunit
  · intro i j h
    exact h

end HodgeAtoms
