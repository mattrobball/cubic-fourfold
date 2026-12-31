module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Unfolding equation for `baseMapTaylorSpecTerm`. -/
theorem baseMapTaylorSpecTerm_def
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let F := ComplexPoint (masterEquivariantTarget X I).over
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let b : Module.Basis (Fin N) (Polynomial ℂ) H := frame.basis
    let J := Fin N ×ₗ ℕ
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
    let sliceLinear (j : J) : BulkSuperPolynomialAlgebra ℂ wSlice :=
      ∑ᶠ α : Index, (((b.repr (slice.1 α).val) j.1).coeff j.2) • bulkGenerator ℂ wSlice α
    let evalEvenCoeff (e : EvenIdx →₀ ℕ) (m : J →₀ ℕ) : OddAlg :=
      (TensorProduct.lid ℂ OddAlg)
        (((MvPolynomial.lcoeff ℂ e).rTensor OddAlg)
          (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod))
    ∀ (k : ℕ) (e : EvenIdx →₀ ℕ) (m : J →₀ ℕ),
      baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m =
        P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m ⊗ₜ[ℂ] evalEvenCoeff e m := by
  intros
  rfl

/-- Applied unfolding equation for `baseMapTaylorSpecTerm` with `evalEvenCoeff` spelled
out as the left unitor of the `e`-th even coefficient of the ordered slice-linear product. -/
theorem baseMapTaylorSpecTerm_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let F := ComplexPoint (masterEquivariantTarget X I).over
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let b : Module.Basis (Fin N) (Polynomial ℂ) H := frame.basis
    let J := Fin N ×ₗ ℕ
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let sliceLinear (j : J) : BulkSuperPolynomialAlgebra ℂ wSlice :=
      ∑ᶠ α : Index, (((b.repr (slice.1 α).val) j.1).coeff j.2) • bulkGenerator ℂ wSlice α
    ∀ (k : ℕ) (e : EvenIdx →₀ ℕ) (m : J →₀ ℕ),
      baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P k e m =
        P.source.primary (-(k : ℤ) • qExponent N₁[X.over]) m ⊗ₜ[ℂ]
          (TensorProduct.lid ℂ (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
            (((MvPolynomial.lcoeff ℂ e).rTensor (ExteriorAlgebra ℂ (OddIdx →₀ ℂ)))
              (((m.toMultiset.sort (· ≤ ·)).map sliceLinear).prod)) := by
  intros
  rfl

end HodgeAtoms
