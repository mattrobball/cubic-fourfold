module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.canonical_slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

section

attribute [local irreducible] Scheme.IdealSheafData.blowUp smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier in
set_option cleanup.letToHave false in
/-- Helper transporting the two-sided inverse identities of `IsKirwanSliceMatrices` across an
algebra isomorphism into a generic ring `A`. -/
theorem IsKirwanSliceMatrices.inverse_transport_ring
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀')
    (A : AlgCat.{0} ℂ)
    (e : A ≅ coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (E E' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → A)
    (hEE : ∀ i j, e.toAlgEquiv (E i j) = E₀ i j)
    (hEE' : ∀ i j, e.toAlgEquiv (E' i j) = E₀' i j) :
    (∀ x : KIdx(ιX,ιZ,r) → A, (fun i => ∑ k, (∑ j, x j * E k j) * E' i k) = x) ∧
    (∀ x : KIdx(ιX,ιZ,r) → A, (fun i => ∑ k, (∑ j, x j * E' k j) * E i k) = x) := by
  have step :
      ∀ {A B : AlgCat.{0} ℂ} {K : Type} [Fintype K] (e : A ≅ B)
        (M N : K → K → A) (M₀ N₀ : K → K → B)
        (hM : ∀ i j, e.toAlgEquiv (M i j) = M₀ i j) (hN : ∀ i j, e.toAlgEquiv (N i j) = N₀ i j)
        (hinv : ∀ y : K → B, (fun i => ∑ k, (∑ j, y j * M₀ k j) * N₀ i k) = y)
        (x : K → A), (fun i => ∑ k, (∑ j, x j * M k j) * N i k) = x := by
    intro A B K _ e M N M₀ N₀ hM hN hinv x
    funext i
    refine e.toAlgEquiv.injective ?_
    simp only [map_sum, map_mul, hM, hN]
    exact congrFun (hinv fun j => e.toAlgEquiv (x j)) i
  exact ⟨step e E E' E₀ E₀' hEE hEE' hE.inverse_right,
    step e E' E E₀' E₀ hEE' hEE hE.inverse_left⟩

set_option cleanup.letToHave false in
/-- Transporting the two-sided inverse identities of `IsKirwanSliceMatrices` across an algebra
isomorphism. -/
theorem IsKirwanSliceMatrices.inverse_transport
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀')
    (A : AlgCat.{0} ℂ)
    (e : A ≅ coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (E E' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → A)
    (hEE : ∀ i j, e.toAlgEquiv (E i j) = E₀ i j)
    (hEE' : ∀ i j, e.toAlgEquiv (E' i j) = E₀' i j) :
    (∀ x : KIdx(ιX,ιZ,r) → A, (fun i => ∑ k, (∑ j, x j * E k j) * E' i k) = x) ∧
    (∀ x : KIdx(ιX,ιZ,r) → A, (fun i => ∑ k, (∑ j, x j * E' k j) * E i k) = x) :=
  IsKirwanSliceMatrices.inverse_transport_ring X I r hr hcodim ω db
    gKir hKir bX bZ bXt τIndex U ΨW E₀ E₀' hE A e E E' hEE hEE'

end

end HodgeAtoms
