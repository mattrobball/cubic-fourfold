module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Definitions.Topology.Dimension.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The total index type of a homogeneous `ℂ`-basis of the complex singular cohomology of a
smooth connected projective complex variety is finite. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite"]
theorem cohomologyBasisIndexFinite
    (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [ConnectedSpace Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    {ι : ℕ → Type}
    (b : ∀ q, Module.Basis (ι q) ℂ (Hℂ (TopCat.of (ComplexPoint Y)) q)) :
    Finite (Σ q, ι q) := by
  let X := ComplexPoint Y
  let d := TopologicalSpace.dim Y.left
  letI : SmoothOfRelativeDimension d Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom)
  have hcomplexManifold : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ X := by
    infer_instance
  letI : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ X :=
    IsManifold.restrictScalars ℝ hcomplexManifold
  letI : T2Space X := AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := Y)
  have hCW : TauCeti.FiniteCWType X :=
    TauCeti.FiniteCWType.of_isManifold X (modelWithCornersSelf ℝ (Fin d → ℂ))
  letI : TauCeti.FiniteCWType X := by
    exact hCW
  have hfinite : ∀ q, Module.Finite ℂ (Hℂ (TopCat.of X) q) := by
    intro q
    exact TauCeti.finite_singularCohomology_of_finiteCWType X ℂ q
  have hvanishing : ∀ᶠ q in Filter.atTop, Limits.IsZero (Hℂ (TopCat.of X) q) := by
    exact TauCeti.eventually_isZero_singularCohomology_of_finiteCWType X ℂ
  have hindex : ∀ q, Finite (ι q) := by
    intro q
    letI : Module.Finite ℂ (Hℂ (TopCat.of X) q) := hfinite q
    exact Module.Finite.finite_basis (b q)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hvanishing
  have htail : ∀ q, N ≤ q → IsEmpty (ι q) := by
    intro q hq
    haveI : Subsingleton (Hℂ (TopCat.of X) q) :=
      ModuleCat.subsingleton_of_isZero (hN q hq)
    exact ⟨fun i => (b q).ne_zero i (Subsingleton.elim (b q i) 0)⟩
  let σ : (Σ q, ι q) → (Σ q : Fin N, ι q.1) := fun x =>
    ⟨⟨x.1, lt_of_not_ge (fun h => (htail x.1 h).false x.2)⟩, x.2⟩
  have hσ : Function.Injective σ := by
    intro x y h
    cases x with
    | mk q i =>
      cases y with
      | mk r j =>
        dsimp [σ] at h
        cases h
        rfl
  letI : ∀ q : Fin N, Finite (ι q.1) := fun q => hindex q.1
  exact Finite.of_injective σ hσ

end HodgeAtoms
