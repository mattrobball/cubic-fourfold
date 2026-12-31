module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Analysis.Complex.BranchLogRoot
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_cochain_pair
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_resolution_criterion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The integer Čech cocycle of continuous transition logarithms represents the first Chern class. -/
@[blueprint "connection_log_c1_class"]
theorem connectionLogC1Class {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω)
    {κ : Type} (U : κ → Opens (TopCat.of Y)) (r : κ → ι)
    (hU : IsOpenCover U)
    (hr : ∀ j, (U j : Set Y) ⊆ Z.baseSet (r j))
    (f : κ → κ → Y → ℂ)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (hexp : ∀ j k, ∀ y ∈ U j ⊓ U k,
      Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ))
    (hcont : ∀ j k, ContinuousOn (f j k) ((U j ⊓ U k : Opens Y) : Set Y))
    (hcocycle : ∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
      ∀ (y : Y) (hy : y ∈ W),
        let X := TopCat.of Y
        let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
        let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
          (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
        let m : ℤ :=
          (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
        f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          (2 * Real.pi * Complex.I) * (m : ℂ)) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    let a := cechToSheafCohomologyComparison X κ U hU F 2
        (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
    let c := SheafSingular.singularToConstantSheafCohomology n Y 2
        (integralFirstChernClass n Y Z.Fiber)
    a = c ∨ a = -c := by
  classical
  haveI : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := hZ
  obtain ⟨E⟩ := (frameExtension_class_well_defined (d := n) (Y := Y) (E := Z.Fiber)).1
  let ρ : (exponentialSequence n Y).X₁ ≅
      TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ) :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapIso
      AddEquiv.ulift.toAddCommGrpIso
  obtain ⟨h, σ, hδ, hσg, hσδ⟩ :=
    connectionLogCochainPair Y Z U r hU hr f z hexp hcont hcocycle E ρ rfl
  exact Or.inr (connectionLogResolutionCriterion Y Z U hU z E ρ rfl h σ hδ hσg hσδ)

end HodgeAtoms
