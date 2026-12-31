module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.canonical
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.total
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.zigzag
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.transport_sign

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The degree-two Čech–de Rham zigzag for local primitives and their overlap potentials. -/
@[blueprint "connection_cech_de_rham"]
theorem deRhamClass_eq_of_cechPrimitives {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (ψ : κ → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (_hψ : ∀ j, ∀ y ∈ U j,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (ψ j x)) y)
    (_hd : ∀ j, ∀ y ∈ U j, TauCeti.mextDeriv (ψ j) y = Ω.1.1 y)
    (f : κ → κ → Y → ℂ)
    (_hf : ∀ j k, ∀ y ∈ U j ⊓ U k, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y)
    (_hdf : ∀ j k, ∀ y ∈ U j ⊓ U k,
      ψ j y - ψ k y =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y)
    (c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of Y) 2) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
        ∀ (y : Y) (hy : y ∈ W),
          let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
            (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
          let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
          f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
            (2 * Real.pi * Complex.I) * (m : ℂ)) →
      (let a := cechToSheafCohomologyComparison X κ U hU F 2
          (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
       let b := SheafSingular.singularToConstantSheafCohomology n Y 2 c
       a = b ∨ a = -b) →
      ∃ u : ℂ, (u = 2 * Real.pi * Complex.I ∨ u = -(2 * Real.pi * Complex.I)) ∧
        (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
          u • ((integerToComplexCohomology X 2).hom ((cochainModelComparison ℤ X 2).hom c) :
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
              (op X)) := by
  intro X F z hδ hsign
  obtain ⟨γ, hγ⟩ := cechDeRham_canonical (n := n) Y U hU z
  have hzig := cechDeRham_zigzag Y U hU Ω ψ _hψ _hd f _hf _hdf z hδ
  have htotal := cechDeRham_total Y U hU Ω ψ _hψ f _hf z hzig
  have hclass := cechDeRham_comparison Y U hU Ω γ z htotal hγ
  exact cechDeRham_transportSign Y U hU Ω c γ z hγ hsign hclass

end HodgeAtoms
