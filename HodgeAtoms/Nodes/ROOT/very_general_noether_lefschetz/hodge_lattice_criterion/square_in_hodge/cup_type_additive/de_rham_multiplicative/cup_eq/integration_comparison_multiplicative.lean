module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_pullback_natural
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.diagonal_pullback_wedge
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.exterior_product_exists
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.external_product_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The de Rham integration comparison sends the class of a wedge of closed complex forms to
the singular cup product of their comparison classes. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative"]
theorem deRhamClassZeroMapWedgeCup
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k l : ℕ)
    (alpha : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y k)
    (beta : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y l)
    (gamma : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y (k + l))
    (hgamma : (gamma : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (alpha : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ k)
        (beta : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ l)) :
    HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (k + l)
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) (k + l) gamma) =
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k alpha))
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y l
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) l beta)) := by
  haveI : IsManifold ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ∞ (Y × Y) := IsManifold.prod Y Y
  obtain ⟨hdiag, hpr1, hpr2⟩ :
      ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ∞ (fun y : Y => (y, y)) ∧
      ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞ (Prod.fst : Y × Y → Y) ∧
      ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞ (Prod.snd : Y × Y → Y) :=
    ⟨contMDiff_id.prodMk contMDiff_id, contMDiff_fst, contMDiff_snd⟩
  obtain ⟨theta, htheta⟩ :=
    HodgeAtoms.exteriorProduct_exists (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) Y Y k l alpha beta
  have hform : (gamma : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ (k + l)) =
      TauCeti.SmoothForm.mpullback (fun y : Y => (y, y)) hdiag
      (theta : TauCeti.SmoothForm ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (Y × Y) ℂ (k + l)) := by
    rw [hgamma, htheta]
    exact (HodgeAtoms.diagonalPullback_wedgeWith (E := E) (I := 𝓘(ℝ, E)) Y k l
      (ContinuousLinearMap.mul ℝ ℂ)
      (alpha : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ k)
      (beta : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ l)).symm
  rw [HodgeAtoms.complexDeRhamComparison_pullback
    (𝓘(ℝ, E)) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) Y (Y × Y)
    (fun y : Y => (y, y)) hdiag (k + l) theta gamma hform]
  rw [HodgeAtoms.externalProduct_integration (𝓘(ℝ, E)) (𝓘(ℝ, E)) Y Y k l hpr1 hpr2 alpha beta theta htheta]
  rw [← TopCat.singularCup_naturality (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) ℂ
    (λ_ _).inv (λ_ _).hom k l (k + l) rfl]
  have hf : ∀ a : ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) k
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) k a) = a := by
    intro a
    have e : (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) k) ≫
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) k) =
        𝟙 (((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :
          ModuleCat ℂ)) := by
      rw [← TopCat.singularCohomologyMap_comp,
        show (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩ ≫
          TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) = 𝟙 (TopCat.of Y) from rfl,
        TopCat.singularCohomologyMap_id]
    have h2 := CategoryTheory.ConcreteCategory.congr_hom e a
    rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h2
  have hs : ∀ b : ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) l),
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) l
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) l b) = b := by
    intro b
    have e : (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) l) ≫
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) l) =
        𝟙 (((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) l :
          ModuleCat ℂ)) := by
      rw [← TopCat.singularCohomologyMap_comp,
        show (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩ ≫
          TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) = 𝟙 (TopCat.of Y) from rfl,
        TopCat.singularCohomologyMap_id]
    have h2 := CategoryTheory.ConcreteCategory.congr_hom e b
    rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h2
  have h1 := congrArg
    (fun z : ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) =>
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl z
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun y : Y => (y, y), hdiag.continuous⟩) l
          (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) l
            (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y l
              (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) l beta))))) (hf (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k alpha)))
  have h2 := congrArg
    (fun w : ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) l) =>
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k alpha)) w) (hs (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y l
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) l beta)))
  exact h1.trans h2

end HodgeAtoms
