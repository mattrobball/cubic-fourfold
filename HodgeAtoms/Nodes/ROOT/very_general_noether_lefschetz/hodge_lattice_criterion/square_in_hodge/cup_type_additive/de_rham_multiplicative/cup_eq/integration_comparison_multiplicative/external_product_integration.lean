module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_pullback_natural
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Integration of an exterior product over a product manifold is the cup of the pullbacks of the
integrals (the Fubini / shuffle step). -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.external_product_integration"]
theorem externalProduct_integration
    {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [IsManifold (I.prod J) ∞ (M × N)]
    (k l : ℕ)
    (hpr1 : ContMDiff (I.prod J) I ∞ (Prod.fst : M × N → M))
    (hpr2 : ContMDiff (I.prod J) J ∞ (Prod.snd : M × N → N))
    (alpha : TauCeti.complexClosedForms I M k)
    (beta : TauCeti.complexClosedForms J N l)
    (theta : TauCeti.complexClosedForms (I.prod J) (M × N) (k + l))
    (htheta : (theta : TauCeti.SmoothForm (I.prod J) (M × N) ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mpullback Prod.fst hpr1
          (alpha : TauCeti.SmoothForm I M ℂ k))
        (TauCeti.SmoothForm.mpullback Prod.snd hpr2
          (beta : TauCeti.SmoothForm J N ℂ l))) :
    HodgeAtoms.complexDeRhamComparison (I.prod J) (M × N) (k + l)
            (TauCeti.complexDeRhamCohomology.mk (I.prod J) (k + l) theta) =
      (TopCat.of (M × N)).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) k
          (HodgeAtoms.complexDeRhamComparison I M k
            (TauCeti.complexDeRhamCohomology.mk I k alpha)))
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) l
          (HodgeAtoms.complexDeRhamComparison J N l
            (TauCeti.complexDeRhamCohomology.mk J l beta))) := by
  have hα : TauCeti.mextDerivₗ I (M := M) k (alpha : TauCeti.SmoothForm I M ℂ k) = 0 := by
    have h := alpha.2
    rwa [TauCeti.mem_complexClosedForms] at h
  have hβ : TauCeti.mextDerivₗ J (M := N) l (beta : TauCeti.SmoothForm J N ℂ l) = 0 := by
    have h := beta.2
    rwa [TauCeti.mem_complexClosedForms] at h
  let phi1 : TauCeti.complexClosedForms (I.prod J) (M × N) k :=
    ⟨TauCeti.SmoothForm.mpullback Prod.fst hpr1 (alpha : TauCeti.SmoothForm I M ℂ k), by
      rw [TauCeti.mem_complexClosedForms, TauCeti.SmoothForm.mextDerivₗ_mpullback, hα,
        map_zero]⟩
  let phi2 : TauCeti.complexClosedForms (I.prod J) (M × N) l :=
    ⟨TauCeti.SmoothForm.mpullback Prod.snd hpr2 (beta : TauCeti.SmoothForm J N ℂ l), by
      rw [TauCeti.mem_complexClosedForms, TauCeti.SmoothForm.mextDerivₗ_mpullback, hβ,
        map_zero]⟩
  have hcup := HodgeAtoms.complexDeRhamComparison_wedgeWith_cup (I.prod J) (M × N) k l phi1 phi2
    theta htheta
  have hnat1 := HodgeAtoms.complexDeRhamComparison_pullback (I.prod J) I (M × N) M Prod.fst hpr1 k
    alpha phi1 rfl
  have hnat2 := HodgeAtoms.complexDeRhamComparison_pullback (I.prod J) J (M × N) N Prod.snd hpr2 l
    beta phi2 rfl
  rw [hcup, hnat1, hnat2]

end HodgeAtoms
