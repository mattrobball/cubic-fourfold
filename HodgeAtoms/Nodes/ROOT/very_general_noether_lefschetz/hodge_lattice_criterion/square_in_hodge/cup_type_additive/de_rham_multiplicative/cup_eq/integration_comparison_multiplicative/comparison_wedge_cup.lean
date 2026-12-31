module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.integration_cochain_prod_diagonal
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.singular_cup_restrict_smooth
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.cup_diagonal_shuffle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_integration_cochain_of_scalar
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.integral_exterior_product_shuffle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.smooth_singular_prod_iso
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.exterior_product_exists
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.diagonal_pullback_wedge
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The restriction of the complex de Rham comparison class to smooth singular cochains is
represented by the integration cocycle of the closed form. -/
theorem complexDeRhamComparison_restrict_smooth
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (k : ℕ)
    (phi : TauCeti.complexClosedForms I M k) :
    ∃ c : (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).cycles k,
      (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).iCycles k c =
        TauCeti.integrationCochain (R := ℂ) phi.val.val ∧
      (TauCeti.smoothSingularCohomologyIso I M (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).hom
        (HodgeAtoms.complexDeRhamComparison I M k
          (TauCeti.complexDeRhamCohomology.mk I k phi)) =
        (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).homologyπ k c := by
  have hclosed : TauCeti.mextDeriv phi.val.val = 0 := by
    have h := (TauCeti.mem_complexClosedForms I phi.val).mp phi.property
    have h2 := congrArg Subtype.val h
    rw [TauCeti.mextDerivₗ_apply] at h2
    exact h2
  have hsmooth : TauCeti.IsSmoothForm I 1 phi.val.val :=
    phi.val.isSmoothForm.of_le (by simp)
  let c : (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).cycles k :=
    HomologicalComplex.moduleCatCyclesMk _
      (TauCeti.integrationCochain (R := ℂ) phi.val.val) (k + 1) (CochainComplex.next ℕ k) (by
        exact (TauCeti.ChainComplex.linearYonedaObj_d_apply k (k + 1) _).trans
          (TauCeti.d_comp_integrationCochain_eq_zero hsmooth hclosed))
  have hcyc : (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).iCycles k c =
      TauCeti.integrationCochain (R := ℂ) phi.val.val := by
    exact HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  refine ⟨c, hcyc, ?_⟩
  have hinj : CategoryTheory.Injective (ModuleCat.of ℂ ℂ) :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  apply Function.Bijective.injective (TauCeti.ChainComplex.kronecker_bijective k)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℂ ℂ)) k w
  have hright := TauCeti.ChainComplex.kronecker_homologyπ_homologyπ k c z
  rw [hcyc] at hright
  have hnat := TauCeti.ChainComplex.kronecker_naturality
    (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι (ModuleCat.of ℂ ℂ)) k
    (HodgeAtoms.complexDeRhamComparison I M k
      (TauCeti.complexDeRhamCohomology.mk I k phi))
  have hnat_eval := ConcreteCategory.congr_hom hnat
    (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).homologyπ k z)
  rw [TauCeti.smoothSingularCohomologyIso_hom, hnat_eval, hright]
  simp only [← TopCat.singularKronecker_def, ← TauCeti.smoothSingularHomologyIso_hom]
  exact HodgeAtoms.complexDeRhamComparison_period I M k phi z

/-- The complex de Rham comparison sends a wedge of closed forms to the singular cup product
of their comparisons (the wedge-to-cup integration identity). -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup"]
theorem complexDeRhamComparison_wedgeWith_cup
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (k l : ℕ)
    (phi : TauCeti.complexClosedForms I M k)
    (psi : TauCeti.complexClosedForms I M l)
    (theta : TauCeti.complexClosedForms I M (k + l))
    (htheta : (theta : TauCeti.SmoothForm I M ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (phi : TauCeti.SmoothForm I M ℂ k) (psi : TauCeti.SmoothForm I M ℂ l)) :
    HodgeAtoms.complexDeRhamComparison I M (k + l)
            (TauCeti.complexDeRhamCohomology.mk I (k + l) theta) =
      (TopCat.of M).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (HodgeAtoms.complexDeRhamComparison I M k
          (TauCeti.complexDeRhamCohomology.mk I k phi))
        (HodgeAtoms.complexDeRhamComparison I M l
          (TauCeti.complexDeRhamCohomology.mk I l psi)) := by
  obtain ⟨a, ha0, ha⟩ := HodgeAtoms.complexDeRhamComparison_restrict_smooth I M k phi
  obtain ⟨b, hb0, hb⟩ := HodgeAtoms.complexDeRhamComparison_restrict_smooth I M l psi
  obtain ⟨t, ht0, ht⟩ :=
    HodgeAtoms.complexDeRhamComparison_restrict_smooth I M (k + l) theta
  obtain ⟨om, homw⟩ := HodgeAtoms.exteriorProduct_exists I I M M k l phi psi
  obtain ⟨e, he_fst, he_snd⟩ := HodgeAtoms.smoothSingularProdIso I I M M
  obtain ⟨z, hzdiag, hztrans⟩ :=
    HodgeAtoms.integrationCochain_prod_diagonal I M e he_fst he_snd (k + l) om
  have hshuf := HodgeAtoms.shuffle_integration_cochain_of_scalar I M k l phi psi om homw e
    he_fst he_snd (by
      intro _inst x y σ hσ
      exact HodgeAtoms.integral_exteriorProduct_shuffle I M k l phi psi om homw x y σ hσ)
  have hdiagSmooth : TauCeti.SmoothForm.mpullback (fun y : M => (y, y))
        (contMDiff_id.prodMk contMDiff_id)
        (om : TauCeti.SmoothForm (I.prod I) (M × M) ℂ (k + l)) =
      (theta : TauCeti.SmoothForm I M ℂ (k + l)) := by
    rw [homw, HodgeAtoms.diagonalPullback_wedgeWith]
    exact htheta.symm
  have hrough : TauCeti.mpullback I (I.prod I) (fun y : M => (y, y)) om.val.val =
      theta.val.val := by
    have h := congrArg Subtype.val hdiagSmooth
    simpa only [TauCeti.SmoothForm.coe_mpullback] using h
  have hdiagT : (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).inv).app
          (TauCeti.smoothSingularSubcomplex I M).toSSet ≫
        SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
      ((((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
            (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).iCycles (k + l) z =
      (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).iCycles (k + l) t := by
    rw [hzdiag, ht0, hrough]
  have hcup := HodgeAtoms.cup_eq_diagonal_of_shuffle
    (TauCeti.smoothSingularSubcomplex I M).toSSet k l a b z (by
      rw [hztrans, ha0, hb0]
      exact hshuf)
  have hinj : Function.Injective
      (TauCeti.smoothSingularCohomologyIso I M (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (k + l)).hom :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.injective
  have hD := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    (SSet.chainComplexMap
      (CategoryTheory.CartesianMonoidalCategory.lift
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet))
      ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) (k + l) z
  have hU := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    (((SSet.chainComplexFunctor (ModuleCat ℂ)).map (λ_ (ModuleCat.of ℂ ℂ)).inv).app
      (TauCeti.smoothSingularSubcomplex I M).toSSet) (k + l)
    (HomologicalComplex.cyclesMap
      ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
        (SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift
            (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
            (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).op) (k + l) z)
  apply hinj
  rw [ht, HodgeAtoms.singularCup_restrict_smooth, ha, hb,
    TauCeti.ChainComplex.cup_precomp, ← hcup]
  erw [hD, hU]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hiD := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    (SSet.chainComplexMap
      (CategoryTheory.CartesianMonoidalCategory.lift
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet))
      ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) (k + l) z
  have hiU := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    (((SSet.chainComplexFunctor (ModuleCat ℂ)).map (λ_ (ModuleCat.of ℂ ℂ)).inv).app
      (TauCeti.smoothSingularSubcomplex I M).toSSet) (k + l)
    (HomologicalComplex.cyclesMap
      ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
        (SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift
            (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
            (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).op) (k + l) z)
  erw [hiU, hiD]
  simp only [← Category.assoc, ← HomologicalComplex.comp_f]
  exact hdiagT.symm

end HodgeAtoms
