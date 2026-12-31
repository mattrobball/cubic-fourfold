module

public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.coefficient
import TauCeti.Algebra.Homology.ModuleCat.Basic

public section

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- An equality modulo coboundaries on the small smooth simplices suffices
to compute the complex de Rham class. -/
theorem cechDeRham_smoothClass
    {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).cycles 2)
    (r : ℂ)
    (hex :
    let X := TopCat.of Y
    let I := 𝓘(ℝ, Fin n → ℂ)
    let S := TauCeti.smallSmoothSingularSubcomplex I (fun i => (U i : Set Y))
    let j := SSet.Subcomplex.homOfLE
      (TauCeti.smallSmoothSingularSubcomplex_le_smoothSingularSubcomplex I
        (fun i => (U i : Set Y)))
    ∃ p : (S : SSet).obj (op (SimplexCategory.mk 1)) → ℂ,
      ∀ σ : (S : SSet).obj (op (SimplexCategory.mk 2)),
        TauCeti.SmoothSimplex.integral (j.app _ σ) Ω.1.1 -
          r * ((TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj X) 2 ((bettiHcCochainIso ℤ X).inv.f 2
              ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).iCycles 2 c))
                σ.val : ℤ) : ℂ) =
          p ((S : SSet).δ 0 σ) - p ((S : SSet).δ 1 σ) + p ((S : SSet).δ 2 σ)) :
    (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
      r • ((integerToComplexCohomology (TopCat.of Y) 2).hom
        ((cochainModelComparison ℤ (TopCat.of Y) 2).hom
          ((AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).homologyπ 2 c)) :
          (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) := by
  let I := 𝓘(ℝ, Fin n → ℂ)
  let X := TopCat.of Y
  let M := ModuleCat.of ℂ ℂ
  let V := fun i => (U i : Set Y)
  let S := TauCeti.smallSmoothSingularSubcomplex I V
  let T := TauCeti.smoothSingularSubcomplex I Y
  let j : (S : SSet) ⟶ (T : SSet) := SSet.Subcomplex.homOfLE
    (TauCeti.smallSmoothSingularSubcomplex_le_smoothSingularSubcomplex I V)
  let L := fun K : SSet => (K.chainComplex M).linearYonedaObj ℂ M
  let f : L (TopCat.toSSet.obj X) ⟶ L S := SSet.cochainComplexMap S.ι
  let g : L (TopCat.toSSet.obj X) ⟶ L T := SSet.cochainComplexMap T.ι
  let h : L T ⟶ L S := SSet.cochainComplexMap j
  have he : f = g ≫ h := by
    have hi : j ≫ T.ι = S.ι := SSet.Subcomplex.homOfLE_ι _
    dsimp only [f, g, h]
    rw [← SSet.cochainComplexMap_comp, hi]
  have hcov : ⋃ i, V i = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : y ∈ iSup U := by
      rw [show iSup U = ⊤ from hU]
      exact Opens.mem_top y
    exact Opens.mem_iSup.mp hy
  have : QuasiIso f := TauCeti.quasiIso_cochainComplexMap_smallSmoothSingularSubcomplex_ι
    I Y M ℂ M V (fun i => (U i).isOpen) hcov
  obtain ⟨w, hw, hwσ⟩ := cechDeRham_coefficient X 2 c
  obtain ⟨z, hz, hclass⟩ := complexDeRhamComparison_restrict_smooth I Y 2 Ω
  let a := (deRhamClass (E := Fin n → ℂ) Y).1 2 Ω
  have ha : homologyMap g 2 a = (L T).homologyπ 2 z := by
    dsimp only [a]
    rw [deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq]
    rw [TauCeti.smoothSingularCohomologyIso_hom] at hclass
    exact hclass
  have hf : homologyMap f 2 a = (L S).homologyπ 2 (cyclesMap h 2 z) := by
    rw [he, homologyMap_comp]
    exact (congrArg (fun x => homologyMap h 2 x) ha).trans
      (ConcreteCategory.congr_hom (homologyπ_naturality h 2) z)
  have hg : homologyMap f 2 (r • (L (TopCat.toSSet.obj X)).homologyπ 2 w) =
      (L S).homologyπ 2 (r • cyclesMap f 2 w) := by
    rw [map_smul, map_smul]
    exact congrArg (fun x => r • x) (ConcreteCategory.congr_hom (homologyπ_naturality f 2) w)
  apply (ConcreteCategory.bijective_of_isIso (homologyMap f 2)).injective
  refine hf.trans ?_
  refine Eq.trans ?_ (Eq.trans hg.symm (congrArg
    (fun x : (L (TopCat.toSSet.obj X)).homology 2 => homologyMap f 2 (r • x)) hw.symm))
  obtain ⟨p, hp⟩ := hex
  let b : (L S).X 1 := (TauCeti.cochainValuesEquiv ℂ M S 1).symm p
  apply (L S).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d b
  have hzi : (L S).iCycles 2 (cyclesMap h 2 z) =
      (SSet.chainComplexMap j M).f 2 ≫ TauCeti.integrationCochain (R := ℂ) Ω.1.1 := by
    refine (ConcreteCategory.congr_hom (cyclesMap_i h 2) z).trans ?_
    exact (SSet.cochainComplexMap_f_apply (k := ℂ) j 2 ((L T).iCycles 2 z)).trans
      (congrArg (fun v => (SSet.chainComplexMap j M).f 2 ≫ v) hz)
  have hwi : (L S).iCycles 2 (cyclesMap f 2 w) =
      (SSet.chainComplexMap S.ι M).f 2 ≫ (L (TopCat.toSSet.obj X)).iCycles 2 w :=
    (ConcreteCategory.congr_hom (cyclesMap_i f 2) w).trans
      (SSet.cochainComplexMap_f_apply (k := ℂ) S.ι 2 ((L (TopCat.toSSet.obj X)).iCycles 2 w))
  rw [map_smul, hzi, hwi]
  apply (TauCeti.cochainValuesEquiv ℂ M S 2).injective
  funext σ
  refine Eq.trans ?_ (TauCeti.cochainValuesEquiv_linearYonedaObj_d_one_two ℂ M S b σ).symm
  have hval : TauCeti.cochainValuesEquiv ℂ M S 1 b = p := LinearEquiv.apply_symm_apply _ _
  rw [hval]
  refine Eq.trans ?_ (hp σ)
  let i := (S : SSet).ιChainComplex (R := M) σ
  let q := (SSet.chainComplexMap S.ι M).f 2 ≫ (L (TopCat.toSSet.obj X)).iCycles 2 w
  have hq : q (i 1) = _ :=
    (TauCeti.cochainValuesEquiv_apply ℂ M S 2 q σ).symm.trans
      ((TauCeti.cochainValuesEquiv_chainComplexMap ℂ M S S.ι 2 _ σ).trans (hwσ σ.val))
  let u := (SSet.chainComplexMap j M).f 2 ≫ TauCeti.integrationCochain (R := ℂ) Ω.1.1
  have hu : u (i 1) = TauCeti.SmoothSimplex.integral (j.app _ σ) Ω.1.1 := by
    refine (TauCeti.cochainValuesEquiv_apply ℂ M S 2 u σ).symm.trans ?_
    refine (TauCeti.cochainValuesEquiv_chainComplexMap ℂ M S j 2 _ σ).trans ?_
    rw [TauCeti.cochainValuesEquiv_apply]
    exact (TauCeti.integrationCochain_ιChainComplex (R := ℂ) Ω.1.1 (j.app _ σ) 1).trans
      (one_smul ℂ _)
  refine (TauCeti.cochainValuesEquiv_apply ℂ M S 2 (u - r • q) σ).trans ?_
  change u (i 1) - r * q (i 1) = _
  rw [hu, hq]

end HodgeAtoms
