module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Let `X` be a smooth proper complex scheme of constant relative dimension `d` whose complex
points form a Hausdorff second-countable space, with a closed immersion `i` into `Pⁿ_ℂ`, and let
`L = i^*O(1)`. For every integral class `β ∈ H₂(X(ℂ), ℤ)`, the complex hyperplane class (the image
of the rational hyperplane class under `ℚ → ℂ`) pairs with the image of `β` in complex homology to
the integer `⟨c₁(L), β⟩`, cast to `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern"]
theorem hyperplaneClass_kronecker_eq_chern_pairing
    (X : Over (Spec (.of ℂ))) [Smooth X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsProper X.hom] [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    {n : ℕ} (i : X ⟶ (standardProjectiveO1 n).1) [IsClosedImmersion i.left]
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X)) :
    let T := TopCat.of (ComplexPoint X)
    let P : ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ T).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom).hom
        (hyperplaneClass X i)
    (T.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β)) =
      (((T.integralKronecker 2
        ((T.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ T 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass X d
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
                (standardProjectiveO1 n).2)))))
        (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β) : ℤ) : ℂ) := by
  set T := TopCat.of (ComplexPoint X)
  set L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 n).2
  set cZ := HodgeAtoms.algebraicLineBundleFirstChernClass X d L
  set a := (HodgeAtoms.cochainModelComparison ℤ T 2).hom cZ
  set h := HodgeAtoms.IntegralKronecker.homologyComparison T 2 β
  have hRat : hyperplaneClass X i = (HodgeAtoms.integralCoefficientMap T 2).hom a := by
    have hSeparated : X.left.IsSeparated := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
      infer_instance
    exact HodgeAtoms.rationalFirstChern_eq_of_constantDimension X d hSeparated L
  have hFactor := (complexCoefficientCupMultiplicative T).1 2 a
  have hK :
      (T.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv ≫
          (HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.2 2 ≫
            (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom).hom a)).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2 h) =
      (((T.singularKronecker ℤ 2 a).hom h : ℤ) : ℂ) := by
    let BZ := ModuleCat.of ℤ ℤ
    let BC := ModuleCat.of ℂ ℂ
    let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
    let J : T.singularCochainComplex BZ ℤ BZ ⟶
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (T.singularCochainComplex BC ℂ BC) :=
      (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv ≫
        (HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.1 ≫
          (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (HodgeAtoms.singularCochainULiftIso ℂ T).1.hom
    have Jval : ∀ (φ : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 ⟶ BZ)
        (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 2))),
        (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj T) σ ≫
            ((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC)).hom 1 =
          Int.castRingHom ℂ
            ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj T) σ ≫ φ).hom 1) := by
      intro φ σ
      have e1 : (J.f 2).hom φ = ((HodgeAtoms.singularCochainULiftIso ℂ T).1.hom.f 2).hom
          (((HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.1.f 2).hom
            (((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f 2).hom φ)) := rfl
      rw [e1]
      refine ((HodgeAtoms.singularCochainULiftIso ℂ T).2 2 _ σ).trans ?_
      refine ((HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).2.1 2 _ σ).trans ?_
      congr 1
      refine ((HodgeAtoms.singularCochainULiftIso ℤ T).2 2
        (((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f 2).hom φ) σ).symm.trans ?_
      have e2 : ((HodgeAtoms.singularCochainULiftIso ℤ T).1.hom.f 2).hom
          (((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f 2).hom φ) = φ :=
        congrArg (fun g => (g.f 2).hom φ) (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv_hom_id
      rw [e2]
    have G : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)),
        (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom =
          (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
      intro S
      have h1 : (S.mapHomologyIso R).hom = (S.leftHomologyData.map R).homologyIso.hom ≫
          R.map S.leftHomologyData.homologyIso.inv :=
        congrArg Iso.hom (S.leftHomologyData.mapHomologyIso_eq R)
      have h2 : (S.mapCyclesIso R).hom = (S.leftHomologyData.map R).cyclesIso.hom ≫
          R.map S.leftHomologyData.cyclesIso.inv :=
        congrArg Iso.hom (S.leftHomologyData.mapCyclesIso_eq R)
      rw [h1, h2]
      have h3 := (S.leftHomologyData.map R).homologyπ_comp_homologyIso_hom
      have h4 : (S.leftHomologyData.map R).π ≫ R.map S.leftHomologyData.homologyIso.inv =
          R.map S.leftHomologyData.cyclesIso.inv ≫ R.map S.homologyπ :=
        (R.map_comp _ _).symm.trans
          ((congrArg R.map S.leftHomologyData.π_comp_homologyIso_inv).trans (R.map_comp _ _))
      calc _ = ((S.map R).homologyπ ≫ (S.leftHomologyData.map R).homologyIso.hom) ≫
            R.map S.leftHomologyData.homologyIso.inv := (Category.assoc _ _ _).symm
        _ = ((S.leftHomologyData.map R).cyclesIso.hom ≫ (S.leftHomologyData.map R).π) ≫
            R.map S.leftHomologyData.homologyIso.inv := by rw [h3]
        _ = (S.leftHomologyData.map R).cyclesIso.hom ≫ ((S.leftHomologyData.map R).π ≫
            R.map S.leftHomologyData.homologyIso.inv) := Category.assoc _ _ _
        _ = (S.leftHomologyData.map R).cyclesIso.hom ≫ (R.map S.leftHomologyData.cyclesIso.inv ≫
            R.map S.homologyπ) := whisker_eq _ h4
        _ = _ := (Category.assoc _ _ _).symm
    let j : T.singularCohomology BZ ℤ BZ 2 ⟶ R.obj (T.singularCohomology BC ℂ BC 2) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv ≫
        (HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.2 2 ≫
          R.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            2).mapIso (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
    have jeq : j = HomologicalComplex.homologyMap J 2 ≫
        (((T.singularCochainComplex BC ℂ BC).sc 2).mapHomologyIso R).hom := by
      have hnat := ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).map
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.hom) R
      have hc1 : HomologicalComplex.homologyMap J 2 =
          HomologicalComplex.homologyMap (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv 2 ≫
          HomologicalComplex.homologyMap
            ((HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.1 ≫
              (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
                (HodgeAtoms.singularCochainULiftIso ℂ T).1.hom) 2 :=
        HomologicalComplex.homologyMap_comp _ _ 2
      have hc2 : HomologicalComplex.homologyMap
            ((HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.1 ≫
              (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
                (HodgeAtoms.singularCochainULiftIso ℂ T).1.hom) 2 =
          HomologicalComplex.homologyMap
            (HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).1.1 2 ≫
          HomologicalComplex.homologyMap
            ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (HodgeAtoms.singularCochainULiftIso ℂ T).1.hom) 2 :=
        HomologicalComplex.homologyMap_comp _ _ 2
      dsimp only [j]
      rw [(HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T).2.2 2, hc1, hc2]
      simp only [Functor.mapIso_inv, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
        Category.assoc]
      exact whisker_eq _ (whisker_eq _ hnat.symm)
    obtain ⟨α, hα⟩ := (ModuleCat.epi_iff_surjective
      ((T.singularCochainComplex BZ ℤ BZ).homologyπ 2)).1 inferInstance a
    have hα' : ∃ α' : (T.singularCochainComplex BC ℂ BC).cycles 2,
        ((T.singularCochainComplex BC ℂ BC).iCycles 2).hom α' =
          (J.f 2).hom (((T.singularCochainComplex BZ ℤ BZ).iCycles 2).hom α) ∧
        j.hom a = ((T.singularCochainComplex BC ℂ BC).homologyπ 2).hom α' := by
      let S := (T.singularCochainComplex BC ℂ BC).sc 2
      refine ⟨(S.mapCyclesIso R).hom.hom ((HomologicalComplex.cyclesMap J 2).hom α), ?_, ?_⟩
      · have e := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap J 2).hom α))
          (S.mapCyclesIso_hom_iCycles R)
        have e' := congrArg (fun g => g.hom α) (HomologicalComplex.cyclesMap_i J 2)
        exact e.trans e'
      · rw [← hα, jeq]
        have e := congrArg (fun g => g.hom α) (HomologicalComplex.homologyπ_naturality J 2)
        have e2 := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap J 2).hom α)) (G S)
        exact (congrArg (S.mapHomologyIso R).hom.hom e).trans e2
    obtain ⟨α', hα'i, hja⟩ := hα'
    let AC := (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 T
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
      (((TopCat.toSSet.obj T).chainComplex BZ).homologyπ 2)).1 inferInstance h
    have hz' : ∃ z' : ((TopCat.toSSet.obj T).chainComplex BC).cycles 2,
        (((TopCat.toSSet.obj T).chainComplex BC).iCycles 2).hom z' =
          (AC.f 2).hom ((((TopCat.toSSet.obj T).chainComplex BZ).iCycles 2).hom z) ∧
        HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2 h =
          (((TopCat.toSSet.obj T).chainComplex BC).homologyπ 2).hom z' := by
      let DC := (TopCat.toSSet.obj T).chainComplex BC
      let S := DC.sc 2
      refine ⟨(S.mapCyclesIso R).hom.hom ((HomologicalComplex.cyclesMap AC 2).hom z), ?_, ?_⟩
      · have e := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap AC 2).hom z))
          (S.mapCyclesIso_hom_iCycles R)
        have e' := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i AC 2)
        exact e.trans e'
      · have spec := HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)
        have h10 := spec.2.2.2.2.2.2.2.2.2.1 DC 2
        have h11 := spec.2.2.2.2.2.2.2.2.2.2.1 T 2
        have e := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality AC 2)
        have e2 := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap AC 2).hom z)) (G S)
        have e3 := (congrArg (S.mapHomologyIso R).hom.hom e).trans e2
        have hh : HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2 h =
            HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2
              ((((TopCat.toSSet.obj T).chainComplex BZ).homologyπ 2).hom z) :=
          (congrArg (HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2) hz).symm
        refine hh.trans ((DFunLike.congr_fun h11 _).trans (Eq.trans ?_ e3))
        exact congrArg (fun g => g.hom ((HomologicalComplex.homologyMap AC 2).hom
          (((TopCat.toSSet.obj T).chainComplex BZ).homologyπ 2 z))) (congrArg Iso.inv h10)
    obtain ⟨z', hz'i, hzh⟩ := hz'
    have hφ : ∀ (φ : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 ⟶ BZ)
        (s : ((TopCat.toSSet.obj T).chainComplex BZ).X 2),
        ((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom
          ((AC.f 2).hom s) = ((φ.hom s : ℤ) : ℂ) := by
      intro φ s
      let F₁ : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 →+ ℂ :=
        { toFun := fun s => ((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom
            ((AC.f 2).hom s)
          map_zero' := by
            have e₀ := (AC.f 2).hom.map_zero
            exact (congrArg ((J.f 2).hom φ :
              ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom e₀).trans
                (((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom.map_zero)
          map_add' := fun x y => by
            have e₀ := (AC.f 2).hom.map_add x y
            exact (congrArg ((J.f 2).hom φ :
              ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom e₀).trans
                (((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom.map_add _ _) }
      let F₂ : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 →+ ℂ :=
        { toFun := fun s => ((φ.hom s : ℤ) : ℂ)
          map_zero' := by
            have e₁ := φ.hom.map_zero
            exact (congrArg (fun t : ℤ => (t : ℂ)) e₁).trans Int.cast_zero
          map_add' := fun x y => by
            have e₁ := φ.hom.map_add x y
            exact (congrArg (fun t : ℤ => (t : ℂ)) e₁).trans (Int.cast_add _ _) }
      have toL : ∀ F : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 →+ ℂ,
          ∃ L : ((TopCat.toSSet.obj T).chainComplex BZ).X 2 ⟶ ModuleCat.of ℤ ℂ,
            ∀ x, L.hom x = F x := fun F =>
        ⟨ModuleCat.ofHom
          { toFun := F
            map_add' := F.map_add
            map_smul' := fun m x => by simpa using map_intCast_smul F ℤ ℤ m x }, fun _ => rfl⟩
      obtain ⟨L₁, hL₁⟩ := toL F₁
      obtain ⟨L₂, hL₂⟩ := toL F₂
      have hF : L₁ = L₂ := by
        apply SSet.chainComplex_hom_ext
        intro σ
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have s4C := (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1
          T 2 σ 1
        refine (hL₁ _).trans (Eq.trans ?_ (hL₂ _).symm)
        change ((J.f 2).hom φ : ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom
            ((AC.f 2).hom
              ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj T) σ).hom 1)) =
          ((φ.hom
            ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj T) σ).hom 1) : ℤ) : ℂ)
        have e₂ : (AC.f 2).hom
              ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj T) σ).hom 1) =
            (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj T) σ).hom 1 :=
          s4C.trans (by rw [map_one])
        rw [e₂]
        exact Jval φ σ
      exact (hL₁ s).symm.trans ((congrArg (fun g => g.hom s) hF).trans (hL₂ s))
    have hkC := congrArg (fun g => g.hom z') (TopCat.singularKronecker_homologyπ T ℂ 2 α')
    have hkZ := congrArg (fun g => g.hom z) (TopCat.singularKronecker_homologyπ T ℤ 2 α)
    change (T.singularKronecker ℂ 2 (j.hom a)).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint X) 2 h) = _
    rw [hja, hzh, ← hα, ← hz]
    refine hkC.trans ?_
    refine Eq.trans ?_ (congrArg (fun t : ℤ => (t : ℂ)) hkZ).symm
    change (((T.singularCochainComplex BC ℂ BC).iCycles 2).hom α' :
        ((TopCat.toSSet.obj T).chainComplex BC).X 2 ⟶ BC).hom
          ((((TopCat.toSSet.obj T).chainComplex BC).iCycles 2).hom z') =
      (((((T.singularCochainComplex BZ ℤ BZ).iCycles 2).hom α :
        ((TopCat.toSSet.obj T).chainComplex BZ).X 2 ⟶ BZ).hom
          ((((TopCat.toSSet.obj T).chainComplex BZ).iCycles 2).hom z) : ℤ) : ℂ)
    rw [hα'i, hz'i]
    exact hφ _ _
  have hPair := HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker T 2 cZ β
  dsimp only at hFactor ⊢
  rw [hRat]
  erw [hFactor]
  exact hK.trans (congrArg (fun t : ℤ => (t : ℂ)) hPair.symm)

end HodgeAtoms
