module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- The real-to-complex coefficient map is an injective graded ring homomorphism on the
cubic fourfold, in the degrees used for `orthogonal_kills_hyperplane`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child1"]
theorem orthogonalKills_coeffCompat
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let h2_Z := (HodgeAtoms.cochainModelComparison ℤ X 4).hom h2
    let h2_R : H4_R :=
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4 ((EU ℤ).inv h2_Z))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let EU2 : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 2 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 2).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let h_R : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (EU2 ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
        ((EU2 ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h)))
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv (MonoidalCategory.leftUnitor RR).hom
        2 4 6 rfl h_R v
    let EU6 : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 6 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 6 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 6).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H6_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 6
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let H6_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 6
    let c2 : H2_R → H2_C := fun a ↦
      (EU2 ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2 ((EU2 ℝ).inv a))
    let c6 : H6_R → H6_C := fun w ↦
      (EU6 ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 6 ((EU6 ℝ).inv w))
    let CC := ModuleCat.of ℂ ℂ
    let cupC22 : H2_C → H4_C → H6_C := fun a b ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        2 4 6 rfl a b
    let cupC22sq : H2_C → H2_C → H4_C := fun a b ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        2 2 4 rfl a b
    (∀ v : H4_R, c6 (cupR v) = cupC22 (c2 h_R) (c v)) ∧
      (c h2_R = cupC22sq (c2 h_R) (c2 h_R)) ∧ (∀ w, c6 w = 0 → w = 0) := by
  classical
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c h2_Z h2_R H22 pairings _q_C q_R EU2 h_R RR cupR EU6 H2_R H6_R H2_C H6_C c2 c6 CC cupC22 cupC22sq
  refine ⟨?_, ?_⟩
  · intro v
    simpa [c6, cupR, c2, c, EU, EU2, EU6, CC, cupC22] using
      (HodgeAtoms.singularCoefficientChange_cup X (algebraMap ℝ ℂ) 2 4 h_R v)
  · refine ⟨?_, ?_⟩
    · let hZ : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
        (HodgeAtoms.cochainModelComparison ℤ X 2).hom h
      have h2Zcup : h2_Z = X.singularCup ℤ (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl hZ hZ := by
        change (HodgeAtoms.cochainModelComparison ℤ X 4).hom
            ((HodgeAtoms.cochainModelComparison ℤ X 4).inv
              (X.singularCup ℤ (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).inv
                (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl hZ hZ)) = _
        exact congrArg (fun f => f.hom (X.singularCup ℤ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl hZ hZ))
          (HodgeAtoms.cochainModelComparison ℤ X 4).inv_hom_id
      have hcompat := HodgeAtoms.singularCoefficientChange_cup X (Int.castRingHom ℝ) 2 2 hZ hZ
      dsimp only at hcompat
      rw [← h2Zcup] at hcompat
      let cupR2 := X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv
        (MonoidalCategory.leftUnitor RR).hom 2 2 4 rfl
      have h2Rcup : h2_R = cupR2 h_R h_R := by
        simpa [h2_R, h_R, EU, EU2, EU6, RR, cupR2] using hcompat
      calc
        c h2_R = c (cupR2 h_R h_R) := congrArg c h2Rcup
        _ = cupC22sq (c2 h_R) (c2 h_R) := by
          simpa [c, c2, EU, EU2, CC, cupC22sq, cupR2] using
            (HodgeAtoms.singularCoefficientChange_cup X (algebraMap ℝ ℂ) 2 2 h_R h_R)
    · intro w hw
      have hinj := HodgeAtoms.singularCoefficientChange_injective
        (algebraMap ℝ ℂ) Complex.ofReal_injective X 6
      have hleft (x : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) 6) :
          (EU6 ℂ).inv ((EU6 ℂ).hom x) = x :=
        congrArg (fun f => f.hom x) (EU6 ℂ).hom_inv_id
      have hright (x : H6_R) : (EU6 ℝ).hom ((EU6 ℝ).inv x) = x :=
        congrArg (fun f => f.hom x) (EU6 ℝ).inv_hom_id
      have hEU6C : Function.Injective (EU6 ℂ).hom := by
        intro x y hxy
        calc
          x = (EU6 ℂ).inv ((EU6 ℂ).hom x) := (hleft x).symm
          _ = (EU6 ℂ).inv ((EU6 ℂ).hom y) := congrArg (EU6 ℂ).inv hxy
          _ = y := hleft y
      have hEU6R : Function.Injective (EU6 ℝ).inv := by
        intro x y hxy
        calc
          x = (EU6 ℝ).hom ((EU6 ℝ).inv x) := (hright x).symm
          _ = (EU6 ℝ).hom ((EU6 ℝ).inv y) := congrArg (EU6 ℝ).hom hxy
          _ = y := hright y
      have hcomp : Function.Injective c6 := by
        change Function.Injective (fun w => (EU6 ℂ).hom
          (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 6).hom
            ((EU6 ℝ).inv w)))
        exact hEU6C.comp (hinj.comp hEU6R)
      have hc0 : c6 0 = 0 := by
        change (EU6 ℂ).hom
          (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 6).hom
            ((EU6 ℝ).inv (0 : H6_R))) = 0
        simp only [map_zero]
        exact (EU6 ℂ).hom.hom.map_zero
      exact hcomp (hw.trans hc0.symm)

end
