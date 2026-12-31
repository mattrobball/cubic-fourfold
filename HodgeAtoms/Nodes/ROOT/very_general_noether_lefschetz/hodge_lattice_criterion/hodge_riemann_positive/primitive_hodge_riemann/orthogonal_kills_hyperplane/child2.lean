module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Sigma.Interval
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.List
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.Separation.Sigma
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TauCeti.ComplexManifold

attribute [local instance 2000] ModuleCat.Algebra.instLinear

universe u

private lemma real_comp_cochain_aux (T : TopCat.{u}) (n : ℕ)
    (f : (T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ))).X n) :
    (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.1.f n).hom
      (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.1.f n).hom f) : _) =
      ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.1.f n).hom f := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = x.down • (ULift.up 1 : ULift.{u} ℂ) := by
    apply ULift.ext
    exact (mul_one x.down).symm
  rw [hx, map_smul, map_smul]
  congr 1
  apply ULift.ext
  have h1 := (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).2.1 n
    (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.1.f n).hom f) σ
  have h2 := (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).2.1 n f σ
  have h3 := (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).2.1 n f σ
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  simp

private lemma real_comp_integral_coefficient (T : TopCat.{u}) (k : ℕ) :
    let ρR := (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.2 k
    let ρC := (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 k
    let j := (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 k
    ∀ c : T.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) k,
      j.hom (ρR.hom c) = ρC.hom c := by
  intro ρR ρC j c
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyπ
    (T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ))) k)).1 inferInstance c
  obtain ⟨w1, hw1, e1⟩ := HodgeAtoms.coefficientChange_homologyπ_aux (Int.castRingHom ℝ) _ _
    (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.1 k z
  obtain ⟨w2, hw2, e2⟩ := HodgeAtoms.coefficientChange_homologyπ_aux (algebraMap ℝ ℂ) _ _
    (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.1 k w1
  obtain ⟨w3, hw3, e3⟩ := HodgeAtoms.coefficientChange_homologyπ_aux (Int.castRingHom ℂ) _ _
    (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.1 k z
  have eR := (congrArg (fun g => g.hom (((T.singularCochainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ))).sc k).homologyπ.hom z))
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).2.2 k)).trans e1
  have eJ := (congrArg (fun g => g.hom (((T.singularCochainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ)) ℝ (ModuleCat.of ℝ (ULift.{u} ℝ))).sc k).homologyπ.hom w1))
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).2.2 k)).trans e2
  have eC := (congrArg (fun g => g.hom (((T.singularCochainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ))).sc k).homologyπ.hom z))
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).2.2 k)).trans e3
  have hw : w2 = w3 := by
    apply (ModuleCat.mono_iff_injective ((T.singularCochainComplex
      (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ))).sc k).iCycles).1
      inferInstance
    refine hw2.trans (Eq.trans ?_ hw3.symm)
    rw [hw1]
    exact real_comp_cochain_aux T k _
  subst hw
  exact (congrArg _ eR).trans (eJ.trans eC.symm)

/-- Over the complex numbers, `H²` of a smooth cubic fourfold is spanned by the hyperplane class. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child2"]
theorem orthogonalKills_h2Span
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
    let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let c2 : H2_R → H2_C := fun a ↦
      (EU2 ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2 ((EU2 ℝ).inv a))
    ∀ a : H2_C, ∃ t : ℂ, a = t • (c2 h_R) := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c h2_Z h2_R H22 pairings _q_C q_R EU2 h_R H2_R H2_C c2
  classical
  have : AlgebraicGeometry.Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : QuasiSeparated Y.hom := inferInstance
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  have : ConnectedSpace Y.left := inferInstance
  have : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  have hgeo := HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y
  have hC : CompactSpace (AlgebraicGeometry.ComplexPoint Y) := hgeo.1.1
  have hT : T2Space (AlgebraicGeometry.ComplexPoint Y) := hgeo.1.2.2.1
  have hS : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) := hgeo.1.2.2.2.1
  have hM : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    hgeo.1.2.2.2.2
  have h_rank : Module.finrank ℂ H2_C = 1 := by
    exact (HodgeAtoms.lowDegreeHodgeDimensions F hF hhom hSmooth 1 (by simp)).1
  have h_nonzero : c2 h_R ≠ 0 := by
    let Z := ModuleCat.of ℤ ℤ
    let Q := ModuleCat.of ℚ ℚ
    let C := ModuleCat.of ℂ ℂ
    let hZ := (HodgeAtoms.cochainModelComparison ℤ X 2).hom h
    let pQ := (HodgeAtoms.integralCoefficientMap X 2).hom hZ
    have hpQ : pQ ≠ 0 := by
      have hne := hyperplane_powers_nonzero F hF hhom hSmooth
      have hpow : (HodgeAtoms.singularCohomologyCupPower X pQ).1 1 ≠ 0 := by
        change (HodgeAtoms.singularCohomologyCupPower
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
          ((HodgeAtoms.integralCoefficientMap (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom
            ((HodgeAtoms.cochainModelComparison ℤ
              (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom
              (HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y)
                (Classical.choose bundleData).Fiber)))).1 1 ≠ 0
        exact hne 1 (by omega)
      have hpow_eq : (HodgeAtoms.singularCohomologyCupPower X pQ).1 1 = pQ := by
        apply DirectSum.of_injective (β := fun k =>
          X.singularCohomology Q ℚ Q k) 2
        simpa using (HodgeAtoms.singularCohomologyCupPower X pQ).2.2.2.1 1
      intro hz
      apply hpow
      rw [hpow_eq, hz]
      rfl
    let d := Module.finrank ℝ (Fin 4 → ℂ)
    let eE : (Fin 4 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [d])
    letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Fin 4 → ℂ) :=
      eE.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin d)) (Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y)
    obtain ⟨⟨_, _⟩, hj, _⟩ :=
      (HodgeAtoms.complexCoefficients (AlgebraicGeometry.ComplexPoint Y) 2).2.2.2.2 d
    have hj0 : Function.Injective
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom := by
      change Function.Injective ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom at hj
      exact hj
    have hIsoC : Function.Injective (EU2 ℂ).hom.hom :=
      (ConcreteCategory.bijective_of_isIso (EU2 ℂ).hom).1
    have hIsoQ : Function.Injective (EU2 ℚ).inv.hom :=
      (ConcreteCategory.bijective_of_isIso (EU2 ℚ).inv).1
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let jPlain : X.singularCohomology Q ℚ Q 2 ⟶
        RQ.obj (X.singularCohomology C ℂ C 2) :=
      (EU2 ℚ).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2 ≫
        RQ.map (EU2 ℂ).hom
    have hjPlain : Function.Injective jPlain.hom := by
      intro a b hab
      have h' : ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℚ X).1).inv.hom a) =
          ((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℚ X).1).inv.hom b) := by
        have hab' := hab
        change (EU2 ℂ).hom.hom
            (((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom
              ((EU2 ℚ).inv.hom a)) =
          (EU2 ℂ).hom.hom
            (((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2).hom
              ((EU2 ℚ).inv.hom b)) at hab'
        exact hIsoC hab'
      have hab0 := hj0 h'
      exact hIsoQ hab0
    let RZ := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
    let iotaPlain : X.singularCohomology Z ℤ Z 2 ⟶
        RZ.obj (X.singularCohomology C ℂ C 2) :=
      (EU2 ℤ).inv ≫
        (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2 ≫
        RZ.map (EU2 ℂ).hom
    have hfactor : (jPlain.hom pQ : X.singularCohomology C ℂ C 2) =
        (iotaPlain.hom hZ : X.singularCohomology C ℂ C 2) := by
      exact (complexCoefficientCupMultiplicative X).1 2 hZ
    have hDirect : iotaPlain.hom hZ ≠ 0 := by
      intro hz
      have hzJ : (jPlain.hom pQ : X.singularCohomology C ℂ C 2) = 0 := by
        rw [hfactor]
        change (iotaPlain.hom hZ : X.singularCohomology C ℂ C 2) = 0
        exact hz
      have hpQ0 : pQ = 0 := by
        apply hjPlain
        calc
          jPlain.hom pQ = 0 := hzJ
          _ = jPlain.hom 0 := (map_zero jPlain.hom).symm
      exact hpQ hpQ0
    have hpath : (c2 h_R : X.singularCohomology C ℂ C 2) =
        (iotaPlain.hom hZ : X.singularCohomology C ℂ C 2) := by
      have hcomp := real_comp_integral_coefficient X 2 ((EU2 ℤ).inv hZ)
      have hcancel : (EU2 ℝ).inv.hom ((EU2 ℝ).hom.hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2).hom
            ((EU2 ℤ).inv hZ))) =
          ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2).hom
            ((EU2 ℤ).inv hZ) := by
        let x := ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2).hom
          ((EU2 ℤ).inv hZ)
        change ((EU2 ℝ).hom ≫ (EU2 ℝ).inv).hom x = x
        rw [Iso.hom_inv_id]
        rfl
      change (EU2 ℂ).hom
          (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2).hom
            ((EU2 ℝ).inv ((EU2 ℝ).hom
              (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2).hom
                ((EU2 ℤ).inv hZ))))) =
        (RZ.map (EU2 ℂ).hom)
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2).hom
            ((EU2 ℤ).inv hZ))
      rw [hcancel]
      exact congrArg (EU2 ℂ).hom.hom hcomp
    rw [hpath]
    exact hDirect
  intro a
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' (c2 h_R) h_nonzero).1 h_rank a
  exact ⟨t, ht.symm⟩

end
