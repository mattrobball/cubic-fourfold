module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.coefficient_map_natural_for_blowup.v1

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- If `i^* O(1)` has Picard class `A` to the power `r`, the pulled complex Chern image is
`r` times the complex Chern image of `A`. -/
@[blueprint "ample_power_complex_chern_image"]
theorem amplePowerComplexChernImage
    (Y : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (n : ℕ) (r : ℕ)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom]
    [T2Space (ComplexPoint (standardProjectiveO1 n).1)]
    [SecondCountableTopology (ComplexPoint (standardProjectiveO1 n).1)]
    (i : Y ⟶ (standardProjectiveO1 n).1)
    (hPower : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ r) :
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
        (Opposite.op (TopCat.ofHom (Point.continuousMap i)))).hom
      (complexCoefficientImage (standardProjectiveO1 n).1 n (standardProjectiveO1 n).2) =
      ((r : ℤ) : ℂ) • complexCoefficientImage Y N A := by
  classical
  -- c₁ of the trivial bundle vanishes (it equals itself plus itself)
  have htriv : algebraicLineBundleFirstChernClass Y N
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left) = 0 := by
    have h1 := algebraicLineBundleFirstChernClass_tensor Y N
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left)
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left)
    have h2 : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left)).obj ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left).obj) :=
      ⟨(ObjectProperty.ι _).mapIso
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorTrivialLeftIso _)⟩
    rw [algebraicLineBundleFirstChernClass_of_iso Y N h2] at h1
    have h3 := congrArg (fun z ↦ z - algebraicLineBundleFirstChernClass Y N
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left)) h1.symm
    rw [add_sub_cancel_right, sub_self] at h3
    exact h3
  -- c₁ of the `r`-th power: r times (independent induction on a fresh variable)
  have hpow : ∀ s : ℕ, algebraicLineBundleFirstChernClass Y N (TauCeti.tensorPow A s) =
      (s : ℤ) • algebraicLineBundleFirstChernClass Y N A := by
    intro s
    induction s with
    | zero =>
      rw [TauCeti.tensorPow_zero]
      rw [algebraicLineBundleFirstChernClass_of_iso Y N
        ⟨(ObjectProperty.ι _).mapIso
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialIsoTensorUnit Y.left).symm⟩,
        htriv, Nat.cast_zero, zero_zsmul]
    | succ k ih =>
      rw [TauCeti.tensorPow_succ]
      rw [algebraicLineBundleFirstChernClass_of_iso Y N
        ⟨(ObjectProperty.ι _).mapIso
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductIsoTensor
            A (TauCeti.tensorPow A k)).symm⟩,
        algebraicLineBundleFirstChernClass_tensor, ih, Nat.cast_succ, add_zsmul,
        one_zsmul, add_comm]
  -- c₁ is natural under pullback
  have hchern : AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap i))
      (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n
        (standardProjectiveO1 n).2) =
      algebraicLineBundleFirstChernClass Y N
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) :=
    algebraicLineBundleFirstChernClass_pullback Y (standardProjectiveO1 n).1 N n i
      (standardProjectiveO1 n).2
  -- the Picard hypothesis: the pullback is the `r`-th tensor power of `A` up to iso
  have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 n).2) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow A r) := by
    rw [hPower, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow]
  have hiso : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 n).2).obj ≅ (TauCeti.tensorPow A r).obj) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hclass
  have hcPull : algebraicLineBundleFirstChernClass Y N
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 n).2) =
      algebraicLineBundleFirstChernClass Y N (TauCeti.tensorPow A r) :=
    algebraicLineBundleFirstChernClass_of_iso Y N hiso
  have reszmap : ∀ z, ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap i)) 2)).hom z =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap i)) 2).hom z := fun z => rfl

  -- naturality of the complex Chern image under pullback along `g`
  have nat : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
        (Opposite.op (TopCat.ofHom (Point.continuousMap i)))).hom
      (complexCoefficientImage (standardProjectiveO1 n).1 n (standardProjectiveO1 n).2) =
      complexCoefficientImage Y N
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) := by
    -- the comparison of `ULift`-coefficients with plain coefficients commutes with pullback
    have uliftNat : ∀ (K : Type) [CommRing K] {X Y : TopCat.{0}} (h : X ⟶ Y),
        TopCat.singularCochainComplexMap (R := ModuleCat.of K (ULift.{0} K)) (k := K)
            (M := ModuleCat.of K (ULift.{0} K)) h ≫ (singularCochainULiftIso K X).1.hom =
          (singularCochainULiftIso K Y).1.hom ≫
            TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K)
              (M := ModuleCat.of K K) h := by
      intro K _ X Y h
      apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change ((singularCochainULiftIso K X).1.hom.f n).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map h) (ModuleCat.of K (ULift.{0} K))).f n ≫ c) =
        (SSet.chainComplexMap (TopCat.toSSet.map h) (ModuleCat.of K K)).f n ≫
          ((singularCochainULiftIso K Y).1.hom.f n).hom c
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      have h1 := (singularCochainULiftIso K X).2 n
        ((SSet.chainComplexMap (TopCat.toSSet.map h) (ModuleCat.of K (ULift.{0} K))).f n ≫ c) σ
      have h2 := (singularCochainULiftIso K Y).2 n c ((TopCat.toSSet.map h).app _ σ)
      change (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj X) σ ≫
          ((singularCochainULiftIso K X).1.hom.f n).hom
            ((SSet.chainComplexMap (TopCat.toSSet.map h) (ModuleCat.of K (ULift.{0} K))).f n ≫ c)).hom 1 =
        (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj X) σ ≫
          (SSet.chainComplexMap (TopCat.toSSet.map h) (ModuleCat.of K K)).f n ≫
            ((singularCochainULiftIso K Y).1.hom.f n).hom c).hom 1
      rw [h1]
      erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
      exact h2.symm
    -- naturality of the integral coefficient map, specialized to `g`
    have hic : TopCat.singularCohomologyMap
          (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (Point.continuousMap i)) 2 ≫
        integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2 =
      integralCoefficientMap (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2 ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom (Point.continuousMap i)) 2) := by
      let TU : TopCat.{0} := TopCat.of (ComplexPoint Y)
      let TV : TopCat.{0} := TopCat.of (ComplexPoint (standardProjectiveO1 n).1)
      let f : TU ⟶ TV := TopCat.ofHom (Point.continuousMap i)
      let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
      let rH := res.mapHomologicalComplex (ComplexShape.up ℕ)
      let EZ := singularCochainULiftIso ℤ
      let EQ := singularCochainULiftIso ℚ
      let G := singularCoefficientChange.{0} (Int.castRingHom ℚ)
      have hZ : TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f ≫ (EZ TU).1.inv =
        (EZ TV).1.inv ≫ TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (k := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) f := by
        rw [Iso.comp_inv_eq, Category.assoc, uliftNat ℤ f, Iso.inv_hom_id_assoc]
      have hG := (singularCoefficientChange_naturality (Int.castRingHom ℚ) f).1
      have hQ : rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) f) ≫ rH.map (EQ TU).1.hom =
        rH.map (EQ TV).1.hom ≫ rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ)
          (k := ℚ) (M := ModuleCat.of ℚ ℚ) f) := by
        rw [← Functor.map_comp, ← Functor.map_comp, uliftNat ℚ f]
      have hc : TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f ≫ ((EZ TU).1.inv ≫ (G TU).1.1 ≫ rH.map (EQ TU).1.hom) =
        ((EZ TV).1.inv ≫ (G TV).1.1 ≫ rH.map (EQ TV).1.hom) ≫
          rH.map (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) f) := by
        rw [reassoc_of% hZ, reassoc_of% hG, hQ]
        simp only [Category.assoc]
        rfl
      have hnat := ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).map
          (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) f)) res
      have e1 : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f 2 ≫
        HomologicalComplex.homologyMap ((EZ TU).1.inv ≫ (G TU).1.1 ≫ rH.map (EQ TU).1.hom) 2 =
        HomologicalComplex.homologyMap ((EZ TV).1.inv ≫ (G TV).1.1 ≫ rH.map (EQ TV).1.hom) 2 ≫
          HomologicalComplex.homologyMap (rH.map (TopCat.singularCochainComplexMap
            (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) f)) 2 := by
        refine (HomologicalComplex.homologyMap_comp _ _ 2).symm.trans ?_
        refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ 2)
        exact congrArg (fun h ↦ HomologicalComplex.homologyMap h 2) hc
      unfold integralCoefficientMap
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (eq_whisker e1 _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact whisker_eq _ hnat
    -- homology-level naturality of the rational ULift comparison, inverted
    have hQv : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap i)) 2 ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).inv =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 := by
      have hUQ : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).hom =
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).hom ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap i)) 2 := by
        have h := congrArg (HomologicalComplex.homologyMap · 2)
          (uliftNat ℚ (TopCat.ofHom (Point.continuousMap i)))
        rwa [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
      have h3 : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap i)) 2 =
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).hom := by
        rw [hUQ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [h3]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    -- homology-level naturality of the complex ULift comparison
    have hUC : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap i)) 2 := by
      have h := congrArg (HomologicalComplex.homologyMap · 2)
        (uliftNat ℂ (TopCat.ofHom (Point.continuousMap i)))
      rwa [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
    -- naturality of the rational-to-complex map `j` on cohomology
    have hj : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
        (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 =
      (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1.2.1 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom (Point.continuousMap i)) 2) :=
      (coefficient_map_natural_for_blowup (TopCat.ofHom (Point.continuousMap i))).1 2
    -- the full comparison composite commutes with pullback, in `ModuleCat ℚ`
    have hC : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap i)) 2 ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).inv ≫
          (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv ≫
          (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1.2.1 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).hom ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap i)) 2) := by
      have hStep : ((ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom (Point.continuousMap i)) 2)) ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom =
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).hom ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap i)) 2) :=
        (Functor.map_comp _ _ _).symm.trans
          ((congrArg (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map hUC).trans
            (Functor.map_comp _ _ _))
      have inner : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
          ((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom) =
        (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1.2.1 2 ≫
          ((ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom (Point.continuousMap i)) 2) ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom) :=
        (Category.assoc _ _ _).symm.trans
          ((eq_whisker hj _).trans (Category.assoc _ _ _))
      have inner2 : (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1.2.1 2 ≫
          ((ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) (TopCat.ofHom (Point.continuousMap i)) 2) ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom) =
        (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1.2.1 2 ≫
          ((ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).hom ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap i)) 2)) :=
        whisker_eq _ hStep
      have outer1 : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap i)) 2 ≫
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).inv ≫
            ((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
              (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
                ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                  (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom)) =
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv ≫
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (Point.continuousMap i)) 2 ≫
            ((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
              (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
                ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                  (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom)) :=
        (Category.assoc _ _ _).symm.trans
          ((eq_whisker hQv _).trans (Category.assoc _ _ _))
      have outer2 := whisker_eq ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv inner
      have outer3 := whisker_eq ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1))).1).inv inner2
      exact outer1.trans (outer2.trans outer3)
    have h1 : (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
              (TopCat.ofHom (Point.continuousMap i)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
              (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n
                (standardProjectiveO1 n).2))) =
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map (TopCat.singularCohomologyMap
            (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom (Point.continuousMap i)) 2)).hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
              (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n
                (standardProjectiveO1 n).2))) := by
      have h' := congrArg (fun h ↦ h.hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
          (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n
            (standardProjectiveO1 n).2))) hic
      rwa [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h'
    have h3 := congrArg (fun h ↦ h.hom
      ((integralCoefficientMap (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (standardProjectiveO1 n).1)) 2).hom
          (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n
            (standardProjectiveO1 n).2)))) hC
    -- assemble
    unfold complexCoefficientImage
    rw [← hchern]
    rw [integralCochainModelComparison_naturality 2 (TopCat.ofHom (Point.continuousMap i))
      (algebraicLineBundleFirstChernClass (standardProjectiveO1 n).1 n (standardProjectiveO1 n).2)]
    rw [h1, reszmap]
    exact h3.symm
  -- now derive the goal
  rw [nat]
  unfold complexCoefficientImage
  rw [hcPull, hpow r]
  rw [map_zsmul (cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom.hom,
    map_zsmul (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom]
  have key := map_zsmul
    (ModuleCat.Hom.hom (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).inv ≫
      (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
      (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom))
    ((r : ℕ) : ℤ)
    ((ModuleCat.Hom.hom (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2))
      ((ModuleCat.Hom.hom (cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom)
        (algebraicLineBundleFirstChernClass Y N A)))
  exact key.trans (Int.cast_smul_eq_zsmul (R := ℂ) ((r : ℕ) : ℤ) _).symm

end HodgeAtoms
