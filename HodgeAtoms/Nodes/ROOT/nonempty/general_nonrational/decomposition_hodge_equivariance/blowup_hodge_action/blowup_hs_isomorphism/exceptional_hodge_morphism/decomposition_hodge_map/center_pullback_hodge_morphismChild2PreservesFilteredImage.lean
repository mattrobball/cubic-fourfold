module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_antitone
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_above_degree_eq_bot
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_finrank_le_dolbeault
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_class_dolbeault_finrank
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_hypercohomology_finite_dimensional
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing.holomorphic_pullback_represents
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import Other.AlgebraicGeometry.Hodge.FiltrationDegreeZero
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.NatAntidiagonal

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold ContDiff Simplicial

namespace HodgeAtoms

private theorem singularToDeRhamComparison_pullback_natural
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (G : (⨁ k : ℕ, DeRhamHypercohomology Y (k : ℤ)) →ₗ[ℂ]
      (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)))
    (hG : ∀ z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)),
      totalBettiToDeRham X
          (((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) z) =
        G (totalBettiToDeRham Y z))
    (n : ℕ)
    (y : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of (ComplexPoint Y))) : Type)) :
    DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
      (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
        (HodgeAtoms.singularToDeRhamComparison Y n y))) =
    HodgeAtoms.singularToDeRhamComparison X n
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).map
        (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y) := by
  let TX : TopCat.{0} := TopCat.of (ComplexPoint X)
  let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
  let g : TX ⟶ TY := TopCat.ofHom (Point.continuousMap f)
  have hι_nat : ∀ (k : Type) [CommRing k] (R : ModuleCat.{0} k) (m : ℕ)
      (σ : (TopCat.toSSet.obj TX) _⦋m⦌),
      SSet.ιChainComplex (R := R) (TopCat.toSSet.obj TX) σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) R).f m =
        SSet.ιChainComplex (R := R) (TopCat.toSSet.obj TY)
          ((TopCat.toSSet.map g).app (Opposite.op (SimplexCategory.mk m)) σ) := by
    intro k _ R m σ
    simp [SSet.ιChainComplex, SSet.chainComplexMap, SSet.chainComplexFunctor]
  have hULift_cochain : ∀ (k : Type) [CommRing k],
      (singularCochainULiftIso k TY).1.hom ≫
        TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) g =
      TopCat.singularCochainComplexMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
          (M := ModuleCat.of k (ULift.{0} k)) g ≫
        (singularCochainULiftIso k TX).1.hom := by
    intro k _
    let BU := ModuleCat.of k (ULift.{0} k)
    let B := ModuleCat.of k k
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x • (1 : k) := (mul_one x).symm
    have h1 :
        (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫
          (((singularCochainULiftIso k TY).1.hom ≫
            TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g).f m).hom φ).hom 1 =
        (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫
          ((TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) g ≫
            (singularCochainULiftIso k TX).1.hom).f m).hom φ).hom 1 := by
      let φ' : ((TopCat.toSSet.obj TY).chainComplex BU).X m ⟶ BU := φ
      let ψY : ((TopCat.toSSet.obj TY).chainComplex B).X m ⟶ B :=
        ((singularCochainULiftIso k TY).1.hom.f m).hom φ
      let ψX : ((TopCat.toSSet.obj TX).chainComplex B).X m ⟶ B :=
        ((singularCochainULiftIso k TX).1.hom.f m).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map g) BU).f m ≫ φ')
      calc
        (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫
            (((singularCochainULiftIso k TY).1.hom ≫
              TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g).f m).hom φ).hom 1
        _ = ((SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map g) B).f m) ≫ ψY).hom 1 := by
            rw [Category.assoc]; rfl
        _ = (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TY)
              ((TopCat.toSSet.map g).app (Opposite.op ⦋m⦌) σ) ≫ ψY).hom 1 := by
            rw [hι_nat k B m σ]
        _ = ((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj TY)
              ((TopCat.toSSet.map g).app (Opposite.op ⦋m⦌) σ) ≫ φ').hom (ULift.up 1)).down :=
            (singularCochainULiftIso k TY).2 m φ' _
        _ = (((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj TX) σ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map g) BU).f m) ≫ φ').hom (ULift.up 1)).down := by
            rw [hι_nat k BU m σ]
        _ = ((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj TX) σ ≫
              ((SSet.chainComplexMap (TopCat.toSSet.map g) BU).f m ≫ φ')).hom (ULift.up 1)).down := by
            rw [Category.assoc]
        _ = (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫ ψX).hom 1 :=
            ((singularCochainULiftIso k TX).2 m _ σ).symm
        _ = _ := rfl
    change (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫ _).hom x =
      (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj TX) σ ≫ _).hom x
    rw [hx, map_smul, map_smul, h1]
  have hULiftC_hom : ∀ z : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) n).obj (Opposite.op TY) : Type),
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ TX).1.symm).toLinearEquiv)
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n).map (Opposite.op g)).hom z) =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (Opposite.op g)).hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ TY).1.symm).toLinearEquiv) z) := by
    intro z
    have hc := hULift_cochain ℂ
    have hinv :
        (singularCochainULiftIso ℂ TY).1.inv ≫
          TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g =
        TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) g ≫
          (singularCochainULiftIso ℂ TX).1.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hh := congrArg
      (fun m => ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).map m).hom z)
      hinv
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hh
    exact hh.symm
  have hULiftQ_hom : ∀ u : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op TY) : Type),
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ TX).1).toLinearEquiv)
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom u) =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) n).map (Opposite.op g)).hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ TY).1).toLinearEquiv) u) := by
    intro u
    have hh := congrArg
      (fun m => ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).map m).hom u)
      (hULift_cochain ℚ)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hh
    exact hh.symm
  have hCoeff_cochain :
      let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
      (singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g) =
      TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) TX).1.1 := by
    intro R
    let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
    let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x.down • (ULift.up 1 : ULift.{0} ℂ) := by
      apply ULift.ext
      exact (mul_one x.down).symm
    have h1 :
        ((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫
          (((singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (TopCat.singularCochainComplexMap (R := BC) (k := ℂ) (M := BC) g)).f m).hom φ).hom
            (ULift.up 1)).down =
        ((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫
          ((TopCat.singularCochainComplexMap (R := BQ) (k := ℚ) (M := BQ) g ≫
            (singularCoefficientChange (algebraMap ℚ ℂ) TX).1.1).f m).hom φ).hom
            (ULift.up 1)).down := by
      let φ' : ((TopCat.toSSet.obj TY).chainComplex BQ).X m ⟶ BQ := φ
      let ψY : ((TopCat.toSSet.obj TY).chainComplex BC).X m ⟶ BC :=
        ((singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1.f m).hom φ
      let ψX : ((TopCat.toSSet.obj TX).chainComplex BC).X m ⟶ BC :=
        ((singularCoefficientChange (algebraMap ℚ ℂ) TX).1.1.f m).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map g) BQ).f m ≫ φ')
      calc
        ((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫
            (((singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 ≫
              (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
                (TopCat.singularCochainComplexMap (R := BC) (k := ℂ) (M := BC) g)).f m).hom φ).hom
              (ULift.up 1)).down
        _ = (((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map g) BC).f m) ≫ ψY).hom (ULift.up 1)).down := by
            rw [Category.assoc]; rfl
        _ = ((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TY)
              ((TopCat.toSSet.map g).app (Opposite.op ⦋m⦌) σ) ≫ ψY).hom (ULift.up 1)).down := by
            rw [hι_nat ℂ BC m σ]
        _ = algebraMap ℚ ℂ ((SSet.ιChainComplex (R := BQ) (TopCat.toSSet.obj TY)
              ((TopCat.toSSet.map g).app (Opposite.op ⦋m⦌) σ) ≫ φ').hom (ULift.up 1)).down :=
            (singularCoefficientChange (algebraMap ℚ ℂ) TY).2.1 m φ' _
        _ = algebraMap ℚ ℂ (((SSet.ιChainComplex (R := BQ) (TopCat.toSSet.obj TX) σ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map g) BQ).f m) ≫ φ').hom (ULift.up 1)).down := by
            rw [hι_nat ℚ BQ m σ]
        _ = algebraMap ℚ ℂ ((SSet.ιChainComplex (R := BQ) (TopCat.toSSet.obj TX) σ ≫
              ((SSet.chainComplexMap (TopCat.toSSet.map g) BQ).f m ≫ φ')).hom (ULift.up 1)).down := by
            rw [Category.assoc]
        _ = ((SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫ ψX).hom (ULift.up 1)).down :=
            ((singularCoefficientChange (algebraMap ℚ ℂ) TX).2.1 m _ σ).symm
        _ = _ := rfl
    change (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫ _).hom x =
      (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj TX) σ ≫ _).hom x
    rw [hx, map_smul, map_smul]
    exact congrArg (x.down • ·) (ULift.ext h1)
  have hCoeff_hom : ∀ u : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op TY) : Type),
      ((rationalToComplexBettiCoefficients TX).1.2.1 n).hom
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom u) =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (Opposite.op g)).hom
        (((rationalToComplexBettiCoefficients TY).1.2.1 n).hom u) := by
    intro u
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let ψC := TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
      (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g
    let scψC := (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ)
      (ComplexShape.up ℕ) n).map ψC
    have hnatIso :
        HomologicalComplex.homologyMap ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map ψC) n ≫
          (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom =
        (((TY.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom ≫
          R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n) :=
      ShortComplex.mapHomologyIso_hom_naturality scψC R
    have h1 : (rationalToComplexBettiCoefficients TY).1.2.1 n ≫
        R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n) =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n ≫
          (rationalToComplexBettiCoefficients TX).1.2.1 n := by
      rw [(rationalToComplexBettiCoefficients TY).2.2.1 n,
        (rationalToComplexBettiCoefficients TX).2.2.1 n,
        (singularCoefficientChange (algebraMap ℚ ℂ) TY).2.2 n,
        (singularCoefficientChange (algebraMap ℚ ℂ) TX).2.2 n]
      calc
        (HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 n ≫
            (((TY.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom) ≫
            R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n)
        _ = HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 n ≫
            ((((TY.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom ≫
            R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n)) := Category.assoc _ _ _
        _ = HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 n ≫
            (HomologicalComplex.homologyMap ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map ψC) n ≫
            (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom) := by rw [← hnatIso]
        _ = (HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 n ≫
            HomologicalComplex.homologyMap ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map ψC) n) ≫
            (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom := (Category.assoc _ _ _).symm
        _ = HomologicalComplex.homologyMap
            ((singularCoefficientChange (algebraMap ℚ ℂ) TY).1.1 ≫
              (R.mapHomologicalComplex (ComplexShape.up ℕ)).map ψC) n ≫
            (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom := by
          rw [HomologicalComplex.homologyMap_comp]
        _ = HomologicalComplex.homologyMap
            (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g ≫
              (singularCoefficientChange (algebraMap ℚ ℂ) TX).1.1) n ≫
            (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom := by
          rw [hCoeff_cochain]
        _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n ≫
            HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TX).1.1 n) ≫
            (((TX.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom := by
          rw [HomologicalComplex.homologyMap_comp]
        _ = _ := Category.assoc _ _ _
    exact (congrArg (fun m => m.hom u) h1).symm
  have hHC_cochain :
      (bettiHcCochainIso ℚ TY).hom ≫ singularCochainComplexMap ℚ g =
      TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g ≫
        (bettiHcCochainIso ℚ TX).hom := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro c
    rfl
  have hHC_hom : ∀ u : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n).obj (Opposite.op TY) : Type),
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ TX)).toLinearEquiv)
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) n).map (Opposite.op g)).hom u) =
      cohomologyMap ℚ n g
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ TY)).toLinearEquiv) u) := by
    intro u
    have hh := congrArg
      (fun m => ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).map m).hom u)
      hHC_cochain
    simp only [Functor.map_comp, ModuleCat.hom_comp] at hh
    exact hh.symm
  have hGn_tmul : ∀ (c : ℂ) (x : (Cohomology ℚ (TopCat.of (ComplexPoint Y)) n : Type)),
      DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
        (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
          (c • fieldToDeRhamCohomologyLinear ℚ Y n
            (letI : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
              fun U => openParacompactSpace Y U
             (rationalCohomologyLinearEquivSingularCohomology Y n).symm x)))) =
      c • fieldToDeRhamCohomologyLinear ℚ X n
        (letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
          fun U => openParacompactSpace X U
         (rationalCohomologyLinearEquivSingularCohomology X n).symm
          (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)) x)) := by
    intro c x
    let z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) :=
      c ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) n x
    have hz := congrArg
      (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n) (hG z)
    dsimp only [z] at hz
    rw [LinearMap.baseChange_tmul, DirectSum.lmap_lof] at hz
    rw [totalBettiToDeRham_tmul_lof, totalBettiToDeRham_tmul_lof,
      DirectSum.component.lof_self] at hz
    set_option maxRecDepth 2000 in
    exact hz.symm
  have hAssemble :
      ∀ {HQY HQX HCY HCX SHY SHX : Type} {DRY DRX : Type 1}
        [AddCommGroup HQY] [Module ℚ HQY] [AddCommGroup HQX] [Module ℚ HQX]
        [AddCommGroup HCY] [Module ℂ HCY] [AddCommGroup HCX] [Module ℂ HCX]
        [AddCommGroup SHY] [Module ℚ SHY] [AddCommGroup SHX] [Module ℚ SHX]
        [AddCommGroup DRY] [Module ℂ DRY] [Module ℚ DRY] [IsScalarTower ℚ ℂ DRY]
        [AddCommGroup DRX] [Module ℂ DRX] [Module ℚ DRX] [IsScalarTower ℚ ℂ DRX]
        (fQ : HQY →ₗ[ℚ] HQX) (fC : HCY →ₗ[ℂ] HCX)
        (bY : (ℂ ⊗[ℚ] HQY) ≃ₗ[ℂ] HCY) (bX : (ℂ ⊗[ℚ] HQX) ≃ₗ[ℂ] HCX)
        (hb : ∀ t, fC (bY t) = bX ((fQ.baseChange ℂ) t))
        (qY : HQY ≃ₗ[ℚ] SHY) (qX : HQX ≃ₗ[ℚ] SHX)
        (gY : SHY →ₗ[ℚ] DRY) (hgY : Function.Bijective (gY.liftBaseChange ℂ))
        (gX : SHX →ₗ[ℚ] DRX) (hgX : Function.Bijective (gX.liftBaseChange ℂ))
        (G' : DRY →ₗ[ℂ] DRX)
        (hG' : ∀ (c : ℂ) (v : HQY), G' (c • gY (qY v)) = c • gX (qX (fQ v)))
        (z : HCY),
        G' ((LinearEquiv.ofBijective (gY.liftBaseChange ℂ) hgY)
              ((qY.baseChange ℚ ℂ _ _) (bY.symm z))) =
          (LinearEquiv.ofBijective (gX.liftBaseChange ℂ) hgX)
            ((qX.baseChange ℚ ℂ _ _) (bX.symm (fC z))) := by
    intro HQY HQX HCY HCX SHY SHX DRY DRX
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fQ fC bY bX hb qY qX gY hgY gX hgX G' hG' z
    have hsymm : bX.symm (fC z) = (fQ.baseChange ℂ) (bY.symm z) := by
      apply bX.injective
      rw [LinearEquiv.apply_symm_apply, ← hb, LinearEquiv.apply_symm_apply]
    rw [hsymm]
    generalize bY.symm z = t
    induction t using TensorProduct.inductionOn with
    | tmul c v =>
      have hY : (LinearEquiv.ofBijective (gY.liftBaseChange ℂ) hgY)
          ((qY.baseChange ℚ ℂ _ _) (c ⊗ₜ[ℚ] v)) = c • gY (qY v) := by
        change (gY.liftBaseChange ℂ) (c ⊗ₜ[ℚ] qY v) = _
        rw [LinearMap.liftBaseChange_tmul]
      have hX : (LinearEquiv.ofBijective (gX.liftBaseChange ℂ) hgX)
          ((qX.baseChange ℚ ℂ _ _) ((fQ.baseChange ℂ) (c ⊗ₜ[ℚ] v))) = c • gX (qX (fQ v)) := by
        change (gX.liftBaseChange ℂ) (c ⊗ₜ[ℚ] qX (fQ v)) = _
        rw [LinearMap.liftBaseChange_tmul]
      rw [hY, hX]
      exact hG' c v
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [map_add, ht₁, ht₂]
  let Gn : DeRhamHypercohomology Y (n : ℤ) →ₗ[ℂ] DeRhamHypercohomology X (n : ℤ) :=
    (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n).comp
      (G.comp (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n))
  change Gn (HodgeAtoms.singularToDeRhamComparison Y n y) = _
  simp only [HodgeAtoms.singularToDeRhamComparison_eq]
  conv_lhs => erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  conv_rhs => erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hULiftC_y := hULiftC_hom y
  dsimp only [TX, TY, g] at hULiftC_y
  erw [hULiftC_y]
  set_option maxRecDepth 2000 in
  refine hAssemble
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (Opposite.op g)).hom
    _ _ ?_ _ _
    (fieldToDeRhamCohomologyLinear ℚ Y n) _ (fieldToDeRhamCohomologyLinear ℚ X n) _
    Gn ?_ _
  · intro t
    induction t using TensorProduct.inductionOn with
    | tmul c u =>
      change ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (Opposite.op g)).hom
          ((((rationalToComplexBettiCoefficients TY).1.2.1 n).hom.liftBaseChange ℂ)
            (c ⊗ₜ[ℚ] u)) =
        (((rationalToComplexBettiCoefficients TX).1.2.1 n).hom.liftBaseChange ℂ)
          (c ⊗ₜ[ℚ] ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom u)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      exact (LinearMap.map_smul _ c _).trans (congrArg (c • ·) (hCoeff_hom u).symm)
    | add t₁ t₂ ht₁ ht₂ =>
      change ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (Opposite.op g)).hom
          ((((rationalToComplexBettiCoefficients TY).1.2.1 n).hom.liftBaseChange ℂ)
            (t₁ + t₂)) =
        (((rationalToComplexBettiCoefficients TX).1.2.1 n).hom.liftBaseChange ℂ)
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom.baseChange ℂ (t₁ + t₂))
      rw [map_add, map_add, map_add]
      exact (LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) ht₁ ht₂)
  · intro c v
    have hv :
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℚ TX)).toLinearEquiv)
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ TX).1).toLinearEquiv)
              (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
                (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom v)) =
        cohomologyMap ℚ n g
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℚ TY)).toLinearEquiv)
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ TY).1).toLinearEquiv) v)) := by
      rw [hULiftQ_hom v]
      exact hHC_hom _
    let : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
      fun U => openParacompactSpace X U
    let : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
      fun U => openParacompactSpace Y U
    change DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
        (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
          (c • fieldToDeRhamCohomologyLinear ℚ Y n
            ((rationalCohomologyLinearEquivSingularCohomology Y n).symm
              ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                (bettiHcCochainIso ℚ TY)).toLinearEquiv)
                ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
                  (singularCochainULiftIso ℚ TY).1).toLinearEquiv) v)))))) =
      c • fieldToDeRhamCohomologyLinear ℚ X n
        ((rationalCohomologyLinearEquivSingularCohomology X n).symm
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℚ TX)).toLinearEquiv)
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ TX).1).toLinearEquiv)
                (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
                  (ModuleCat.of ℚ (ULift.{0} ℚ)) n).map (Opposite.op g)).hom v))))
    rw [hv]
    set_option maxRecDepth 2000 in
    exact hGn_tmul c _

private theorem hodgeFiltration_eq_iSup_deRhamClass
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (dY : ℕ) [SmoothOfRelativeDimension dY Y.hom]
    [IsManifold 𝓘(ℝ, Fin dY → ℂ) ∞ (ComplexPoint Y)]
    (r n : ℕ) :
    (⨆ (i : ↥(Finset.antidiagonal n)) (_ : r ≤ i.1.1),
      ((Finset.mem_antidiagonal.mp i.2) ▸
        (HodgeAtoms.deRhamClass (E := Fin dY → ℂ) (ComplexPoint Y)).2 i.1.1 i.1.2).map
        (HodgeAtoms.singularToDeRhamComparison Y n).toLinearMap) =
      hodgeFiltrationComplexSubmodule Y (r : ℤ) (n : ℤ) := by
  have : CompactSpace (ComplexPoint Y) := inferInstance
  have hprojY := complexPoint_projective_embedding Y dY
  have : FiniteDimensional ℂ (DeRhamHypercohomology Y (n : ℤ)) :=
    finiteDimensional_deRhamHypercohomology Y n
  let ΦY := HodgeAtoms.singularToDeRhamComparison Y n
  let DY := (HodgeAtoms.deRhamClass (E := Fin dY → ℂ) (ComplexPoint Y)).2
  let W : ↥(Finset.antidiagonal n) → Submodule ℂ (DeRhamHypercohomology Y (n : ℤ)) :=
    fun i => ((Finset.mem_antidiagonal.mp i.2) ▸ DY i.1.1 i.1.2).map ΦY.toLinearMap
  have hInt : DirectSum.IsInternal W := by
    have hint := HodgeAtoms.hodgeDecompositionDirectSum (E := Fin dY → ℂ)
      (ComplexPoint Y) n hprojY
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    let o := Submodule.orderIsoMapComap ΦY
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr hint.1, ?_⟩
    have h1 := o.map_iSup (fun i : ↥(Finset.antidiagonal n) =>
      ((Finset.mem_antidiagonal.mp i.2) ▸ DY i.1.1 i.1.2))
    rw [hint.2, o.map_top] at h1
    exact h1.symm
  let s : Set (↥(Finset.antidiagonal n)) := {i | r ≤ i.1.1}
  let High : Submodule ℂ (DeRhamHypercohomology Y (n : ℤ)) := ⨆ i ∈ s, W i
  have hInd : iSupIndep W :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp hInt).1
  have hIndS : iSupIndep (fun i : s => W i) := hInd.comp Subtype.val_injective
  have hIntHigh : DirectSum.IsInternal (fun i : s => (W i).comap High.subtype) :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep s hIndS
  have hW_le_step : ∀ {k : ℕ} (aN bN : ℕ) (h : aN + bN = k),
      ((h ▸ DY aN bN).map (HodgeAtoms.singularToDeRhamComparison Y k).toLinearMap) ≤
        hodgeFiltrationComplexSubmodule Y (aN : ℤ) (k : ℤ) := by
    intro k aN bN h
    subst h
    exact smoothType_maps_to_hodgeFiltration Y dY aN bN
  have hHighLe : High ≤ hodgeFiltrationComplexSubmodule Y (r : ℤ) (n : ℤ) := by
    refine iSup₂_le fun i hi => ?_
    have hstep : W i ≤ hodgeFiltrationComplexSubmodule Y (i.1.1 : ℤ) (n : ℤ) :=
      hW_le_step i.1.1 i.1.2 (Finset.mem_antidiagonal.mp i.2)
    exact le_trans hstep
      (hodgeFiltration_antitone Y (show (r : ℤ) ≤ (i.1.1 : ℤ) by exact_mod_cast hi) (n : ℤ))
  have hW_finrank_step : ∀ {k : ℕ} (aN bN : ℕ) (h : aN + bN = k),
      Module.finrank ℂ
          (((h ▸ DY aN bN).map (HodgeAtoms.singularToDeRhamComparison Y k).toLinearMap) :
            Submodule ℂ (DeRhamHypercohomology Y (k : ℤ))) =
        Module.finrank ℂ
          (TauCeti.dolbeaultCohomology (Fin dY → ℂ) (ComplexPoint Y) ℂ aN bN) := by
    intro k aN bN h
    subst h
    exact ((HodgeAtoms.singularToDeRhamComparison Y (aN + bN)).submoduleMap
      (DY aN bN)).symm.finrank_eq.trans
      (deRhamClass_dolbeault_finrank (E := Fin dY → ℂ) (ComplexPoint Y) hprojY aN bN)
  have hfinHigh : Module.finrank ℂ High =
      ∑ ij ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1),
        Module.finrank ℂ
          (TauCeti.dolbeaultCohomology (Fin dY → ℂ) (ComplexPoint Y) ℂ ij.1 ij.2) := by
    classical
    have : FiniteDimensional ℂ High := inferInstance
    have : ∀ i : s, Module.Finite ℂ ↥((W i).comap High.subtype) := fun _ => inferInstance
    let eHigh := LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun i : s => (W i).comap High.subtype)) hIntHigh
    have hsumW : Module.finrank ℂ High = ∑ i : s, Module.finrank ℂ (W i) := by
      rw [← eHigh.finrank_eq, Module.finrank_directSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Submodule.comapSubtypeEquivOfLe
        (le_biSup (fun j => W j) i.2)).finrank_eq
    rw [hsumW]
    refine Finset.sum_bij (fun (i : s) (_ : i ∈ Finset.univ) => i.1.1)
      (fun i _ => Finset.mem_filter.mpr ⟨i.1.2, i.2⟩)
      (fun i₁ _ i₂ _ h => Subtype.ext (Subtype.ext h))
      (fun ij hij => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hij
        exact ⟨⟨⟨ij, h1⟩, h2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => hW_finrank_step i.1.1.1 i.1.1.2 (Finset.mem_antidiagonal.mp i.1.2))
  have hfinF := hodgeFiltration_finrank_le_dolbeault Y dY r n
  exact Submodule.eq_of_le_of_finrank_le hHighLe (hfinF.trans_eq hfinHigh.symm)

/-- The transported pullback preserves the image of the p-truncated de Rham complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism.child2.preserves_filtered_image"]
theorem centerPullbackFilteredDeRham_preserves_filtered_image
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (G : (⨁ k : ℕ, DeRhamHypercohomology Y (k : ℤ)) →ₗ[ℂ]
      (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)))
    (hG : ∀ z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)),
      totalBettiToDeRham X
          (((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) z) =
        G (totalBettiToDeRham Y z))
    (p : ℤ) (n : ℕ) :
    ∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
      DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
        (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
          (filteredToDeRhamCohomology Y p (n : ℤ) a))) ∈
        (filteredToDeRhamCohomology X p (n : ℤ)).range := by
  intro a
  by_cases hp0 : p ≤ 0
  · have htop : hodgeFiltrationComplexSubmodule X p (n : ℤ) = ⊤ := by
      have hle := hodgeFiltration_antitone X hp0 (n : ℤ)
      rw [hodgeFiltrationComplexSubmodule_zero_eq_top X (n : ℤ)] at hle
      exact top_le_iff.mp hle
    show DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
        (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
          (filteredToDeRhamCohomology Y p (n : ℤ) a))) ∈
      hodgeFiltrationComplexSubmodule X p (n : ℤ)
    rw [htop]
    exact Submodule.mem_top
  · by_cases hbig : (n : ℤ) < p
    · have hbot : hodgeFiltrationComplexSubmodule Y p (n : ℤ) = ⊥ := by
        have hidx : ((n + 1 : ℕ) : ℤ) ≤ p := by
          rw [Nat.cast_succ]
          exact Int.add_one_le_of_lt hbig
        have hle := hodgeFiltration_antitone Y hidx (n : ℤ)
        rw [hodgeFiltration_above_degree_eq_bot Y ((n + 1 : ℕ) : ℤ) (n : ℤ) (by omega)] at hle
        exact le_bot_iff.mp hle
      have ha0 : filteredToDeRhamCohomology Y p (n : ℤ) a = 0 := by
        have hmem : filteredToDeRhamCohomology Y p (n : ℤ) a ∈
            hodgeFiltrationComplexSubmodule Y p (n : ℤ) := ⟨a, rfl⟩
        rw [hbot] at hmem
        exact (Submodule.mem_bot ℂ).mp hmem
      rw [ha0, map_zero, map_zero, map_zero]
      exact ⟨0, map_zero _⟩
    · have hppos : 0 ≤ p := le_of_lt (lt_of_not_ge hp0)
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hppos
      obtain ⟨dX, _⟩ : ∃ dX : ℕ, SmoothOfRelativeDimension dX X.hom :=
        ⟨TopologicalSpace.dim X.left, inferInstance⟩
      obtain ⟨dY, _⟩ : ∃ dY : ℕ, SmoothOfRelativeDimension dY Y.hom :=
        ⟨TopologicalSpace.dim Y.left, inferInstance⟩
      have : IsManifold 𝓘(ℝ, Fin dX → ℂ) ∞ (ComplexPoint X) :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin dX → ℂ) ∞ (ComplexPoint X))
      have : IsManifold 𝓘(ℝ, Fin dY → ℂ) ∞ (ComplexPoint Y) :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin dY → ℂ) ∞ (ComplexPoint Y))
      let ΦX := HodgeAtoms.singularToDeRhamComparison X n
      let ΦY := HodgeAtoms.singularToDeRhamComparison Y n
      let DX := (HodgeAtoms.deRhamClass (E := Fin dX → ℂ) (ComplexPoint X)).2
      let DY := (HodgeAtoms.deRhamClass (E := Fin dY → ℂ) (ComplexPoint Y)).2
      let W : ↥(Finset.antidiagonal n) → Submodule ℂ (DeRhamHypercohomology Y (n : ℤ)) :=
        fun i => ((Finset.mem_antidiagonal.mp i.2) ▸ DY i.1.1 i.1.2).map ΦY.toLinearMap
      let s : Set (↥(Finset.antidiagonal n)) := {i | r ≤ i.1.1}
      have hFilt : (⨆ i ∈ s, W i) = hodgeFiltrationComplexSubmodule Y (r : ℤ) (n : ℤ) :=
        hodgeFiltration_eq_iSup_deRhamClass Y dY r n
      have hOne : ∀ (i : s) (w : DeRhamHypercohomology Y (n : ℤ)), w ∈ W i →
          DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
            (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n w)) ∈
          hodgeFiltrationComplexSubmodule X (r : ℤ) (n : ℤ) := by
        intro i w hw
        have hpull_step : ∀ {k : ℕ} (aN bN : ℕ) (h : aN + bN = k)
            (y : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))) : Type)),
            y ∈ (h ▸ DY aN bN) →
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k).map
              (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y ∈ (h ▸ DX aN bN) := by
          intro k aN bN h y hy
          subst h
          obtain ⟨η, hT, hZ, hcl⟩ := exists_form_of_mem_hodge (ComplexPoint Y) aN bN y hy
          obtain ⟨ξ, hTξ, hZξ, hξ⟩ := holomorphic_pullback_represents X Y dX dY f aN bN η hT hZ
          rw [← hcl, ← hξ]
          exact deRhamClass_mem_hodge (ComplexPoint X) aN bN ξ hTξ hZξ
        have hX_le_step : ∀ {k : ℕ} (aN bN : ℕ) (h : aN + bN = k),
            ((h ▸ DX aN bN).map (HodgeAtoms.singularToDeRhamComparison X k).toLinearMap) ≤
              hodgeFiltrationComplexSubmodule X (aN : ℤ) (k : ℤ) := by
          intro k aN bN h
          subst h
          exact smoothType_maps_to_hodgeFiltration X dX aN bN
        rcases hw with ⟨y, hy, rfl⟩
        rw [LinearEquiv.coe_coe, singularToDeRhamComparison_pullback_natural f G hG n y]
        have hpull := hpull_step i.1.1.1 i.1.1.2 (Finset.mem_antidiagonal.mp i.1.2) y hy
        have hmemX : ΦX (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) n).map
            (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y) ∈
            (((Finset.mem_antidiagonal.mp i.1.2) ▸ DX i.1.1.1 i.1.1.2).map ΦX.toLinearMap) :=
          ⟨_, hpull, rfl⟩
        exact hodgeFiltration_antitone X (show (r : ℤ) ≤ (i.1.1.1 : ℤ) by exact_mod_cast i.2)
          (n : ℤ) (hX_le_step i.1.1.1 i.1.1.2 (Finset.mem_antidiagonal.mp i.1.2) hmemX)
      have hbF : filteredToDeRhamCohomology Y (r : ℤ) (n : ℤ) a ∈
          hodgeFiltrationComplexSubmodule Y (r : ℤ) (n : ℤ) := ⟨a, rfl⟩
      have hbHigh : filteredToDeRhamCohomology Y (r : ℤ) (n : ℤ) a ∈ ⨆ i ∈ s, W i := by
        rw [hFilt]
        exact hbF
      let Gn : DeRhamHypercohomology Y (n : ℤ) →ₗ[ℂ] DeRhamHypercohomology X (n : ℤ) :=
        (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n).comp
          (G.comp (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n))
      have hle : (⨆ i ∈ s, W i) ≤
          (hodgeFiltrationComplexSubmodule X (r : ℤ) (n : ℤ)).comap Gn :=
        iSup₂_le fun i hi w hw => hOne ⟨i, hi⟩ w hw
      exact hle hbHigh

end HodgeAtoms
