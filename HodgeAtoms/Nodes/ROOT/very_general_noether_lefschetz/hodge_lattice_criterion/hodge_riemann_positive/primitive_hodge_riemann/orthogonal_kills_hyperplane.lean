module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child1
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child3
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child4
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TauCeti.ComplexManifold

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- On a smooth cubic fourfold, a real degree-four class orthogonal to `h²` under the intersection form is killed by cup product with the real hyperplane class `h`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane"]
theorem primitiveHodgeRiemann_orthogonal_kills_hyperplane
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
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv (MonoidalCategory.leftUnitor RR).hom
        2 4 6 rfl h_R v
    ∀ v : H4_R, q_R v h2_R = 0 → cupR v = 0 := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c
    h2_Z h2_R H22 pairings _q_C q_R EU2 h_R RR cupR v hv
  have hspec := Classical.choose_spec
    (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : ConnectedSpace Y.left := inferInstance
  -- Only the `H²`–`H⁴` cup and the degree-six coefficient map are needed below.
  let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
  let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
  let H6_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 6
  let H6_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 6
  let EU6 : ∀ (k : Type) [CommRing k],
      X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 6 ≅
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 6 :=
    fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 6).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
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
  let cupC62 : H6_C → H2_C → X.singularCohomology CC ℂ CC 8 := fun w a ↦
    X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
      6 2 8 rfl w a
  let cupC44 : H4_C → H4_C → X.singularCohomology CC ℂ CC 8 := fun a b ↦
    X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
      4 4 8 rfl a b
  let fundamental := Classical.choose (ExistsUnique.exists
    (HodgeAtoms.integral_complex_fundamental_class 4 Y))
  let fundamentalC := HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8 fundamental
  have hcup : ∀ u : H4_R, c6 (cupR u) = cupC22 (c2 h_R) (c u) :=
    (orthogonalKills_coeffCompat F hF hhom hSmooth).1
  have hsq : c h2_R = cupC22sq (c2 h_R) (c2 h_R) :=
    (orthogonalKills_coeffCompat F hF hhom hSmooth).2.1
  have hinj : ∀ w, c6 w = 0 → w = 0 :=
    (orthogonalKills_coeffCompat F hF hhom hSmooth).2.2
  have hspan : ∀ a : H2_C, ∃ t : ℂ, a = t • (c2 h_R) :=
    orthogonalKills_h2Span F hF hhom hSmooth
  have hnondeg : ∀ w : H6_C, (∀ a : H2_C,
      (X.singularKronecker ℂ 8 (cupC62 w a)).hom fundamentalC = 0) → w = 0 :=
    orthogonalKills_poincareNondegenerate F hF hhom hSmooth
  have htriple : ∀ (hc : H2_C) (vc : H4_C),
      cupC62 (cupC22 hc vc) hc = cupC44 vc (cupC22sq hc hc) :=
    orthogonalKills_tripleCup X
  -- Orthogonality over `ℝ` is orthogonality over `ℂ` along `c`.
  have horthC : pairings.1 (c v) (c h2_R) = 0 := by
    have h0 := hspec.2 v h2_R
    have hz : ((q_R v h2_R : ℝ) : ℂ) = 0 := by
      rw [hv]
      simp
    exact (hz.symm.trans h0).symm
  have hcongr : pairings.1 (c v) (cupC22sq (c2 h_R) (c2 h_R)) =
      pairings.1 (c v) (c h2_R) :=
    congrArg (fun w => pairings.1 (c v) w) hsq.symm
  have horthSq : pairings.1 (c v) (cupC22sq (c2 h_R) (c2 h_R)) = 0 :=
    hcongr.trans horthC
  -- `pairings.1` is Kronecker evaluation on the fundamental class.
  have hqEq : pairings.1 (c v) (cupC22sq (c2 h_R) (c2 h_R)) =
      (X.singularKronecker ℂ 8 (cupC44 (c v) (cupC22sq (c2 h_R) (c2 h_R)))).hom fundamentalC :=
    hspec.1 _ _
  -- The triple product `h ∪ v ∪ h` is `v ∪ h²`.
  have htripleV : cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R) =
      cupC44 (c v) (cupC22sq (c2 h_R) (c2 h_R)) :=
    htriple _ _
  have hpairH : (X.singularKronecker ℂ 8
      (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R))).hom fundamentalC = 0 := by
    calc (X.singularKronecker ℂ 8
          (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R))).hom fundamentalC
        = (X.singularKronecker ℂ 8
          (cupC44 (c v) (cupC22sq (c2 h_R) (c2 h_R)))).hom fundamentalC :=
        congrArg (fun α : X.singularCohomology CC ℂ CC 8 =>
          (X.singularKronecker ℂ 8 α).hom fundamentalC) htripleV
        _ = pairings.1 (c v) (cupC22sq (c2 h_R) (c2 h_R)) := hqEq.symm
        _ = 0 := horthSq
  -- Hence `w = h ∪ v` pairs trivially with every generator of `H²(ℂ)`.
  have hall : ∀ a : H2_C,
      (X.singularKronecker ℂ 8 (cupC62 (cupC22 (c2 h_R) (c v)) a)).hom fundamentalC = 0 := by
    intro a
    obtain ⟨t, rfl⟩ := hspan a
    have e1 : cupC62 (cupC22 (c2 h_R) (c v)) (t • (c2 h_R)) =
        t • (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R)) :=
      map_smul (X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv
        (MonoidalCategory.leftUnitor CC).hom 6 2 8 rfl (cupC22 (c2 h_R) (c v))) t (c2 h_R)
    have e2 : (X.singularKronecker ℂ 8
          (t • (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R)))).hom fundamentalC =
        t • (X.singularKronecker ℂ 8
          (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R))).hom fundamentalC := by simp [map_smul]
    calc (X.singularKronecker ℂ 8
          (cupC62 (cupC22 (c2 h_R) (c v)) (t • (c2 h_R)))).hom fundamentalC
        = (X.singularKronecker ℂ 8
          (t • (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R)))).hom fundamentalC :=
        congrArg (fun α : X.singularCohomology CC ℂ CC 8 =>
          (X.singularKronecker ℂ 8 α).hom fundamentalC) e1
        _ = t • (X.singularKronecker ℂ 8
          (cupC62 (cupC22 (c2 h_R) (c v)) (c2 h_R))).hom fundamentalC := e2
        _ = 0 := by simp [hpairH]
  have hwC : cupC22 (c2 h_R) (c v) = 0 := hnondeg _ hall
  -- Descend to `ℝ` by zero kernel of `c₆`.
  have hc6 : c6 (cupR v) = 0 := (hcup v).trans hwC
  exact hinj _ hc6

end
