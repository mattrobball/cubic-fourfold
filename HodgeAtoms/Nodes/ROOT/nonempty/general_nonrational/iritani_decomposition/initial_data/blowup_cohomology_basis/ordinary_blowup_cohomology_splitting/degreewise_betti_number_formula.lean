module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import Hironaka.Scheme.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_degreewise_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities
import Hironaka.Scheme.Smooth.BlowUpSmooth

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeAtoms

/-- Degreewise Betti number formula for the blowup of a smooth connected projective
complex variety `X` along a smooth connected closed subvariety `Z ⊂ X` of complex
codimension `r ≥ 2`: for each integer `k`, with `H^q(Y(ℂ); ℂ) = 0` for `q < 0`,
`dim_ℂ H^k(X̃(ℂ); ℂ) = dim_ℂ H^k(X(ℂ); ℂ) + Σ_{ℓ=0}^{r-2} dim_ℂ H^{k-2(ℓ+1)}(Z(ℂ); ℂ)`,
where `φ : X̃ = Bl_Z X → X` is the blowup, `D` its exceptional divisor, `j : D → X̃`
and `π : D → Z` the inclusion and projection, and `p = c₁(O_D(1))`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.degreewise_betti_number_formula"]
theorem degreewise_betti_number_formula
    (X : SmoothProjectiveComplexVariety) (d r : ℕ)
    [ConnectedSpace X.scheme]
    [IsSeparated X.structureMap] [FiniteType X.structureMap]
    [SmoothOfRelativeDimension d X.structureMap]
    (hXdim : topologicalKrullDim X.scheme = (d : WithBot ℕ∞))
    (Z : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral Z.subscheme]
    [ConnectedSpace Z.subscheme] [Nonempty Z.subscheme]
    [SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ X.structureMap)]
    (hZdim : topologicalKrullDim Z.subscheme = ((d - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r) (hrd : r ≤ d) (hZX : Z ≠ ⊥) :
    let Y := Over.mk (Z.blowUpπ ≫ X.structureMap)
    let TX := TopCat.of (ComplexPoint (Over.mk X.structureMap))
    let TZ := TopCat.of (ComplexPoint (Over.mk (Z.subschemeι ≫ X.structureMap)))
    let TB := TopCat.of (ComplexPoint Y)
    let betti : TopCat.{0} → ℤ → ℕ := fun T q =>
      if 0 ≤ q then
        Module.finrank ℂ
          (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q.toNat)
      else 0
    ∀ k : ℤ, betti TB k =
      betti TX k + ∑ ℓ ∈ Finset.range (r - 1), betti TZ (k - 2 * ((ℓ : ℤ) + 1)) := by
  classical
  have hcodim := (smooth_center_pure_dimensions_and_codimension
    X.structureMap d r Z hrd).2.2
  haveI : SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ X.over.hom) := by
    change SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ X.structureMap)
    infer_instance
  haveI : Smooth (Z.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.smooth (d - r) _
  have hXproj : «def.projective_variety» X.over.left X.over.hom :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨gKir, ⟨hKir⟩⟩ :=
    exceptionalHyperplaneClasses X.over hXproj Z r hr hcodim
  have hsplit := ordinary_blowup_cohomology_splitting X Z r hr hcodim gKir hKir
  obtain ⟨hDim, e, he⟩ := hsplit
  -- Recreate the splitting's objects and maps verbatim, so that `he` rewrites
  -- the bijectivity hypothesis of `ordinaryBlowupDegreewiseFinrank`.
  let blX := Nodes.ROOT.nonempty.general_nonrational.blowup X.scheme Z
  let YX : Over (Spec (CommRingCat.of ℂ)) := X.over
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Z.subschemeι ≫ X.over.hom)
  let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (blX.2.1 ≫ X.over.hom)
  let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (blX.2.2.1.subschemeι ≫ YB.hom)
  let φOver : YB ⟶ YX := Over.homMk blX.2.1 rfl
  let jOver : YD ⟶ YB := Over.homMk blX.2.2.1.subschemeι rfl
  let πSch : blX.2.2.1.subscheme ⟶ Z.subscheme :=
    blX.2.2.2.2.1.hom ≫ pullback.snd blX.2.1 Z.subschemeι
  let πOver : YD ⟶ YZ := Over.homMk πSch (by
    change πSch ≫ (Z.subschemeι ≫ X.over.hom) =
      blX.2.2.1.subschemeι ≫ blX.2.1 ≫ X.over.hom
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    simp [πSch, blX, Nodes.ROOT.nonempty.general_nonrational.blowup,
      Scheme.IdealSheafData.exceptionalDivisor])
  let TXs := TopCat.of (ComplexPoint YX)
  let TZs := TopCat.of (ComplexPoint YZ)
  let TDs := TopCat.of (ComplexPoint YD)
  let TBs := TopCat.of (ComplexPoint YB)
  let φTop : TBs ⟶ TXs := TopCat.ofHom (Point.continuousMap φOver)
  let jTop : TDs ⟶ TBs := TopCat.ofHom (Point.continuousMap jOver)
  let πTop : TDs ⟶ TZs := TopCat.ofHom (Point.continuousMap πOver)
  let d' := hKir.ordinaryDivisorDimension
  let n' := hKir.ordinaryAmbientDimension
  letI : SmoothOfRelativeDimension d' YD.hom := hKir.ordinaryDivisorSmooth
  letI : SmoothOfRelativeDimension n' YB.hom := hKir.ordinaryAmbientSmooth
  letI : T2Space (ComplexPoint YD) := hKir.ordinaryDivisorHausdorff
  letI : T2Space (ComplexPoint YB) := hKir.ordinaryAmbientHausdorff
  letI : SecondCountableTopology (ComplexPoint YD) := hKir.ordinaryDivisorSecondCountable
  letI : SecondCountableTopology (ComplexPoint YB) := hKir.ordinaryAmbientSecondCountable
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective YB.hom :=
    (blowup_projectivity (X := X.over) Z).2
  letI : IsClosedImmersion jOver.left := by
    change IsClosedImmersion Z.exceptionalDivisor.subschemeι
    infer_instance
  letI : CompactSpace (ComplexPoint YB) :=
    IsProjective.complexPoint_compactSpace (X := YB)
  letI : CompactSpace (ComplexPoint YD) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
  let orientedD := complexChartTauOrientation d' (ComplexPoint YD)
  let orientedB := complexChartTauOrientation n' (ComplexPoint YB)
  letI := orientedD.choose
  letI := orientedB.choose
  let oD := orientedD.choose_spec.choose
  let oB := orientedB.choose_spec.choose
  let φ : ∀ k : ℕ, ↥(TXs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) →ₗ[ℂ]
      ↥(TBs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
    fun k => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) φTop k).hom
  let centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ,
      ↥(TZs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) →ₗ[ℂ]
        ↥(TBs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (k + 2 * (ℓ.val + 1))) :=
    fun ℓ k =>
      (bettiOrientedGysinPushforward ℂ (2 * d') (2 * n')
        (ComplexPoint YD) (ComplexPoint YB) oD oB jTop
        (2 * ℓ.val + k) (k + 2 * (ℓ.val + 1)) (by omega)).comp
        ((TDs.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val) k (2 * ℓ.val + k) rfl
            ((singularCohomologyCupPower TDs hKir.p).val ℓ.val)).comp
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTop k).hom)
  have hbij : Function.Bijective e.toLinearMap := LinearEquiv.bijective e
  rw [he] at hbij
  -- Finite dimensionality of complex singular cohomology of complex points of a
  -- smooth projective variety, via compact-manifold homology finiteness.
  have hfin : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ),
      SmoothOfRelativeDimension m Y.hom →
      IsProjective Y.hom →
      ∀ k : ℕ, Module.Finite ℂ
        ↥((TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k) := by
    intro Y m hm hproj k
    haveI : SmoothOfRelativeDimension m Y.hom := hm
    haveI : IsProjective Y.hom := hproj
    haveI : T2Space (ComplexPoint Y) := IsProjective.complexPoint_t2Space (X := Y)
    haveI : CompactSpace (ComplexPoint Y) :=
      IsProjective.complexPoint_compactSpace (X := Y)
    haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin m → ℂ)) ⊤ (ComplexPoint Y) := by
      have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin m → ℂ)) ⊤ (ComplexPoint Y) :=
        ComplexPoint.isManifold_omega Y m
      exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
    have hHom : Module.Finite ℂ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) k).obj
          (ModuleCat.of ℂ ℂ)).obj (TopCat.of (ComplexPoint Y))) :=
      TauCeti.finite_singularHomology_of_compactSpace
        (ComplexPoint Y) (modelWithCornersSelf ℝ (Fin m → ℂ)) (ModuleCat.of ℂ ℂ) k
    exact ((TopCat.of (ComplexPoint Y)).finite_singularCohomology_iff k).mpr hHom
  haveI : ∀ k : ℕ, Module.Finite ℂ
      ↥(TXs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
    fun k => hfin YX d (by
      change SmoothOfRelativeDimension d X.structureMap
      infer_instance) (by
      change IsProjective X.structureMap
      infer_instance) k
  haveI : ∀ k : ℕ, Module.Finite ℂ
      ↥(TZs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
    fun k => hfin YZ (d - r) (by
      change SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ X.structureMap)
      infer_instance) (closedSubscheme_isProjective ℂ X.over.hom Z.subschemeι) k
  haveI : ∀ k : ℕ, Module.Finite ℂ
      ↥(TBs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
    fun k => hfin YB d (by
      change SmoothOfRelativeDimension d (Z.blowUpπ ≫ X.structureMap)
      exact smoothOfRelativeDimension_blowUpπ_comp X.structureMap d r Z hrd)
      ((blowup_projectivity (X := X.over) Z).2) k
  have hfinrank := ordinaryBlowupDegreewiseFinrank (K := ℂ) (r := r)
    (X := fun k => ↥(TXs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    (Z := fun k => ↥(TZs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    (B := fun k => ↥(TBs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    φ centerDegMap hbij
  intro _Y _TX _TZ _TB _betti k
  show (if 0 ≤ k then
        Module.finrank ℂ ↥(TBs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k.toNat)
      else 0) =
    (if 0 ≤ k then
        Module.finrank ℂ ↥(TXs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k.toNat)
      else 0) +
    ∑ ℓ ∈ Finset.range (r - 1), (if 0 ≤ k - 2 * ((ℓ : ℤ) + 1) then
        Module.finrank ℂ ↥(TZs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (k - 2 * ((ℓ : ℤ) + 1)).toNat)
      else 0)
  by_cases hk : 0 ≤ k
  · have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    rw [if_pos hk, if_pos hk, hfinrank k.toNat]
    congr 1
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases hℓ : 2 * (ℓ + 1) ≤ k.toNat
    · have h1 : 0 ≤ k - 2 * ((ℓ : ℤ) + 1) := by omega
      have h2 : (k - 2 * ((ℓ : ℤ) + 1)).toNat = k.toNat - 2 * (ℓ + 1) := by omega
      rw [if_pos h1, if_pos hℓ, h2]
    · have h1 : ¬ 0 ≤ k - 2 * ((ℓ : ℤ) + 1) := by omega
      rw [if_neg h1, if_neg hℓ]
  · rw [if_neg hk, if_neg hk]
    have hsum0 : (∑ ℓ ∈ Finset.range (r - 1), (if 0 ≤ k - 2 * ((ℓ : ℤ) + 1) then
        Module.finrank ℂ ↥(TZs.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (k - 2 * ((ℓ : ℤ) + 1)).toNat)
      else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro ℓ _
      exact if_neg (by omega)
    rw [hsum0, add_zero]

end HodgeAtoms
