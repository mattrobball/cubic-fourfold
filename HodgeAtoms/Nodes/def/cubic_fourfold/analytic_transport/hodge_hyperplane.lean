module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalCubicFiber_smoothOfRelativeDimension
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.cohomology
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.smooth_fiber_rational_point
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hodge_pieces
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.chart_injective
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For the natural ambient comparison `ψ : X_b(ℂ) ≃ₜ T_F`, pullback by `ψ.symm` carries
each Hodge piece onto the corresponding piece and sends the complex first Chern class of
the ambient twist to minus the complexification of the rational hyperplane class (the raw
Thom-Euler `c₁` and the exponential-sequence hyperplane class have opposite normalizations). The comparison
`η : T_F ≃ₜ H_F(ℂ)` giving the cubic charts and the class on `T_F` fits the same fiber
isomorphism `φ` over projective space. -/
@[blueprint "def.cubic_fourfold.analytic_transport.hodge_hyperplane"]
theorem universalCubicFiber_hodge_hyperplane
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    let Xsch := Over.mk (pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b)
    let Hsch := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let ι : Hsch ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom)
        (cubicHypersurfaceInclusion_comp_structure F hF hhom)
    haveI : IsClosedImmersion ι.left :=
      («def.cubic_fourfold.fiber_identification» F hF hhom).elim fun _ h => h.1
    let iX : Xsch.left ⟶ (standardProjectiveO1 5).1.left :=
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
        universalAmbientProjection
    let O1 := (standardProjectiveO1 5).2
    let LX := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX).obj O1
    let LH := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj O1
    let cX := algebraicLineBundleComplexFirstChern Xsch LX
    let cH := algebraicLineBundleComplexFirstChern Hsch LH
    let hH := (letI : Smooth Hsch.hom := hsmooth
               hyperplaneClass Hsch ι)
    let X := TopCat.of (ComplexPoint Xsch)
    let T := cubicFourfoldComplexPoints F hF hhom
    let fInv : T ⟶ X := TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩
    let pull := fun k => TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) fInv k
    let unlift (K : Type) [Field K] :=
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso K T).1
    let coeff := fun a => (unlift ℂ).hom
      ((rationalToComplexBettiCoefficients T).1.2.1 2 ((unlift ℚ).inv a))
    haveI : SmoothOfRelativeDimension 4 Xsch.hom :=
      universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    haveI : SmoothOfRelativeDimension 4 Hsch.hom :=
      (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
    haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (ComplexPoint Xsch) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Xsch))
    haveI : CompactSpace T := isCompact_iff_compactSpace.mp
      (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
    haveI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
      @Projectivization.instT2Space ℂ (Fin 6 → ℂ) _ _ _ _ _ _ _ _ _
    haveI : T2Space T :=
      inferInstanceAs (T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
    haveI : T2Space (ComplexPoint Xsch) := ψ.isEmbedding.t2Space
    haveI : CompactSpace (ComplexPoint Xsch) := ψ.symm.compactSpace
    (∀ g : ComplexPoint Xsch → Projectivization ℂ (Fin 6 → ℂ),
      IsAmbientComparison b g → ∀ x, g x = (ψ x).1) ∧
    (∀ k, IsIso (pull k)) ∧
    ∃ (φ : Xsch ≅ Hsch) (η : T ≃ₜ ComplexPoint Hsch),
      φ.hom.left ≫ ι.left = iX ∧
      (∀ x, (η (ψ x)).left = x.left ≫ φ.hom.left) ∧
      Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX) ∧
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH = cX ∧
      (let g := TopCat.ofHom ⟨η, η.continuous⟩
       let cT := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
         (M := ModuleCat.of ℂ ℂ) g 2).hom cH
       (pull 2).hom cX = cT ∧
       cT = -coeff ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
         (M := ModuleCat.of ℚ ℚ) g 2).hom hH)) ∧
      (letI : ChartedSpace (Fin 4 → ℂ) T := η.symm.chartedSpace
       haveI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T := by
         apply η.symm.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
           (hg := η.symm.surjective.hasRightInverse.choose_spec)
         intro z w hzw
         exact ⟨id, contMDiffAt_id, η.symm.injective hzw, Filter.EventuallyEq.rfl⟩
       haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ T :=
         IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
           (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω T)
       ∀ p q : ℕ, Submodule.map (pull (p + q)).hom
         ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q) =
           (deRhamClass (E := Fin 4 → ℂ) T).2 p q) := by
  intro Xsch Hsch ι iX O1 LX LH cX cH hH X T fInv pull unlift coeff
  refine ⟨?_, ?_, ?_⟩
  · haveI : SmoothOfRelativeDimension 4 Xsch.hom :=
      universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    have hB := (smooth_pullback_snd_iff_fiber_of_section
      «def.parameter_space_of_cubics.universal_hypersurface».hom
      «def.parameter_space_of_cubics.projective_space_of_forms».hom b hb.1).mp
        (SmoothOfRelativeDimension.smooth 4 Xsch.hom)
    obtain ⟨_, -, -, -, -, hu, -⟩ :=
      universalCubicFiber_biholomorph_complexPoints F hF hhom hsmooth b hb hB
    exact fun g hg x => (hu g hg x).trans (hu _ hψ x).symm
  · intro k
    let f : X ⟶ T := TopCat.ofHom ⟨ψ, ψ.continuous⟩
    let back := TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) f k
    haveI : IsIso back :=
      (universalCubicFiber_cohomology_pullback F hF hhom hsmooth b hb ψ hψ).2.1.1 k
    have hf : fInv ≫ f = 𝟙 T := TopCat.hom_ext (ContinuousMap.ext fun x => ψ.apply_symm_apply x)
    have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) fInv f k
    rw [hf, TopCat.singularCohomologyMap_id] at hcomp
    have hinv : back ≫ pull k = 𝟙 _ := hcomp.symm
    rw [IsIso.eq_inv_of_hom_inv_id hinv]
    infer_instance
  · haveI : IsClosedImmersion ι.left :=
      («def.cubic_fourfold.fiber_identification» F hF hhom).elim fun _ h => h.1
    have hι : ι.left = cubicHypersurfaceInclusion F hF hhom :=
      Over.homMk_left (U := Hsch) (V := (standardProjectiveO1 5).1)
        (cubicHypersurfaceInclusion F hF hhom) (cubicHypersurfaceInclusion_comp_structure F hF hhom)
    obtain ⟨φ, η, hφ, hη, hideal, hL, hc, ht, hh⟩ :=
      universalCubicFiber_hyperplane_chern_class F hF hhom hsmooth b hb ψ hψ ι hι
    refine ⟨φ, η, hφ, hη, hL, hc, ⟨ht, hh⟩, ?_⟩
    -- Identify the coordinate charts in the Hodge comparison with those of this same η:
    -- η agrees pointwise with the coordinate homeomorphism used in `hodge_pieces`.
    have pieces := universalCubicFiber_hodge_pieces F hF hhom hsmooth b hb ψ hψ
    refine fun p q => (pieces p q).trans ?_
    let hηbij := cubicCoordinateBijection F hF hhom
    let hcY := cubicCoordinateContinuity F hF hhom hηbij.choose hηbij.choose_spec
    let eY : cubicFourfoldComplexPoints F hF hhom ≃ₜ
        ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 :=
      { toEquiv := hηbij.choose, continuous_toFun := hcY.1, continuous_invFun := hcY.2 }
    have hηe : η = eY := by
      apply Homeomorph.ext
      intro p
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
        MvPolynomial.gradedAlgebra
      letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
        MvPolynomial.gradedAlgebra
      have hfX : ∀ j : Fin 6, MvPolynomial.X j ∈
          MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
        fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ j)
      have hfXℤ : ∀ j : Fin 6, MvPolynomial.X j ∈
          MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 1 :=
        fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)
      let v : Fin 6 → ℂ := p.1.rep
      have hv : v ≠ 0 := p.1.rep_ne_zero
      have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
      obtain ⟨i, hi⟩ : ∃ i : Fin 6, v i ≠ 0 := by
        by_contra h
        apply hv
        funext j
        exact not_ne_iff.mp (not_exists.mp h j)
      have hu : IsUnit (MvPolynomial.eval v (MvPolynomial.X i)) := by
        rw [MvPolynomial.eval_X]
        exact isUnit_iff_ne_zero.mpr hi
      -- The `ℂ`-point `(η p).left ≫ inclusion` lies in the `i`-th standard chart.
      have hmem : ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
            (IsLocalRing.closedPoint ℂ) ∈
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i) := by
        rw [Proj.mem_basicOpen]
        have h := hideal p v hv hp 1 (MvPolynomial.X i) (hfX i)
        simp only [MvPolynomial.eval_X] at h
        exact fun hmem => hi (h.mp hmem)
      haveI : IsOpenImmersion (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (MvPolynomial.X i) (hfX i) one_pos) :=
        Proj.instIsOpenImmersionAwayι _ _ (hfX i) one_pos
      have hRange : Set.range ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom) ⊆
          Set.range (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.X i) (hfX i) one_pos) := by
        change Set.range ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom) ⊆
          (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.X i) (hfX i) one_pos).opensRange
        rw [Proj.opensRange_awayι]
        rintro _ ⟨z, rfl⟩
        obtain rfl : z = IsLocalRing.closedPoint ℂ := by
          apply PrimeSpectrum.ext
          have h1 : z.asIdeal = ⊥ := by
            rcases eq_bot_or_eq_top z.asIdeal with h | h
            · exact h
            · exact absurd h z.isPrime.ne_top
          have h2 : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := by
            rcases eq_bot_or_eq_top (IsLocalRing.closedPoint ℂ).asIdeal with h | h
            · exact h
            · exact absurd h (IsLocalRing.closedPoint ℂ).isPrime.ne_top
          rw [h1, h2]
        exact hmem
      let l := IsOpenImmersion.lift (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (MvPolynomial.X i) (hfX i) one_pos)
        ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom) hRange
      have hl : l ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.X i) (hfX i) one_pos =
          ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom) :=
        IsOpenImmersion.lift_fac _ _ _
      let θ := (Spec.preimage l).hom
      have hover : l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X i)))) = 𝟙 _ := by
        rw [← Proj.awayι_toSpecCoeff _ (hfX i) one_pos, ← Category.assoc, hl]
        calc ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom) ≫
              Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            = (η p).left ≫ (cubicHypersurfaceInclusion F hF hhom ≫
                (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom) :=
              Category.assoc _ _ _
          _ = (η p).left ≫ Hsch.hom := by
                rw [cubicHypersurfaceInclusion_comp_structure]
          _ = 𝟙 _ := Over.w (η p)
      have hθalg : ∀ c : ℂ, θ (algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X i)) c) = c := by
        intro c
        have h := congrArg Spec.preimage hover
        simp only [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
        have hc := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c
        simpa using hc
      -- Chart coordinates of the lift are the ratios `v j / v i`, by the ideal clause.
      have hcoord : ∀ j : Fin 6, θ (HomogeneousLocalization.Away.mk
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 (MvPolynomial.X j) (hfX j)) =
          v j / v i := by
        intro j
        set c := θ (HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 (MvPolynomial.X j) (hfX j)) with hc_def
        let s : MvPolynomial (Fin 6) ℂ := MvPolynomial.X j - MvPolynomial.C c * MvPolynomial.X i
        have hs1 : s ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := by
          exact (MvPolynomial.mem_homogeneousSubmodule 1 _).2 <| by
            dsimp only [s]
            exact (MvPolynomial.isHomogeneous_X ℂ j).sub
              (MvPolynomial.isHomogeneous_C_mul_X c i)
        have hmkθ : θ (HomogeneousLocalization.Away.mk
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1) = 0 := by
          let F := HomogeneousLocalization.Away.mkLinearMap
            (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
          have hFj : F ⟨MvPolynomial.X j, hfX j⟩ = HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 (MvPolynomial.X j) (hfX j) :=
            HomogeneousLocalization.Away.mkLinearMap_apply (hfX i) 1 ⟨MvPolynomial.X j, hfX j⟩
          have hFi : F ⟨MvPolynomial.X i, hfX i⟩ = 1 :=
            (HomogeneousLocalization.Away.mkLinearMap_apply (hfX i) 1
              ⟨MvPolynomial.X i, hfX i⟩).trans
              (HomogeneousLocalization.Away.mk_self (𝒜 :=
                MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) (hfX i))
          have hFC : F ⟨MvPolynomial.C c * MvPolynomial.X i, by
                have h1 : MvPolynomial.C c * MvPolynomial.X i ∈
                    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1) :=
                  (MvPolynomial.mem_homogeneousSubmodule _ _).2
                    (MvPolynomial.isHomogeneous_C_mul_X c i)
                exact h1⟩ =
              algebraMap ℂ (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)) c := by
            have hsub : (⟨MvPolynomial.C c * MvPolynomial.X i, by
                  have h1 : MvPolynomial.C c * MvPolynomial.X i ∈
                      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1) :=
                    (MvPolynomial.mem_homogeneousSubmodule _ _).2
                      (MvPolynomial.isHomogeneous_C_mul_X c i)
                  exact h1⟩ :
                MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1)) =
                c • ⟨MvPolynomial.X i, hfX i⟩ := by
              apply Subtype.ext
              show MvPolynomial.C c * MvPolynomial.X i = c • MvPolynomial.X i
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_apply,
                Algebra.algebraMap_self, RingHom.id_apply]
            rw [hsub, map_smul, hFi]
            exact (Algebra.algebraMap_eq_smul_one c).symm
          have hmks : HomogeneousLocalization.Away.mk
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1 =
              HomogeneousLocalization.Away.mk
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 (MvPolynomial.X j) (hfX j) -
                algebraMap ℂ (HomogeneousLocalization.Away
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)) c := by
            have hsub : (⟨s, hs1⟩ : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1)) =
                ⟨MvPolynomial.X j, hfX j⟩ - ⟨MvPolynomial.C c * MvPolynomial.X i, by
                  have h1 : MvPolynomial.C c * MvPolynomial.X i ∈
                      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1) :=
                    (MvPolynomial.mem_homogeneousSubmodule _ _).2
                      (MvPolynomial.isHomogeneous_C_mul_X c i)
                  exact h1⟩ := Subtype.ext rfl
            have hFs : F ⟨s, hs1⟩ = HomogeneousLocalization.Away.mk
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1 :=
              HomogeneousLocalization.Away.mkLinearMap_apply (hfX i) 1 ⟨s, hs1⟩
            rw [← hFs, hsub, map_sub, hFj, hFC]
          rw [hmks, map_sub, hθalg, sub_self]
        have hyq : (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X i) (hfX i) one_pos).base
              (l.base (IsLocalRing.closedPoint ℂ)) =
            ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ) := by
          change ((l ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.X i) (hfX i) one_pos).base (IsLocalRing.closedPoint ℂ)) = _
          rw [hl]
        have hiff_not : s ∉ (((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
            HomogeneousLocalization.Away.isLocalizationElem (hfX i) hs1 ∉
              (l.base (IsLocalRing.closedPoint ℂ)).asIdeal := by
          have hpre := Proj.awayι_preimage_basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) one_pos hs1 one_pos
          have hmem3 : ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
                (IsLocalRing.closedPoint ℂ) ∈
              Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) s ↔
              l.base (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen
                (HomogeneousLocalization.Away.isLocalizationElem (hfX i) hs1) := by
            rw [← hyq, ← hpre]
            exact Iff.rfl
          rw [Proj.mem_basicOpen] at hmem3
          exact hmem3.trans (PrimeSpectrum.mem_basicOpen _ _)
        have hiff : s ∈ (((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
            HomogeneousLocalization.Away.isLocalizationElem (hfX i) hs1 ∈
              (l.base (IsLocalRing.closedPoint ℂ)).asIdeal :=
          not_iff_not.mp hiff_not
        have hloc_eq : HomogeneousLocalization.Away.isLocalizationElem (hfX i) hs1 =
            HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1 := by
          ext
          simp [HomogeneousLocalization.Away.isLocalizationElem]
        have hbase_eq : l.base (IsLocalRing.closedPoint ℂ) =
            PrimeSpectrum.comap θ (IsLocalRing.closedPoint ℂ) := by
          rw [← Spec.map_preimage l]
          rfl
        have hcomap : HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1 ∈
              (l.base (IsLocalRing.closedPoint ℂ)).asIdeal ↔ θ (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1) = 0 := by
          rw [hbase_eq, PrimeSpectrum.comap_asIdeal]
          change HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1 s hs1 ∈
              Ideal.comap θ (IsLocalRing.maximalIdeal ℂ) ↔ _
          rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
            isUnit_iff_ne_zero, not_not]
        have hs_mem : s ∈ (((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal :=
          hiff.mpr (hloc_eq ▸ hcomap.mpr hmkθ)
        have hev : MvPolynomial.eval v s = 0 :=
          (hideal p v hv hp 1 s hs1).mp hs_mem
        have hcev : v j - c * v i = 0 := by
          simpa [s, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using hev
        rw [hc_def, eq_div_iff hi]
        exact (sub_eq_zero.mp hcev).symm
      -- Degree-zero values of the lift.
      have hbase : ∀ a : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0,
          θ (HomogeneousLocalization.fromZeroRingHom
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (Submonoid.powers (MvPolynomial.X i)) a) =
            Stacks.ProjPoint.awayEval (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.eval v) (MvPolynomial.X i) hu
              (HomogeneousLocalization.fromZeroRingHom
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (Submonoid.powers (MvPolynomial.X i)) a) := by
        intro a
        rw [Stacks.ProjPoint.awayEval_fromZeroRingHom _ _ _ (hfX i) hu a]
        obtain ⟨c, rfl⟩ : ∃ c : ℂ, a = ⟨MvPolynomial.C c,
            (MvPolynomial.mem_homogeneousSubmodule 0 _).2
              (MvPolynomial.isHomogeneous_C (Fin 6) c)⟩ :=
          ⟨ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ a, Subtype.ext
            (congrArg Subtype.val
              ((ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm_apply_apply a)).symm⟩
        have hmkC : HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 0 (MvPolynomial.C c)
              (by simpa using (MvPolynomial.isHomogeneous_C (Fin 6) c)) =
            algebraMap ℂ (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)) c := by
          simpa using HomogeneousLocalization.Away.mk_zero_eq_algebraMap (hfX i) (R := ℂ) c
        have hmk0 : HomogeneousLocalization.fromZeroRingHom
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (Submonoid.powers (MvPolynomial.X i))
              ⟨MvPolynomial.C c, (MvPolynomial.mem_homogeneousSubmodule 0 _).2
                (MvPolynomial.isHomogeneous_C (Fin 6) c)⟩ =
            HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (hfX i) 0 (MvPolynomial.C c)
              (by simpa using (MvPolynomial.isHomogeneous_C (Fin 6) c)) := by
          rw [hmkC, HomogeneousLocalization.algebraMap_eq_comp]
          simp only [RingHom.comp_apply]
          have harg : (⟨MvPolynomial.C c, (MvPolynomial.mem_homogeneousSubmodule 0 _).2
                (MvPolynomial.isHomogeneous_C (Fin 6) c)⟩ :
              MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) =
              algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) c := by
            apply Subtype.ext
            simp
          rw [harg]
        rw [hmk0, hmkC, hθalg]
        simp
      -- A ring map out of the chart is determined by degree-zero values and chart ratios.
      have hadjoin : Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0)
          (Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ)) = ⊤ := by
        apply top_unique
        intro p hp
        clear hp
        induction p using MvPolynomial.induction_on with
        | C a =>
          have hmem := (Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0)
            (Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ))).algebraMap_mem
            ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C (Fin 6) a⟩
          simpa using hmem
        | add p q hp hq => exact add_mem hp hq
        | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
      have hgen : ∀ (ai : Fin 6 → ℕ) (a : ℕ) (hai : ∑ j, ai j = a),
          HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (hfX i) a (∏ j, MvPolynomial.X j ^ ai j)
              (by
                convert SetLike.prod_pow_mem_graded
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (fun _ ↦ (1 : ℕ))
                  (fun j ↦ MvPolynomial.X j) ai (F := Finset.univ)
                  (fun j _ ↦ hfX j) using 1
                simp [hai]) =
            ∏ j, HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
              (MvPolynomial.X j) (hfX j) ^ ai j := by
        intro ai a hai
        rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
          show (∏ j, HomogeneousLocalization.Away.mk
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
                (MvPolynomial.X j) (hfX j) ^ ai j).val =
              ∏ j, (HomogeneousLocalization.Away.mk
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
                (MvPolynomial.X j) (hfX j)).val ^ ai j by
            induction (Finset.univ : Finset (Fin 6)) using Finset.induction with
            | empty => exact HomogeneousLocalization.val_one
            | @insert j s hjs ih =>
                rw [Finset.prod_insert hjs, Finset.prod_insert hjs,
                  HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]]
        simp only [HomogeneousLocalization.Away.val_mk]
        simp_rw [Localization.mk_pow]
        rw [Localization.mk_prod (Finset.univ : Finset (Fin 6))]
        apply Localization.mk_eq_mk_iff.mpr
        rw [Localization.r_iff_exists]
        simp [Finset.prod_pow_eq_pow_sum, hai]
      have hExt : ∀ φ ψ : HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i) →+* ℂ,
          (∀ a : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0,
            φ (HomogeneousLocalization.fromZeroRingHom
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (Submonoid.powers (MvPolynomial.X i)) a) =
              ψ (HomogeneousLocalization.fromZeroRingHom
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (Submonoid.powers (MvPolynomial.X i)) a)) →
          (∀ j : Fin 6, φ (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
              (MvPolynomial.X j) (hfX j)) =
            ψ (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
              (MvPolynomial.X j) (hfX j))) →
          φ = ψ := by
        intro φ ψ hbase' hcoord'
        letI : Algebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) ℂ :=
          (φ.comp (HomogeneousLocalization.fromZeroRingHom
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (Submonoid.powers (MvPolynomial.X i)))).toAlgebra
        let φa : HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i) →ₐ[
              MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0] ℂ :=
          { φ with commutes' := fun _ ↦ rfl }
        let ψa : HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i) →ₐ[
              MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0] ℂ :=
          { ψ with commutes' := fun r ↦ (hbase' r).symm }
        change φa.toRingHom = ψa.toRingHom
        apply congrArg AlgHom.toRingHom
        apply AlgHom.ext_of_adjoin_eq_top
          (HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top (hfX i) (Fin 6)
            (fun j ↦ MvPolynomial.X j) hadjoin (fun _ ↦ 1) (fun j ↦ hfX j))
        rintro z ⟨a, ai, hai, hai_le, rfl⟩
        have hai' : ∑ j, ai j = a := by simpa using hai
        rw [hgen ai a hai']
        simp only [map_prod]
        apply Finset.prod_congr rfl
        intro j _
        change φ (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
              (MvPolynomial.X j) (hfX j) ^ ai j) =
            ψ (HomogeneousLocalization.Away.mk
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (hfX i) 1
              (MvPolynomial.X j) (hfX j) ^ ai j)
        rw [φ.map_pow, ψ.map_pow, hcoord']
      have hθ : θ = Stacks.ProjPoint.awayEval (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (MvPolynomial.eval v) (MvPolynomial.X i) hu := by
        apply hExt
        · exact hbase
        · intro j
          rw [hcoord j, Stacks.ProjPoint.awayEval_mk]
          simp [MvPolynomial.eval_X, IsUnit.unit_spec, div_eq_mul_inv, inv_pow]
      have hA : (η p).left ≫ cubicHypersurfaceInclusion F hF hhom =
          Stacks.ProjPoint.point (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.eval v) (MvPolynomial.X i) (hfX i) one_pos hu := by
        unfold Stacks.ProjPoint.point
        rw [← hθ, ← hl, ← Spec.map_preimage l]
        congr 2
      -- Transfer to the integral model.
      have hB : (η p).left ≫ cubicHypersurfaceInclusion F hF hhom ≫
            @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
              (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
          ComplexProjectiveSpace.chartIntegralProj v hv := by
        letI : Algebra (ULift.{0, 0} ℤ) ℂ :=
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
        have hu' : IsUnit ((MvPolynomial.eval v)
            (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ (MvPolynomial.X i))) := by
          rw [Proj.gradedMap_X, MvPolynomial.eval_X]
          exact isUnit_iff_ne_zero.mpr hi
        have huℤ : IsUnit (ComplexProjectiveSpace.coordinateEvaluationHom v
            (MvPolynomial.X i)) := by
          rw [ComplexProjectiveSpace.coordinateEvaluationHom_X]
          exact isUnit_iff_ne_zero.mpr hi
        have hφeq : (MvPolynomial.eval v).comp
              (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ).toRingHom =
            ComplexProjectiveSpace.coordinateEvaluationHom v := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp [Proj.gradedMap_apply, ComplexProjectiveSpace.coordinateEvaluationHom,
              ComplexProjectiveSpace.coordinateGlobalSectionsHom, RingHom.algebraMap_toAlgebra]
          · intro j
            simp [Proj.gradedMap_apply, ComplexProjectiveSpace.coordinateEvaluationHom]
        have haway : Stacks.ProjPoint.awayEval (ComplexProjectiveSpace.UniversalGrading 5)
              (ComplexProjectiveSpace.coordinateEvaluationHom v) (MvPolynomial.X i) huℤ =
            ComplexProjectiveSpace.awayCoordinateEvaluation v i hi := by
          ext z
          obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
            (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i) z
          calc (Stacks.ProjPoint.awayEval (ComplexProjectiveSpace.UniversalGrading 5)
                (ComplexProjectiveSpace.coordinateEvaluationHom v) (MvPolynomial.X i) huℤ)
                (HomogeneousLocalization.Away.mk (ComplexProjectiveSpace.UniversalGrading 5)
                  (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i) n a ha)
              = (ComplexProjectiveSpace.coordinateEvaluationHom v) a * ↑(huℤ.unit⁻¹ ^ n) :=
                Stacks.ProjPoint.awayEval_mk _ _ _ _ _ _ _
            _ = (ComplexProjectiveSpace.coordinateEvaluationHom v) a * (v i)⁻¹ ^ n := by
                congr 1
                simp [IsUnit.unit_spec, ComplexProjectiveSpace.coordinateEvaluationHom_X, inv_pow]
            _ = (ComplexProjectiveSpace.awayCoordinateEvaluation v i hi)
                (HomogeneousLocalization.Away.mk (ComplexProjectiveSpace.UniversalGrading 5)
                  (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i) n a ha) :=
                (ComplexProjectiveSpace.awayCoordinateEvaluation_mk v i hi n a
                  (by simpa using ha)).symm
        have hptℤ : Stacks.ProjPoint.point
              (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
              ((MvPolynomial.eval v).comp (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ).toRingHom)
              (MvPolynomial.X i) (hfXℤ i) one_pos hu' =
            ComplexProjectiveSpace.chartIntegralProjAt v i hi := by
          rw [Stacks.ProjPoint.point_congr_ringHom
            (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) hφeq
            (MvPolynomial.X i) (hfXℤ i) one_pos hu' huℤ]
          show Stacks.ProjPoint.point (ComplexProjectiveSpace.UniversalGrading 5)
              (ComplexProjectiveSpace.coordinateEvaluationHom v) (MvPolynomial.X i)
              (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i) one_pos huℤ = _
          unfold Stacks.ProjPoint.point ComplexProjectiveSpace.chartIntegralProjAt
          rw [haway]
        have hpt_congr : Stacks.ProjPoint.point
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.eval v)
              (MvPolynomial.X i) (hfX i) one_pos hu =
            Stacks.ProjPoint.point (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.eval v)
              (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ (MvPolynomial.X i))
              (by rw [Proj.gradedMap_X]; exact hfX i) one_pos hu' :=
          Stacks.ProjPoint.point_congr _ _
            (Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ i).symm _ _ _ _ _
        calc (η p).left ≫ cubicHypersurfaceInclusion F hF hhom ≫
              @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
                (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
            = Stacks.ProjPoint.point (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (MvPolynomial.eval v) (MvPolynomial.X i) (hfX i) one_pos hu ≫
                @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
                  (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) := by
                rw [← Category.assoc, hA]
          _ = Stacks.ProjPoint.point
                (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
                ((MvPolynomial.eval v).comp (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ).toRingHom)
                (MvPolynomial.X i) (hfXℤ i) one_pos hu' := by
                rw [hpt_congr]
                exact Stacks.ProjPoint.point_comp_map _ _ _ _ _ _ _ _
          _ = ComplexProjectiveSpace.chartIntegralProjAt v i hi := hptℤ
          _ = ComplexProjectiveSpace.chartIntegralProj v hv :=
                (ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt
                  v hv i hi).symm
      apply (cubicCoordinateChartInjective F hF hhom).2
      show (η p).left ≫ cubicHypersurfaceInclusion F hF hhom ≫
            @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
              (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
          (eY p).left ≫ cubicHypersurfaceInclusion F hF hhom ≫
            @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
              (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
      rw [hB]
      exact (hηbij.choose_spec p v hv hp).symm
    subst hηe
    rfl

end HodgeAtoms
