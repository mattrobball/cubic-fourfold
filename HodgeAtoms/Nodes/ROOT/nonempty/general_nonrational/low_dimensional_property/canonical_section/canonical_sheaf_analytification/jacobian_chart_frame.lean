module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts
public import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame_public.chartFrame
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Finsupp.Interval
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- In a Jacobian chart of a smooth complex algebraic variety, the algebraic coordinate
-differentials and their holomorphic analytifications give frames of the respective
-cotangent sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.jacobian_chart_frame"]
theorem jacobianChartFrame
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom] :
    ∀ y : ComplexPoint Y,
      ∃ U : Y.left.Opens, IsAffineOpen U ∧
        ∃ hy : y ∈ Point.overOpen U,
          ∃ f : Fin m → Γ(Y.left, U),
            letI : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
            ∃ b : Module.Basis (Fin m) Γ(Y.left, U)
              (KaehlerDifferential ℂ Γ(Y.left, U)),
              (∀ i, b i = KaehlerDifferential.D ℂ Γ(Y.left, U) (f i)) ∧
            ∃ c : OpenPartialHomeomorph (ComplexPoint Y) (Fin m → ℂ),
              y ∈ c.source ∧ c.source ⊆ Point.overOpen U ∧
              c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) ∧
              (∀ z ∈ c.source, c z = fun i => Point.evaluate U (f i) z) ∧
              letI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
              letI : SecondCountableTopology (ComplexPoint Y) :=
                generalAnalyticLineBundle_finite_type_second_countable Y
              ∀ V : Opens (ComplexPoint Y), (V : Set (ComplexPoint Y)) ⊆ c.source →
                letI : FiniteDimensional ℂ
                    ((Fin m → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
                  finiteDimensionalContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin 1)
                let Z := (holomorphicExteriorCotangentBundle m 1
                  (E := Fin m → ℂ) (by simp) (ComplexPoint Y)).1
                letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin m → ℂ)) ω :=
                  ⟨(holomorphicExteriorCotangentBundle m 1
                    (E := Fin m → ℂ) (by simp) (ComplexPoint Y)).2.1⟩
                let R := ((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
                  (forget₂ CommRingCat RingCat)).obj
                  (TauCeti.holomorphicStructureSheaf
                    𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj (op V)
                let M := (holomorphicFormSheaf m 1 (ComplexPoint Y)).val.obj (op V)
                ∃ B : Module.Basis (Set.powersetCard (Fin m) 1) R M,
                  (∀ I : Set.powersetCard (Fin m) 1,
                    ∀ z : V, ∀ v : Fin 1 → (Fin m → ℂ),
                      (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
                        (TauCeti.holomorphicSectionSheaf.toFun
                          𝓘(ℂ, Fin m → ℂ)
                          (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (B I) z)) v =
                        Matrix.det (Matrix.of fun k l : Fin 1 =>
                          (show Fin m → ℂ from
                            mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ)
                              c z.val (v l))
                            ((I : Finset (Fin m)).orderEmbOfFin
                              (Set.powersetCard.card_eq I) k))) ∧
                  (∀ (I : Set.powersetCard (Fin m) 1) (i : Fin m),
                    (I : Finset (Fin m)) = {i} →
                    ∀ z : V, ∀ v : Fin 1 → (Fin m → ℂ),
                      (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
                        (TauCeti.holomorphicSectionSheaf.toFun
                          𝓘(ℂ, Fin m → ℂ)
                          (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (B I) z)) v =
                        (show ℂ from
                          mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
                            (Point.evaluate U (f i)) z.val (v 0))) := by
  intro y
  let D := ComplexPoint.localEtaleCoordinates Y m y
  let U : Y.left.Opens := D.neighborhood
  have hU : IsAffineOpen U := D.isAffine
  have hy : y ∈ Point.overOpen U := ComplexPoint.mem_localEtaleCoordinates Y m y
  let : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
  let f : Fin m → Γ(Y.left, U) := fun i => D.coordinateAlgHom.toRingHom (MvPolynomial.X i)
  let P := MvPolynomial (Fin m) ℂ
  let : Algebra P Γ(Y.left, U) := D.coordinateAlgHom.toRingHom.toAlgebra
  have hC' : D.coordinateAlgHom.toRingHom.comp MvPolynomial.C = algebraMap ℂ Γ(Y.left, U) :=
    D.coordinateAlgHom.comp_algebraMap
  have : IsScalarTower ℂ P Γ(Y.left, U) := IsScalarTower.of_algebraMap_eq' hC'.symm
  have : Algebra.FormallyEtale P Γ(Y.left, U) :=
    (RingHom.etale_algebraMap.mp D.etale).formallyEtale
  let b : Module.Basis (Fin m) Γ(Y.left, U) (KaehlerDifferential ℂ Γ(Y.left, U)) :=
    TauCeti.kaehlerBasisOfFormallyEtale ℂ P Γ(Y.left, U)
      (KaehlerDifferential.mvPolynomialBasis ℂ (Fin m))
  have hb : ∀ i, b i = KaehlerDifferential.D ℂ Γ(Y.left, U) (f i) := by
    intro i
    simp only [b, TauCeti.kaehlerBasisOfFormallyEtale_apply]
    dsimp only [P]
    rw [KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
    rfl
  have hC : CommRingCat.ofHom MvPolynomial.C ≫
      CommRingCat.ofHom D.coordinateAlgHom.toRingHom =
        (Scheme.ΓSpecIso ↧ℂ).inv ≫
          Y.hom.appLE ⊤ U (by simp) := by
    convert congrArg CommRingCat.ofHom D.coordinateAlgHom.comp_algebraMap using 1
    rfl
  have hcot := local_etale_coordinates_cotangent_basis Y m U hU
    y.underlying D.mem D.coordinateAlgHom.toRingHom D.etale hC
  obtain ⟨V₀, hyV₀, hV₀U, W₀, e, he, c, hc_src, hc_tgt, hce, _, hc_atlas, _, _⟩ :=
    (jacobian_manifold_charts Y m).2.2.2.1 U y hy f hcot
  have hyc : y ∈ c.source := by
    rw [hc_src]
    exact hyV₀
  have hcU : c.source ⊆ Point.overOpen U := by
    rw [hc_src]
    exact hV₀U
  have hceval : ∀ z ∈ c.source, c z = fun i => Point.evaluate U (f i) z := by
    intro z hz
    have hzV₀ : z ∈ V₀ := by
      rw [← SetLike.mem_coe, ← hc_src]
      exact hz
    rw [hce ⟨z, hzV₀⟩, he ⟨z, hzV₀⟩]
  refine ⟨U, hU, hy, f, b, hb, c, hyc, hcU, hc_atlas, hceval, ?_⟩
  let : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  let : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  intro V hV
  obtain ⟨B, hB_det, -⟩ := chartFrame m 1 (ComplexPoint Y) c hc_atlas V hV
  refine ⟨B, hB_det, ?_⟩
  intro I i hI z v
  rw [hB_det I z v]
  rw [Matrix.det_fin_one]
  dsimp only [Matrix.of_apply]
  have hord : ((I : Finset (Fin m)).orderEmbOfFin (Set.powersetCard.card_eq I) 0) = i := by
    have hmem : ((I : Finset (Fin m)).orderEmbOfFin (Set.powersetCard.card_eq I) 0) ∈
        ({i} : Finset (Fin m)) := by
      rw [← hI]
      exact (I : Finset (Fin m)).orderEmbOfFin_mem (Set.powersetCard.card_eq I) 0
    exact Finset.mem_singleton.mp hmem
  rw [hord]
  have hz_src : z.val ∈ c.source := hV z.property
  have hev : Point.evaluate U (f i) =ᶠ[nhds z.val]
      ((ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ) ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hz_src] with w hw
    change Point.evaluate U (f i) w = c w i
    rw [hceval w hw]
  have hmd_c : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) c z.val :=
    (contMDiffAt_of_mem_maximalAtlas hc_atlas hz_src).mdifferentiableAt (by simp)
  have hmd_proj : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
      (ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ) (c z.val)
      (ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ).hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
      ((ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ) ∘ c) z.val
      ((ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ).comp
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) c z.val)) :=
    hmd_proj.comp z.val hmd_c.hasMFDerivAt
  have hcomp' : HasMFDerivAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate U (f i)) z.val
      ((ContinuousLinearMap.proj (R := ℂ) i : (Fin m → ℂ) →L[ℂ] ℂ).comp
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) c z.val)) :=
    hcomp.congr_of_eventuallyEq hev
  rw [hcomp'.mfderiv]
  rfl

end HodgeAtoms
