module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.analytification.pullback_frame
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.analytification.pullback_relation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# The restricted Serre bundle `O_{P^5}(1)|_X` on a smooth cubic fourfold
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra





/-- `L_alg = i^* O(1)` is locally free of rank one: every point has an open neighbourhood on
which `L_alg` is isomorphic to the structure sheaf. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.locally_free_rank_one"]
theorem restrictedSerreBundle_locallyTrivial
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (_hsmooth :(«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (x : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left) :
    ∃ U : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.Opens,
      x ∈ U ∧ Nonempty ((Scheme.Modules.pullback U.ι).obj
        ((Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)) ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let i := cubicHypersurfaceInclusion F hF hhom
  let L : (Proj A).Modules := Proj.twistingSheaf A 1
  have hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) L := by
    exact restrictedSerreBundle_ambientTwist_isInvertible
  have hRestricted : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ((Scheme.Modules.pullback i).obj L) := by
    infer_instance
  obtain ⟨ι, W, hW, htriv⟩ :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).mp
      hRestricted
  obtain ⟨j, hxj⟩ : ∃ j : ι, x ∈ W j := by
    have hx : x ∈ ⋃ j, (W j : Set X) := by
      rw [hW.iSup_set_eq_univ]
      exact Set.mem_univ x
    simpa using hx
  refine ⟨W j, hxj, ?_⟩
  obtain ⟨e⟩ := htriv j
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app
    ((Scheme.Modules.pullback i).obj L)).symm ≪≫ e.symm⟩



open scoped ContDiff Manifold in
/-- The analytification of `L_alg`. Let `a : X(C) → X` send a complex point to its underlying
scheme point, let `𝒪` be the sheaf of holomorphic functions on the complex manifold `X(C)`, let
`φ : O_X → a_* 𝒪` be the evaluation morphism `s ↦ (z ↦ s(z))`, and let
`L_alg^an = 𝒪 ⊗_{a⁻¹O_X} a⁻¹ L_alg` be the pullback of `L_alg` along `(a, φ)`. Let
`W_j = a⁻¹(X ∩ D₊(x_j))` and let `g_{jk} = x_j / x_k`, a regular function on `X ∩ D₊(x_k)`.
Then the evaluated functions `g_{jk}` are the transition functions of a holomorphic line bundle
`Z` on `X(C)` trivialized over the `W_j` (the cocycle of the dual of the tautological line
bundle, restricted to `X(C)`), and `L_alg^an` is its sheaf of holomorphic sections: it has frames
`e_j` over `W_j`, each freely generating `L_alg^an` over every open of `W_j`, with
`e_j = g_{jk} e_k` on `W_j ∩ W_k`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.analytification"]
theorem restrictedSerreBundle_analytification
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let a : TopCat.of (ComplexPoint X) ⟶ (X.left : TopCat) :=
      TopCat.ofHom (X := ComplexPoint X) (Y := X.left)
        { toFun := fun z => z.underlying
          continuous_toFun := ComplexPoint.continuous_underlying_to_zariski X }
    haveI : (Opens.map a).IsContinuous (Opens.grothendieckTopology (X.left : TopCat))
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
      Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map a)
        (coverPreserving_opens_map a)
    let 𝒪 := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
      (ComplexPoint.holomorphicFunctionSheaf X 4)
    ∃ φ : X.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology (X.left : TopCat))
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj 𝒪,
      (∀ (U : X.left.Opens) (s : Γ(X.left, U)) (z : (Opens.map a).obj U),
        (@id C^ω⟮𝓘(ℂ, Fin 4 → ℂ), (Opens.map a).obj U; ℂ⟯
          (φ.hom.app (Opposite.op U) s)) z = Point.evaluate U s z.1) ∧
    haveI : (PresheafOfModules.pushforward.{0} φ.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top
          (φ.hom : X.left.ringCatSheaf.obj ⟶ (Opens.map a).op ⋙ 𝒪.obj))
    haveI : (SheafOfModules.pushforward.{0} φ).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{0} φ).isRightAdjoint
    let Lan : SheafOfModules.{0} 𝒪 :=
      (SheafOfModules.pullback.{0} φ).obj
        ((Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1))
    let i := cubicHypersurfaceInclusion F hF hhom
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    have hx : ∀ j : Fin 6, MvPolynomial.X j ∈ 𝒜 1 := fun j =>
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
    let D : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let W : Fin 6 → Opens (TopCat.of (ComplexPoint X)) := fun j => (Opens.map a).obj (D j)
    let g : ∀ j k : Fin 6, Γ(X.left, D k) := fun j k =>
      i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k)
        (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 (MvPolynomial.X j)
          (by simpa using hx j)))
    ∃ Z : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6),
      (∀ j, Z.baseSet j = (W j : Set (ComplexPoint X))) ∧
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ W j → z ∈ W k →
        Z.coordChange j k z = Point.evaluate (D k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) ∧
      Z.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω ∧
      ∃ e : ∀ j, Lan.val.obj (Opposite.op (W j)),
        (∀ (j : Fin 6) (V : Opens (TopCat.of (ComplexPoint X))) (hV : V ≤ W j),
          Function.Bijective (fun f : 𝒪.obj.obj (Opposite.op V) =>
            f • Lan.val.map (homOfLE hV).op (e j))) ∧
        (∀ j k : Fin 6, Lan.val.map (homOfLE inf_le_left : W j ⊓ W k ⟶ W j).op (e j) =
          𝒪.obj.map (homOfLE inf_le_right : W j ⊓ W k ⟶ W k).op
              (φ.hom.app (Opposite.op (D k)) (g j k)) •
            Lan.val.map (homOfLE inf_le_right : W j ⊓ W k ⟶ W k).op (e k)) := by
  letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let a : TopCat.of (ComplexPoint X) ⟶ (X.left : TopCat) :=
    TopCat.ofHom (X := ComplexPoint X) (Y := X.left)
      { toFun := fun z => z.underlying
        continuous_toFun := ComplexPoint.continuous_underlying_to_zariski X }
  haveI : (Opens.map a).IsContinuous (Opens.grothendieckTopology (X.left : TopCat))
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map a)
      (coverPreserving_opens_map a)
  let 𝒪 := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
    (ComplexPoint.holomorphicFunctionSheaf X 4)
  -- (1) Pointwise evaluation `φ : 𝒪_X → a_* 𝒪`.
  have hφ : ∃ φ : X.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology (X.left : TopCat))
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj 𝒪,
    (∀ (U : X.left.Opens) (s : Γ(X.left, U)) (z : (Opens.map a).obj U),
      (@id C^ω⟮𝓘(ℂ, Fin 4 → ℂ), (Opens.map a).obj U; ℂ⟯
        (φ.hom.app (Opposite.op U) s)) z = Point.evaluate U s z.1) := by
    -- A regular function is holomorphic in the algebraic charts, so evaluation is a
    -- morphism into the holomorphic structure sheaf.
    have heval (U : X.left.Opens) (s : Γ(X.left, U)) :
        ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
          (fun z : (Opens.map a).obj U => Point.evaluate U s z.1) := by
      intro z
      apply contMDiffAt_subtype_iff.mpr
      rw [contMDiffAt_iff_source]
      have hzsource := ComplexPoint.mem_localChart_source X 4 z.1
      have haEval := ComplexPoint.analyticAt_localChart_symm_evaluate X 4 z.1
        ((ComplexPoint.localChart X 4 z.1).map_source hzsource) U s
        (by
          rw [OpenPartialHomeomorph.left_inv _ hzsource]
          exact z.2)
      have hm : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
          (fun v => Point.evaluate U s ((ComplexPoint.localChart X 4 z.1).symm v))
          (ComplexPoint.localChart X 4 z.1 z.1) := haEval.contDiffAt.contMDiffAt
      have hchart : extChartAt 𝓘(ℂ, Fin 4 → ℂ) z.1 =
          (ComplexPoint.localChart X 4 z.1).toPartialEquiv := by
        simp only [extChartAt, OpenPartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
        rfl
      rw [hchart]
      exact hm.contMDiffWithinAt
    -- The quotient grading is local to `cubic_hypersurface`; restore it so sections of
    -- `O_X` have their `CommRing` instance.
    let 𝒜0 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    have hI : Ideal.IsHomogeneous 𝒜0 (Ideal.span {F}) := by
      apply Ideal.homogeneous_span 𝒜0 {F}
      intro x hx
      rcases hx with rfl
      exact ⟨3, hhom⟩
    letI : GradedRing (TauCeti.GradedAlgebra.quotientPiece 𝒜0 (Ideal.span {F})) :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜0 (Ideal.span {F}) hI
    let φ_presheaf : X.left.presheaf ⟶
        (TopCat.Presheaf.pushforward CommRingCat a).obj
          (ComplexPoint.holomorphicFunctionSheaf X 4).obj :=
      { app := fun U =>
          letI _sectionRing :=
            ProjectiveSpectrum.StructureSheaf.commRingStructureSheafInTypeObj
              (𝒜 := TauCeti.GradedAlgebra.quotientPiece 𝒜0 (Ideal.span {F})) (U := U)
          CommRingCat.ofHom
          { toFun := fun s => ⟨fun z => Point.evaluate U.unop s z.1, heval U.unop s⟩
            map_one' := by
              apply ContMDiffMap.ext
              intro z
              change Point.evaluate U.unop 1 z.1 = 1
              rw [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
              exact map_one (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom
            map_mul' := by
              intro s t
              apply ContMDiffMap.ext
              intro z
              show Point.evaluate U.unop (s * t) z.1 =
                Point.evaluate U.unop s z.1 * Point.evaluate U.unop t z.1
              exact
                ((Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ (s * t)).symm).trans
                  ((map_mul (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom s t).trans
                    (congrArg₂ (· * ·)
                      (Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ s)
                      (Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ t)))
            map_zero' := by
              apply ContMDiffMap.ext
              intro z
              change Point.evaluate U.unop 0 z.1 = 0
              rw [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
              exact map_zero (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom
            map_add' := by
              intro s t
              apply ContMDiffMap.ext
              intro z
              show Point.evaluate U.unop (s + t) z.1 =
                Point.evaluate U.unop s z.1 + Point.evaluate U.unop t z.1
              exact
                ((Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ (s + t)).symm).trans
                  ((map_add (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom s t).trans
                    (congrArg₂ (· + ·)
                      (Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ s)
                      (Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩ t))) }
        naturality := by
          intro U V h
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro s
          apply ContMDiffMap.ext
          intro z
          exact (Point.evaluate_res (CategoryTheory.leOfHom h.unop) s z.1 z.2).symm }
    let φ_comm : X.left.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat a).obj
          (ComplexPoint.holomorphicFunctionSheaf X 4) :=
      ⟨φ_presheaf⟩
    let φ : X.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology (X.left : TopCat))
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj 𝒪 :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm
    refine ⟨φ, ?_⟩
    intro U s z
    rfl
  obtain ⟨φ, hφeval⟩ := hφ
  haveI : (PresheafOfModules.pushforward.{0} φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top
        (φ.hom : X.left.ringCatSheaf.obj ⟶ (Opens.map a).op ⋙ 𝒪.obj))
  haveI : (SheafOfModules.pushforward.{0} φ).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{0} φ).isRightAdjoint
  let Lan : SheafOfModules.{0} 𝒪 :=
    (SheafOfModules.pullback.{0} φ).obj
      ((Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1))
  let i := cubicHypersurfaceInclusion F hF hhom
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hx : ∀ j : Fin 6, MvPolynomial.X j ∈ 𝒜 1 := fun j =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  let D : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
  let W : Fin 6 → Opens (TopCat.of (ComplexPoint X)) := fun j => (Opens.map a).obj (D j)
  let g : ∀ j k : Fin 6, Γ(X.left, D k) := fun j k =>
    i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k)
      (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 (MvPolynomial.X j)
        (by simpa using hx j)))
  -- (2) Holomorphic line bundle with base sets `W j` and cocycle `g j k`.
  have hZ : ∃ Z : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6),
      (∀ j, Z.baseSet j = (W j : Set (ComplexPoint X))) ∧
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ W j → z ∈ W k →
        Z.coordChange j k z =
          Point.evaluate (D k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) ∧
      Z.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := by
    classical
    -- `D₊(x_j)` covers `P^5`, so the preimages `W j` cover `X(C)`.
    have hmemW (j : Fin 6) {z : ComplexPoint X} (hz : z ∈ (W j : Set (ComplexPoint X))) :
        z.underlying ∈ D j := by
      simp only [W, SetLike.mem_coe, a] at hz
      exact hz
    have hcover : ∀ z : ComplexPoint X, ∃ j : Fin 6, z ∈ (W j : Set (ComplexPoint X)) := by
      intro z
      have hDtop : (⨆ j : Fin 6, D j) = ⊤ := by
        simpa only [D] using
          i.iSup_preimage_eq_top
            (U := fun j : Fin 6 => Proj.basicOpen 𝒜 (MvPolynomial.X j))
            proj_mvPolynomial_iSup_basicOpen_X_eq_top
      have hz : z.underlying ∈ ⨆ j : Fin 6, D j := by
        rw [hDtop]
        trivial
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hz
      refine ⟨j, ?_⟩
      simp only [W, SetLike.mem_coe, a]
      exact hj
    -- Pairwise restrictions of `g`, so the coordinate change is defined on the overlap.
    let gI : ∀ j k : Fin 6, Γ(X.left, D j ⊓ D k) := fun j k =>
      X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g j k)
    let c : Fin 6 → Fin 6 → ComplexPoint X → ℂ →L[ℂ] ℂ := fun j k z =>
      Point.evaluate (D j ⊓ D k) (gI j k) z • ContinuousLinearMap.id ℂ ℂ
    -- A regular function is holomorphic in the algebraic charts.
    have heval (U : X.left.Opens) (s : Γ(X.left, U)) :
        ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
          (fun z : (Opens.map a).obj U => Point.evaluate U s z.1) := by
      intro z
      apply contMDiffAt_subtype_iff.mpr
      rw [contMDiffAt_iff_source]
      have hzsource := ComplexPoint.mem_localChart_source X 4 z.1
      have haEval := ComplexPoint.analyticAt_localChart_symm_evaluate X 4 z.1
        ((ComplexPoint.localChart X 4 z.1).map_source hzsource) U s
        (by
          rw [OpenPartialHomeomorph.left_inv _ hzsource]
          exact z.2)
      have hm : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
          (fun v => Point.evaluate U s ((ComplexPoint.localChart X 4 z.1).symm v))
          (ComplexPoint.localChart X 4 z.1 z.1) := haEval.contDiffAt.contMDiffAt
      have hchart : extChartAt 𝓘(ℂ, Fin 4 → ℂ) z.1 =
          (ComplexPoint.localChart X 4 z.1).toPartialEquiv := by
        simp only [extChartAt, OpenPartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
        rfl
      rw [hchart]
      exact hm.contMDiffWithinAt
    have hsmooth : ∀ j k, ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω (c j k)
        ((W j : Set (ComplexPoint X)) ∩ (W k : Set (ComplexPoint X))) := by
      intro j k
      let V : Opens (TopCat.of (ComplexPoint X)) := (Opens.map a).obj (D j ⊓ D k)
      have hset : (V : Set (ComplexPoint X)) =
          (W j : Set (ComplexPoint X)) ∩ (W k : Set (ComplexPoint X)) := by
        ext z
        simp only [V, W, Set.mem_inter_iff]
        rw [Opens.map_coe, Opens.map_coe, Opens.map_coe, Set.mem_preimage,
          Set.mem_preimage, Set.mem_preimage, Opens.coe_inf, Set.mem_inter_iff]
        rfl
      rw [← hset]
      intro z hz
      apply ContMDiffAt.contMDiffWithinAt
      rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)]
      have hsec : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
          (fun w : V => Point.evaluate (D j ⊓ D k) (gI j k) w.1) :=
        heval (D j ⊓ D k) (gI j k)
      have hsmul : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun w : V =>
            Point.evaluate (D j ⊓ D k) (gI j k) w.1 • ContinuousLinearMap.id ℂ ℂ) :=
        hsec.smul (contMDiff_const (c := ContinuousLinearMap.id ℂ ℂ))
      exact hsmul.contMDiffAt (x := ⟨z, hz⟩)
    -- On the diagonal the ratio `x_j / x_j` is the constant section `1`.
    have hself (j : Fin 6) : g j j = 1 := by
      have hmk : HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 (MvPolynomial.X j)
          (by simpa using hx j) = 1 := by
        rw [HomogeneousLocalization.ext_iff_val]
        simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, pow_one]
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      simp [g, hmk, map_one]
    -- `(x_i / x_j) · (x_j / x_k) = x_i / x_k` as regular functions on `D_j ∩ D_k`.
    have hcocycle (idx j k : Fin 6) :
        X.left.presheaf.map (homOfLE (inf_le_left : D j ⊓ D k ≤ D j)).op (g idx j) *
          X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g j k) =
        X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g idx k) := by
      let U : Fin 6 → (Proj 𝒜).Opens := fun t => Proj.basicOpen 𝒜 (MvPolynomial.X t)
      let ratio (a b : Fin 6) : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X b) :=
        HomogeneousLocalization.Away.mk 𝒜 (hx b) 1 (MvPolynomial.X a) (by simpa using hx a)
      let s (a b : Fin 6) : Γ(Proj 𝒜, U b) :=
        Proj.awayToSection 𝒜 (MvPolynomial.X b) (ratio a b)
      have hg (a b : Fin 6) : g a b = i.app (U b) (s a b) := rfl
      let p : MvPolynomial (Fin 6) ℂ := MvPolynomial.X j * MvPolynomial.X k
      let V : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 p
      have hV : V = U j ⊓ U k := by
        simpa [V, U, p] using
          (Proj.basicOpen_mul 𝒜 (MvPolynomial.X j) (MvPolynomial.X k))
      have hpre : i ⁻¹ᵁ V = D j ⊓ D k := by
        simp [V, hV, D, U, Scheme.Hom.preimage_inf]
      let mapj := HomogeneousLocalization.awayMap 𝒜 (hx k)
        (rfl : p = MvPolynomial.X j * MvPolynomial.X k)
      let mapk := HomogeneousLocalization.awayMap 𝒜 (hx j)
        (show p = MvPolynomial.X k * MvPolynomial.X j from mul_comm _ _)
      have hprod : mapj (ratio idx j) * mapk (ratio j k) = mapk (ratio idx k) := by
        rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul]
        simp only [mapj, mapk, ratio, HomogeneousLocalization.awayMap_mk,
          HomogeneousLocalization.Away.val_mk, Localization.mk_mul, pow_one]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
        ring
      have haway {b : Fin 6} {g0 : MvPolynomial (Fin 6) ℂ}
          (hg0 : g0 ∈ 𝒜 1) (hxeq : p = MvPolynomial.X b * g0)
          (a0 : Fin 6) :
          (Proj 𝒜).presheaf.map
              (homOfLE (Proj.basicOpen_mono 𝒜 (MvPolynomial.X b) p ⟨g0, hxeq⟩)).op
              (s a0 b) =
            Proj.awayToSection 𝒜 p
              (HomogeneousLocalization.awayMap 𝒜 hg0 hxeq (ratio a0 b)) := by
        exact congr($((Proj.awayMap_awayToSection 𝒜 hg0 hxeq).symm).hom (ratio a0 b))
      have hpull (a0 b : Fin 6) (hVU : V ≤ U b) :
          X.left.presheaf.map (homOfLE (i.preimage_mono hVU)).op (i.app (U b) (s a0 b)) =
            i.app V ((Proj 𝒜).presheaf.map (homOfLE hVU).op (s a0 b)) := by
        exact (congr($(i.naturality (homOfLE hVU).op).hom (s a0 b))).symm
      have hVj : V ≤ U j := by
        rw [hV]
        exact inf_le_left
      have hVk : V ≤ U k := by
        rw [hV]
        exact inf_le_right
      have hOnV :
          X.left.presheaf.map (homOfLE (i.preimage_mono hVj)).op (g idx j) *
            X.left.presheaf.map (homOfLE (i.preimage_mono hVk)).op (g j k) =
          X.left.presheaf.map (homOfLE (i.preimage_mono hVk)).op (g idx k) := by
        rw [hg, hg, hg]
        rw [hpull idx j hVj, hpull j k hVk, hpull idx k hVk]
        rw [haway (hx k) rfl idx, haway (hx j) (mul_comm _ _) j,
          haway (hx j) (mul_comm _ _) idx]
        rw [← map_mul (i.app V).hom, ← map_mul (Proj.awayToSection 𝒜 p).hom, hprod]
      have hmove (a0 b : Fin 6) (hVU : V ≤ U b) (hD : D j ⊓ D k ≤ i ⁻¹ᵁ U b) :
          X.left.presheaf.map (homOfLE hD).op (g a0 b) =
            X.left.presheaf.map (eqToHom hpre.symm).op
              (X.left.presheaf.map (homOfLE (i.preimage_mono hVU)).op (g a0 b)) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun e => (X.left.presheaf.map e.op) (g a0 b))
          (Subsingleton.elim
            (eqToHom hpre.symm ≫ homOfLE (i.preimage_mono hVU)) (homOfLE hD))
      have hleft := hmove idx j hVj (inf_le_left : D j ⊓ D k ≤ D j)
      have hmid := hmove j k hVk (inf_le_right : D j ⊓ D k ≤ D k)
      have hright := hmove idx k hVk (inf_le_right : D j ⊓ D k ≤ D k)
      rw [hleft, hmid, hright, ← map_mul
        (X.left.presheaf.map (eqToHom hpre.symm).op).hom]
      exact congrArg (X.left.presheaf.map (eqToHom hpre.symm).op) hOnV
    have hnum (i j k : Fin 6) (z : ComplexPoint X)
        (hzi : z.underlying ∈ D i) (hzj : z.underlying ∈ D j) (hzk : z.underlying ∈ D k) :
        Point.evaluate (D j ⊓ D k) (gI j k) z * Point.evaluate (D i ⊓ D j) (gI i j) z =
          Point.evaluate (D i ⊓ D k) (gI i k) z := by
      have hzjk : z ∈ Point.overOpen (D j ⊓ D k) := ⟨hzj, hzk⟩
      have hzij : z ∈ Point.overOpen (D i ⊓ D j) := ⟨hzi, hzj⟩
      have hzik : z ∈ Point.overOpen (D i ⊓ D k) := ⟨hzi, hzk⟩
      have h1 : Point.evaluate (D j ⊓ D k) (gI j k) z = Point.evaluate (D k) (g j k) z := by
        simpa [gI] using
          (Point.evaluate_res (inf_le_right : D j ⊓ D k ≤ D k) (g j k) z hzjk).symm
      have h2 : Point.evaluate (D i ⊓ D j) (gI i j) z = Point.evaluate (D j) (g i j) z := by
        simpa [gI] using
          (Point.evaluate_res (inf_le_right : D i ⊓ D j ≤ D j) (g i j) z hzij).symm
      have h3 : Point.evaluate (D i ⊓ D k) (gI i k) z = Point.evaluate (D k) (g i k) z := by
        simpa [gI] using
          (Point.evaluate_res (inf_le_right : D i ⊓ D k ≤ D k) (g i k) z hzik).symm
      rw [h1, h2, h3]
      have h4 : Point.evaluate (D j) (g i j) z =
          Point.evaluate (D j ⊓ D k)
            (X.left.presheaf.map (homOfLE (inf_le_left : D j ⊓ D k ≤ D j)).op (g i j)) z :=
        Point.evaluate_res (inf_le_left : D j ⊓ D k ≤ D j) (g i j) z hzjk
      have h5 : Point.evaluate (D k) (g j k) z =
          Point.evaluate (D j ⊓ D k)
            (X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g j k)) z :=
        Point.evaluate_res (inf_le_right : D j ⊓ D k ≤ D k) (g j k) z hzjk
      have h6 : Point.evaluate (D k) (g i k) z =
          Point.evaluate (D j ⊓ D k)
            (X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g i k)) z :=
        Point.evaluate_res (inf_le_right : D j ⊓ D k ≤ D k) (g i k) z hzjk
      rw [h4, h5, h6, mul_comm]
      let rij := X.left.presheaf.map (homOfLE (inf_le_left : D j ⊓ D k ≤ D j)).op (g i j)
      let rjk := X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g j k)
      let rik := X.left.presheaf.map (homOfLE (inf_le_right : D j ⊓ D k ≤ D k)).op (g i k)
      let ψ := Point.evaluationHom (D j ⊓ D k) ⟨z, hzjk⟩
      show Point.evaluate (D j ⊓ D k) rij z * Point.evaluate (D j ⊓ D k) rjk z =
        Point.evaluate (D j ⊓ D k) rik z
      exact
        ((congrArg₂ (· * ·)
            ((Point.evaluationHom_apply (D j ⊓ D k) ⟨z, hzjk⟩ rij).symm)
            ((Point.evaluationHom_apply (D j ⊓ D k) ⟨z, hzjk⟩ rjk).symm)).trans
          (((map_mul ψ.hom rij rjk).symm).trans
            ((congrArg ψ.hom (hcocycle i j k)).trans
              (Point.evaluationHom_apply (D j ⊓ D k) ⟨z, hzjk⟩ rik))))
    let Z : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6) := {
      baseSet := fun j => (W j : Set (ComplexPoint X))
      isOpen_baseSet := fun j => (W j).isOpen
      indexAt := fun z => (hcover z).choose
      mem_baseSet_at := fun z => (hcover z).choose_spec
      coordChange := c
      coordChange_self := by
        intro j z hz v
        have hzU : z.underlying ∈ D j ⊓ D j := ⟨hmemW j hz, hmemW j hz⟩
        have hone : Point.evaluate (D j ⊓ D j) (gI j j) z = 1 := by
          have hg1 : gI j j = 1 := by
            simpa [gI, map_one] using
              congrArg (X.left.presheaf.map
                (homOfLE (inf_le_right : D j ⊓ D j ≤ D j)).op) (hself j)
          rw [hg1, ← Point.evaluationHom_apply (z := ⟨z, hzU⟩)]
          exact map_one (Point.evaluationHom (D j ⊓ D j) ⟨z, hzU⟩).hom
        simp only [c, smul_apply, ContinuousLinearMap.id_apply]
        rw [hone, one_smul]
      continuousOn_coordChange := fun j k => (hsmooth j k).continuousOn
      coordChange_comp := by
        intro i j k z hz v
        have hzi : z.underlying ∈ D i := hmemW i hz.1.1
        have hzj : z.underlying ∈ D j := hmemW j hz.1.2
        have hzk : z.underlying ∈ D k := hmemW k hz.2
        have hmul := hnum i j k z hzi hzj hzk
        simp only [c, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, hmul]
    }
    refine ⟨Z, fun j => rfl, ?_, ⟨fun j k => hsmooth j k⟩⟩
    · intro j k z hj hk
      have hzO : z ∈ Point.overOpen (D j ⊓ D k) := ⟨hmemW j hj, hmemW k hk⟩
      rw [show Z.coordChange j k z = c j k z from rfl]
      have hscalar :
          Point.evaluate (D j ⊓ D k) (gI j k) z = Point.evaluate (D k) (g j k) z := by
        simpa [gI] using
          (Point.evaluate_res (inf_le_right : D j ⊓ D k ≤ D k) (g j k) z hzO).symm
      change Point.evaluate (D j ⊓ D k) (gI j k) z • ContinuousLinearMap.id ℂ ℂ =
        Point.evaluate (D k) (g j k) z • ContinuousLinearMap.id ℂ ℂ
      exact congrArg (fun t : ℂ => t • ContinuousLinearMap.id ℂ ℂ) hscalar
  -- (3) Frames of the analytification, free on each `W j`, with `e j = g j k • e k`.
  have he : ∃ e : ∀ j, Lan.val.obj (Opposite.op (W j)),
      (∀ (j : Fin 6) (V : Opens (TopCat.of (ComplexPoint X))) (hV : V ≤ W j),
        Function.Bijective (fun f : 𝒪.obj.obj (Opposite.op V) =>
          f • Lan.val.map (homOfLE hV).op (e j))) ∧
      (∀ j k : Fin 6, Lan.val.map (homOfLE inf_le_left : W j ⊓ W k ⟶ W j).op (e j) =
        𝒪.obj.map (homOfLE inf_le_right : W j ⊓ W k ⟶ W k).op
            (φ.hom.app (Opposite.op (D k)) (g j k)) •
          Lan.val.map (homOfLE inf_le_right : W j ⊓ W k ⟶ W k).op (e k)) := by
    -- `e j` is the image of the standard generator `x_j` of `𝒪(1)` on `D₊(x_j)`.
    let M : X.left.Modules :=
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 1)
    let U : Fin 6 → (Proj 𝒜).Opens := fun j => Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let σ : ∀ j, Γ(Proj.twistingSheaf 𝒜 1, U j) := fun j =>
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X j) (hx j) (U j) le_rfl
    let σX : ∀ j, Γ(M, D j) := fun j =>
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (Proj.twistingSheaf 𝒜 1)).val.app (Opposite.op (U j))) (σ j)
    let e : ∀ j, Lan.val.obj (Opposite.op (W j)) := fun j =>
      (((SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit.app
          M).val.app (Opposite.op (D j))) (σX j)
    have hσfree (j : Fin 6) (V : (Proj 𝒜).Opens) (hV : V ≤ U j) :
        Function.Bijective (fun c : (Proj 𝒜).ringCatSheaf.obj.obj (Opposite.op V) =>
          c • (Proj.twistingSheaf 𝒜 1).val.map (homOfLE hV).op (σ j)) := by
      have hres : (Proj.twistingSheaf 𝒜 1).val.map (homOfLE hV).op (σ j) =
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X j) (hx j) V hV :=
        Proj.twistingSheaf.res_chartGenerator _ _ _ _ _ (homOfLE hV)
      simp only [hres]
      let E := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X j) (hx j) V hV
      have hE (c : Γ(Proj 𝒜, V)) :
          E c = c • Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X j) (hx j) V hV :=
        Proj.twistingSheaf.chartSectionsLinearEquiv_apply 1 (MvPolynomial.X j) (hx j) V hV c
      refine ⟨fun c₁ c₂ h => E.injective ((hE c₁).trans (h.trans (hE c₂).symm)), fun y => ?_⟩
      exact ⟨E.symm y, (hE (E.symm y)).symm.trans (E.apply_symm_apply y)⟩
    have hσXfree (j : Fin 6) (V : X.left.Opens) (hV : V ≤ D j) :
        Function.Bijective (fun c : X.left.ringCatSheaf.obj.obj (Opposite.op V) =>
          c • M.val.map (homOfLE hV).op (σX j)) :=
      pullback_local_frame_bijective i.base i.toRingCatSheafHom
        (Proj.twistingSheaf 𝒜 1) (U j) (σ j) (hσfree j) V hV
    refine ⟨e, ?_, ?_⟩
    · intro j V hV
      exact pullback_local_frame_bijective a φ M (D j) (σX j) (hσXfree j) V hV
    · intro j k
      -- On `D₊(x_k)`, the section `x_j` of `𝒪(1)` is `(x_j / x_k)` times the chart generator.
      have htw :=
        Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜) 1
          (⟨MvPolynomial.X j, hx j⟩ : 𝒜 1) (hx k)
      -- The chart generator on `D₊(x_j)` is that same section `x_j / 1`.
      have hσj :
          σ j = Proj.toTwistingSheaf 𝒜 rfl (U j) ⟨MvPolynomial.X j, hx j⟩ := by
        apply Proj.twistingSheaf.ext
        intro x
        simp only [σ]
        erw [Proj.twistingSheaf.chartGenerator_apply, Proj.toTwistingSheaf_apply_apply]
        have h1 : (1 : ℤ).toNat = 1 := rfl
        have h0 : (-1 : ℤ).toNat = 0 := rfl
        apply Localization.mk_eq_mk_iff.mpr
        apply Localization.r_of_eq
        simp only [Submonoid.coe_one]
        rw [h1, h0, pow_one, pow_zero]
      -- On the overlap, `x_j = (x_j / x_k) • x_k` as sections of `𝒪(1)`.
      have hover :
          (Proj.twistingSheaf 𝒜 1).presheaf.map
              (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (σ j) =
            (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op
                ((ConcreteCategory.hom (Proj.awayToSection 𝒜 (MvPolynomial.X k)))
                  (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1
                    (⟨MvPolynomial.X j, hx j⟩ : 𝒜 1)
                    (by simpa only [smul_eq_mul, mul_one] using hx j))) •
              (Proj.twistingSheaf 𝒜 1).presheaf.map
                (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (σ k) := by
        rw [hσj]
        rw [Proj.res_toTwistingSheaf (n := 1) (j := 1) rfl
          (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)) ⟨MvPolynomial.X j, hx j⟩]
        rw [← Proj.res_toTwistingSheaf (n := 1) (j := 1) rfl
          (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)) ⟨MvPolynomial.X j, hx j⟩]
        rw [htw, Scheme.Modules.map_smul]
        simp only [σ, U]
        rfl
      -- Pull the identity back along `i`, then along the analytification `φ`.
      have hM := pullback_unit_relation i.base i.toRingCatSheafHom
        (Proj.twistingSheaf 𝒜 1) (σ j) (σ k)
        ((ConcreteCategory.hom (Proj.awayToSection 𝒜 (MvPolynomial.X k)))
          (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 (⟨MvPolynomial.X j, hx j⟩ : 𝒜 1)
            (by simpa only [smul_eq_mul, mul_one] using hx j))) hover
      exact pullback_unit_relation a φ M (σX j) (σX k) (g j k) hM
  obtain ⟨Z, hbase, hcoord, hdiff⟩ := hZ
  obtain ⟨e, hbij, hrel⟩ := he
  exact ⟨φ, hφeval, ⟨Z, hbase, hcoord, hdiff, ⟨e, hbij, hrel⟩⟩⟩

end HodgeAtoms
