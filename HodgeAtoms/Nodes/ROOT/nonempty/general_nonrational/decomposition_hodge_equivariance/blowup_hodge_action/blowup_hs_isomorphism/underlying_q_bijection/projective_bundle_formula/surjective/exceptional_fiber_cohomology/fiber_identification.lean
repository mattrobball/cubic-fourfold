module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.fiber_iso
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.local_generators_restrict_free
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Algebra
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
public import TauCeti.Topology.PureDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.Topology.KrullDimension.ClosedCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Sites.Continuous

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Restriction of the tautological class to a geometric fibre of a bundle of lines. -/
theorem linesFiberIdentification (Z : Scheme.{0}) (n r : ℕ)
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ)) [Smooth fZ] [hbaseProjective : IsProjective fZ]
    [hBase : SmoothOfRelativeDimension n fZ] (hr' : 1 ≤ r)
    (N : Z.Modules) (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r)))
    (z : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk fZ) :
    let T := Over.mk fZ
    let Tz := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
      let B := fiber_iso T N hN r hr' hrank z
      let hrankz := Classical.choose B
      let θ := Classical.choose (Classical.choose_spec B)
      let hθ := Classical.choose_spec (Classical.choose_spec B)
      let Nz := (Scheme.Modules.pullback z.left).obj N
      haveI : N.IsLocallyFree := hN.1
      haveI : N.IsFinitePresentation := hN.2
      let F : Z.Modules := SheafOfModules.dual N
      letI : F.IsQuasicoherent :=
        haveI : F.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit N).1
        inferInstance
      let hNz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Nz :=
        ⟨Scheme.Modules.isLocallyFree_pullback z.left N,
          Scheme.Modules.isFinitePresentation_pullback z.left N⟩
      haveI : Nz.IsLocallyFree := hNz.1
      haveI : Nz.IsFinitePresentation := hNz.2
      let Fz : (Spec (CommRingCat.of ℂ)).Modules := SheafOfModules.dual Nz
      letI : Fz.IsQuasicoherent :=
        haveI : Fz.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit Nz).1
        inferInstance
      let D := Over.mk (F.projectiveBundleπ ≫ fZ)
      let P := Over.mk Fz.projectiveBundleπ
      let j : P ⟶ D :=
        Over.homMk (θ.hom ≫ pullback.fst F.projectiveBundleπ z.left) (by
          let π := F.projectiveBundleπ
          let a := pullback.fst π z.left
          let b := pullback.snd π z.left
          have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
          have ha : a ≫ π ≫ fZ = b :=
            (Category.assoc a π fZ).symm.trans
              ((congrArg (fun g => g ≫ fZ) (pullback.condition (f := π) (g := z.left))).trans
                ((Category.assoc b z.left fZ).trans
                  ((congrArg (fun g => b ≫ g) hz).trans (Category.comp_id b))))
          exact (Category.assoc θ.hom a (π ≫ fZ)).trans
            ((congrArg (fun g => θ.hom ≫ g) ha).trans hθ.1))
      let L := HodgeAtoms.Stack.schemeTautologicalO1
        (HodgeAtoms.Stack.dualQuasicoherent (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left))
      let Lz := HodgeAtoms.Stack.schemeTautologicalO1
        (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Tz.left))
      θ.hom ≫ pullback.snd F.projectiveBundleπ z.left = Fz.projectiveBundleπ ∧
      ∃ (_ : SmoothOfRelativeDimension (n + (r - 1)) D.hom)
        (_ : SmoothOfRelativeDimension (r - 1) P.hom)
        (_ : T2Space (ComplexPoint D)) (_ : SecondCountableTopology (ComplexPoint D))
        (_ : T2Space (ComplexPoint P)) (_ : SecondCountableTopology (ComplexPoint P)),
        let A := TopCat.of (ComplexPoint D)
        let Az := TopCat.of (ComplexPoint P)
        let jAn : Az ⟶ A := TopCat.ofHom (Point.continuousMap j)
        let c := algebraicLineBundleFirstChernClass D (n + (r - 1)) L
        let cz := algebraicLineBundleFirstChernClass P (r - 1) Lz
        cohomologyMap ℤ 2 jAn c = cz ∧
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) jAn 2).hom
          ((integralCoefficientMap A 2).hom ((cochainModelComparison ℤ A 2).hom c)) =
          (integralCoefficientMap Az 2).hom ((cochainModelComparison ℤ Az 2).hom cz) := by
  let T := Over.mk fZ
  have B := fiber_iso T N hN r hr' hrank z
  let hrankz := Classical.choose B
  let θ := Classical.choose (Classical.choose_spec B)
  let hθ := Classical.choose_spec (Classical.choose_spec B)
  haveI : N.IsLocallyFree := hN.1
  haveI : N.IsFinitePresentation := hN.2
  let F : Z.Modules := SheafOfModules.dual N
  letI : F.IsQuasicoherent :=
    haveI : F.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit N).1
    inferInstance
  have dualLocalRank {Y : Scheme.{0}} (E : Y.Modules)
      (hE : Scheme.Modules.isFiniteLocallyFree Y E)
      (hRank : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅ SheafOfModules.free (Fin r))) :
      ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual E) ≅
          SheafOfModules.free (ULift (Fin r))) := by
    intro x
    obtain ⟨U, hxU, hIso⟩ := hRank x
    obtain ⟨hIso⟩ := hIso
    refine ⟨U, hxU, ⟨?_⟩⟩
    let Efl : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y := ⟨E, hE⟩
    let alphaE := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E
    let alphaF := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (SheafOfModules.dual E)
    have hF : SheafOfModules.dual E = Efl.dual.obj := by rfl
    have hRight : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl).dual.obj =
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) := by
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
      exact congrArg (fun M => SheafOfModules.dual M)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj U.ι Efl)
    have hPullDualMid :
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj ≅
          SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) :=
      (asIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso U.ι Efl).hom.hom).trans
        (eqToIso hRight)
    have hPullDualFirst : (Scheme.Modules.pullback U.ι).obj (SheafOfModules.dual E) ≅
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj :=
      eqToIso (congrArg (fun M : Y.Modules => (Scheme.Modules.pullback U.ι).obj M) hF) ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          U.ι Efl.dual).symm
    have hPullDual := hPullDualFirst.trans hPullDualMid
    exact alphaF ≪≫ hPullDual ≪≫ (SheafOfModules.dualIso alphaE.symm) ≪≫
      (SheafOfModules.dualIso hIso) ≪≫
      (TauCeti.SheafOfModules.dualFreeIso (I := Fin r)) ≪≫
      (SheafOfModules.freeCongr Equiv.ulift.symm)
  let D := Over.mk (F.projectiveBundleπ ≫ fZ)
  have hDsm : SmoothOfRelativeDimension (n + (r - 1)) D.hom := by
    have hBundle : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ :=
      HodgeAtoms.projectiveBundle_smoothOfRelativeDimension F r hr' (dualLocalRank N hN hrank)
    letI : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ := hBundle
    letI : SmoothOfRelativeDimension n fZ := hBase
    have hComp : SmoothOfRelativeDimension ((r - 1) + n) (F.projectiveBundleπ ≫ fZ) :=
      AlgebraicGeometry.smoothOfRelativeDimension_comp (r - 1) n F.projectiveBundleπ fZ
    change SmoothOfRelativeDimension (n + (r - 1)) (F.projectiveBundleπ ≫ fZ)
    simpa only [Nat.add_comm] using hComp
  let Tz := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  let Nz := (Scheme.Modules.pullback z.left).obj N
  have hNzF : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Nz :=
    ⟨Scheme.Modules.isLocallyFree_pullback z.left N,
      Scheme.Modules.isFinitePresentation_pullback z.left N⟩
  haveI : Nz.IsLocallyFree := hNzF.1
  haveI : Nz.IsFinitePresentation := hNzF.2
  let Fz : (Spec (CommRingCat.of ℂ)).Modules := SheafOfModules.dual Nz
  letI : Fz.IsQuasicoherent :=
    haveI : Fz.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit Nz).1
    inferInstance
  let P := Over.mk Fz.projectiveBundleπ
  have hPsm : SmoothOfRelativeDimension (r - 1) P.hom := by
    have hBundle : SmoothOfRelativeDimension (r - 1) Fz.projectiveBundleπ :=
      HodgeAtoms.projectiveBundle_smoothOfRelativeDimension Fz r hr' (dualLocalRank Nz hNzF hrankz)
    change SmoothOfRelativeDimension (r - 1) Fz.projectiveBundleπ
    exact hBundle
  have projectiveBundleGrothProjective {Y : Scheme.{0}} (G : Y.Modules) [G.IsQuasicoherent]
      (hG : Scheme.Modules.isFiniteLocallyFree Y G) : IsGrothendieckProjective G.projectiveBundleπ := by
    have hft : SheafOfModules.IsFiniteType G :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ _ hG.2
    exact ⟨G, inferInstance, hft, 𝟙 _, inferInstance, by simp⟩
  have hFfinite : Scheme.Modules.isFiniteLocallyFree Z F :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit N
  have hFzfinite : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Fz :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit Nz
  have hDprojective : IsProjective (F.projectiveBundleπ ≫ fZ) := by
    letI : IsProjective fZ := hbaseProjective
    letI : IsGrothendieckProjective F.projectiveBundleπ := projectiveBundleGrothProjective F hFfinite
    exact HodgeAtoms.projectiveBundleOverProjectiveComplexScheme fZ F.projectiveBundleπ
  have hPprojective : IsProjective Fz.projectiveBundleπ := by
    letI : IsProjective (𝟙 (Spec (CommRingCat.of ℂ))) := HodgeAtoms.complexSpecIdentity_isProjective
    letI : IsGrothendieckProjective Fz.projectiveBundleπ := projectiveBundleGrothProjective Fz hFzfinite
    have h := HodgeAtoms.projectiveBundleOverProjectiveComplexScheme
      (𝟙 (Spec (CommRingCat.of ℂ))) Fz.projectiveBundleπ
    simpa using h
  have hDt2 : T2Space (ComplexPoint D) := by
    letI : IsProjective D.hom := by
      change IsProjective (F.projectiveBundleπ ≫ fZ)
      exact hDprojective
    infer_instance
  have hPt2 : T2Space (ComplexPoint P) := by
    letI : IsProjective P.hom := by
      change IsProjective Fz.projectiveBundleπ
      exact hPprojective
    infer_instance
  have hDsecond : SecondCountableTopology (ComplexPoint D) := by
    letI : IsProjective D.hom := by
      change IsProjective (F.projectiveBundleπ ≫ fZ)
      exact hDprojective
    exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable D
  have hPsecond : SecondCountableTopology (ComplexPoint P) := by
    letI : IsProjective P.hom := by
      change IsProjective Fz.projectiveBundleπ
      exact hPprojective
    exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable P
  refine ⟨hθ.1, ?_⟩
  refine ⟨hDsm, hPsm, hDt2, hDsecond, hPt2, hPsecond, ?_⟩
  let Tz := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  let Nz := (Scheme.Modules.pullback z.left).obj N
  have hNzF : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Nz :=
    ⟨Scheme.Modules.isLocallyFree_pullback z.left N,
      Scheme.Modules.isFinitePresentation_pullback z.left N⟩
  let Fz : (Spec (CommRingCat.of ℂ)).Modules := SheafOfModules.dual Nz
  let P := Over.mk Fz.projectiveBundleπ
  let j : P ⟶ D :=
    Over.homMk (θ.hom ≫ pullback.fst F.projectiveBundleπ z.left) (by
      let π := F.projectiveBundleπ
      let a := pullback.fst π z.left
      let b := pullback.snd π z.left
      have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
      have ha : a ≫ π ≫ fZ = b :=
        (Category.assoc a π fZ).symm.trans
          ((congrArg (fun g => g ≫ fZ) (pullback.condition (f := π) (g := z.left))).trans
            ((Category.assoc b z.left fZ).trans
              ((congrArg (fun g => b ≫ g) hz).trans (Category.comp_id b))))
      exact (Category.assoc θ.hom a (π ≫ fZ)).trans
        ((congrArg (fun g => θ.hom ≫ g) ha).trans hθ.1))
  let L := HodgeAtoms.Stack.schemeTautologicalO1
    (HodgeAtoms.Stack.dualQuasicoherent (⟨N, hN⟩ :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left))
  let Lz := HodgeAtoms.Stack.schemeTautologicalO1
    (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNzF⟩ :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Tz.left))
  let A := TopCat.of (ComplexPoint D)
  let Az := TopCat.of (ComplexPoint P)
  let jAn : Az ⟶ A := TopCat.ofHom (Point.continuousMap j)
  let c := algebraicLineBundleFirstChernClass D (n + (r - 1)) L
  let cz := algebraicLineBundleFirstChernClass P (r - 1) Lz
  letI : SmoothOfRelativeDimension (n + (r - 1)) D.hom := hDsm
  letI : SmoothOfRelativeDimension (r - 1) P.hom := hPsm
  letI : T2Space (ComplexPoint D) := hDt2
  letI : SecondCountableTopology (ComplexPoint D) := hDsecond
  letI : T2Space (ComplexPoint P) := hPt2
  letI : SecondCountableTopology (ComplexPoint P) := hPsecond
  have hO1 : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj L ≅ Lz) :=
    hθ.2.2
  have hPull := algebraicLineBundleFirstChernClass_pullback P D (r - 1) (n + (r - 1)) j L
  have hUnderlyingO1 : Nonempty
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj L).obj ≅ Lz.obj) := by
    obtain ⟨e⟩ := hO1
    exact ⟨(ObjectProperty.ι _).mapIso e⟩
  have hIsoC1 := algebraicLineBundleFirstChernClass_of_iso P (r - 1)
    (L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj L)
    (M := Lz) hUnderlyingO1
  have hChern : AlgebraicTopology.Singular.cohomologyMap ℤ 2 jAn c = cz := by
    rw [hPull]
    exact hIsoC1
  refine ⟨hChern, ?_⟩
  have hNat := integralCoefficientMap_cochainModelComparison_natural 2 jAn c
  rw [hChern] at hNat
  exact hNat.symm

/-- Under the base-change identification of the exceptional fiber with the projective space
of the normal fiber, restriction takes the relative hyperplane class to the fiber hyperplane
class, integrally and after changing coefficients to `ℚ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification"]
theorem fiber_identification
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ] [QuasiCompact fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r)
    (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk fZ) :
    let T := Over.mk fZ
    let Tz := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
    let N : T.left.Modules := SheafOfModules.dual i.conormal.obj
    ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z N)
      (hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r))),
      let hr' : 1 ≤ r := le_trans (by decide) hr
      let B := fiber_iso T N hN r hr' hrank z
      let hrankz := Classical.choose B
      let θ := Classical.choose (Classical.choose_spec B)
      let hθ := Classical.choose_spec (Classical.choose_spec B)
      let Nz := (Scheme.Modules.pullback z.left).obj N
      haveI : N.IsLocallyFree := hN.1
      haveI : N.IsFinitePresentation := hN.2
      let F : Z.Modules := SheafOfModules.dual N
      letI : F.IsQuasicoherent :=
        haveI : F.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit N).1
        inferInstance
      let hNz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Nz :=
        ⟨Scheme.Modules.isLocallyFree_pullback z.left N,
          Scheme.Modules.isFinitePresentation_pullback z.left N⟩
      haveI : Nz.IsLocallyFree := hNz.1
      haveI : Nz.IsFinitePresentation := hNz.2
      let Fz : (Spec (CommRingCat.of ℂ)).Modules := SheafOfModules.dual Nz
      letI : Fz.IsQuasicoherent :=
        haveI : Fz.IsLocallyFree := (SheafOfModules.isFiniteLocallyFree_ihom_unit Nz).1
        inferInstance
      let D := Over.mk (F.projectiveBundleπ ≫ fZ)
      let P := Over.mk Fz.projectiveBundleπ
      let j : P ⟶ D :=
        Over.homMk (θ.hom ≫ pullback.fst F.projectiveBundleπ z.left) (by
          let π := F.projectiveBundleπ
          let a := pullback.fst π z.left
          let b := pullback.snd π z.left
          have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
          have ha : a ≫ π ≫ fZ = b :=
            (Category.assoc a π fZ).symm.trans
              ((congrArg (fun g => g ≫ fZ) (pullback.condition (f := π) (g := z.left))).trans
                ((Category.assoc b z.left fZ).trans
                  ((congrArg (fun g => b ≫ g) hz).trans (Category.comp_id b))))
          exact (Category.assoc θ.hom a (π ≫ fZ)).trans
            ((congrArg (fun g => θ.hom ≫ g) ha).trans hθ.1))
      let L := HodgeAtoms.Stack.schemeTautologicalO1
        (HodgeAtoms.Stack.dualQuasicoherent (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left))
      let Lz := HodgeAtoms.Stack.schemeTautologicalO1
        (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Tz.left))
      Nonempty (Nz ≅ SheafOfModules.free (Fin r)) ∧
      θ.hom ≫ pullback.snd F.projectiveBundleπ z.left = Fz.projectiveBundleπ ∧
      ∃ (_ : SmoothOfRelativeDimension (n + (r - 1)) D.hom)
        (_ : SmoothOfRelativeDimension (r - 1) P.hom)
        (_ : T2Space (ComplexPoint D)) (_ : SecondCountableTopology (ComplexPoint D))
        (_ : T2Space (ComplexPoint P)) (_ : SecondCountableTopology (ComplexPoint P)),
        let A := TopCat.of (ComplexPoint D)
        let Az := TopCat.of (ComplexPoint P)
        let jAn : Az ⟶ A := TopCat.ofHom (Point.continuousMap j)
        let c := algebraicLineBundleFirstChernClass D (n + (r - 1)) L
        let cz := algebraicLineBundleFirstChernClass P (r - 1) Lz
        cohomologyMap ℤ 2 jAn c = cz ∧
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) jAn 2).hom
          ((integralCoefficientMap A 2).hom ((cochainModelComparison ℤ A 2).hom c)) =
          (integralCoefficientMap Az 2).hom ((cochainModelComparison ℤ Az 2).hom cz) := by
  let T := Over.mk fZ
  let N : T.left.Modules := SheafOfModules.dual i.conormal.obj
  have hnormal := normal_rank X Z i n r fX fZ hcomp hr hXdim hZdim
  rcases hnormal with ⟨_, _, _, _, hN, qN, hqN, hqNrank, hfiber⟩
  have hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r)) := by
    letI : qN.IsLocallyFreeData := hqN
    exact localGeneratorsData_restrict_free N (Fin r) qN hqNrank
  have hBase : SmoothOfRelativeDimension n fZ := by
    have hUniv : (Set.univ : Set Z) ∈ irreducibleComponents Z := by
      rw [irreducibleComponents_eq_singleton]
      simp
    have hCompDim : topologicalKrullDim (Set.univ : Set Z) = n :=
      (TauCeti.isPureDimensional_iff.mp hZdim) Set.univ hUniv
    have hKDim : topologicalKrullDim Z = n := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents,
        irreducibleComponents_eq_singleton]
      simpa [hCompDim]
    have horder : Order.krullDim Z = (n : WithBot ℕ∞) := by
      rw [← Scheme.topologicalKrullDim_eq_orderKrullDim]
      exact hKDim
    have hDim : TopologicalSpace.dim Z = n := by
      rw [TopologicalSpace.dim_eq_krullDim, horder]
      simp
    rw [← hDim]
    infer_instance
  have hbaseProjective : IsProjective fZ := by
    rw [← hcomp]
    obtain ⟨P⟩ := ‹IsProjective fX›.nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := i ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }⟩⟩
  have hNz : Nonempty ( (Scheme.Modules.pullback z.left).obj N ≅
      SheafOfModules.free (Fin r)) := by
    have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨N, hN⟩
    let hfiberIso := Classical.choice (hfiber z.left hz).2
    have hmodule :=
      (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ))).ι.mapIso hfiberIso
    have hpull :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackCompιIso z.left).app E
    exact ⟨hpull.symm ≪≫ hmodule ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj
        (X := Spec (CommRingCat.of ℂ)) (I := Fin r))⟩
  exact ⟨hN, hrank, hNz, linesFiberIdentification Z n r fZ (by omega) N hN hrank z⟩

end HodgeAtoms
