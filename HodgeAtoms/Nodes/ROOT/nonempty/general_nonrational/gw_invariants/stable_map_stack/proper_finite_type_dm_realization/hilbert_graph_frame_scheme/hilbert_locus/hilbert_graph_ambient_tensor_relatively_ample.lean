module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import StacksFrontier.AlgebraicGeometry.Properties.RelativeAmpleExternalTensorProduct
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.AmpleRestrict
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.AmplePowerImmersionCover.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectFibreHomVanishing
import StacksFrontier.AlgebraicGeometry.AmpleThickeningLimit.Unconditional
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ProjectiveSpaceTwist
import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ChartTwistOne
import TauCeti.AlgebraicGeometry.RelativeProj.Affine
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import StacksFrontier.AlgebraicGeometry.RelativeProjGlue.Basic
import StacksFrontier.AlgebraicGeometry.ProjBundleProjectiveSpace.AffineBase
import StacksFrontier.AlgebraicGeometry.SymSectionsBaseChange.SectionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.standard_projective_bertini_line.proj_twist_one_stacks_tauceti
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

namespace HodgeAtoms.HilbertGraph

/-- The `m`-th tensor power of the restriction to `w ⁻¹ᵁ V` of the ambient tensor product
is the tensor product of the `m`-th powers of the two factors pulled back along the
composite projections from the restricted product. -/
private theorem ambientTensorRestrictTensorPowIso {B : Scheme.{0}} (e : ℕ) (Y : Over B)
    (A : InvertibleSheaf Y.left) (m : ℕ) (V : B.Opens) :
    let P := relativeProjectiveE B e
    let O1 := relativeProjectiveO1 B e
    let q := pullback.fst P.hom Y.hom
    let s := pullback.snd P.hom Y.hom
    let w := q ≫ P.hom
    let L₁ := (InvertibleSheaf.pullback q).obj O1
    let L₂ := (InvertibleSheaf.pullback s).obj A
    Nonempty (TauCeti.tensorPow ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj
        (InvertibleSheaf.tensorProduct L₁ L₂)) m ≅
      InvertibleSheaf.tensorProduct
        (TauCeti.tensorPow ((InvertibleSheaf.pullback ((w ⁻¹ᵁ V).ι ≫ q)).obj O1) m)
        (TauCeti.tensorPow ((InvertibleSheaf.pullback ((w ⁻¹ᵁ V).ι ≫ s)).obj A) m)) := by
  dsimp only
  refine ⟨?_⟩
  exact
    (TauCeti.tensorPowMapIso (InvertibleSheaf.pullbackTensorProductIso _ _ _) m) ≪≫
    (TauCeti.tensorPowMapIso (InvertibleSheaf.tensorProductIsoTensor _ _) m) ≪≫
    (TauCeti.tensorPowTensorIso _ _ m) ≪≫
    (MonoidalCategory.tensorIso
      (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp _ _).app _) m)
      (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp _ _).app _) m)) ≪≫
    (InvertibleSheaf.tensorProductIsoTensor _ _).symm

/-- If the TauCeti line-bundle class of an invertible sheaf is ample, then its underlying
module is ample in the Stacks sense. -/
private theorem stacksIsAmple_of_tauCetiIsAmple {X : Scheme.{0}} (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : (LineBundleClass.mk L).IsAmple) : Stacks.Ample.IsAmple X L.obj := by
  have hTauInv : ∀ (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M],
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    intro M _
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        Nonempty (M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
      fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M x
    choose V hxV he using hloc
    let τ : TauCeti.SheafOfModules.LocalTrivializations.{0, 0, 0} M :=
      TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
        (fun x => (Classical.choice (he x)).symm)
    exact τ.isInvertible
  have hPowClass : ∀ n : ℕ,
      ∃ (hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj (n : ℤ))),
        LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ =
          (LineBundleClass.mk L) ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj 0) := hTauInv _
      refine ⟨h0, ?_⟩
      rw [pow_zero]
      exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff).mpr
        ⟨Stacks.Ample.tensorPowModuleZeroIso X L.obj⟩
    | succ k ih =>
      obtain ⟨hk, hk_eq⟩ := ih
      have hs : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ)) := hTauInv _
      refine ⟨hs, ?_⟩
      let e1 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) :=
        TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
          (Stacks.Ample.tensorPowModuleOneIso X L.obj).symm
      let e2 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) := by
        letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
        let e1' : (Stacks.Ample.tensorPowModule X L.obj (k : ℤ) ⊗
            Stacks.Ample.tensorPowModule X L.obj 1) ≅
            ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) :=
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _
        let e2' : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) ≅
            (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
              ((Stacks.Ample.tensorPowModule X L.obj (k : ℤ)).val ⊗
                (Stacks.Ample.tensorPowModule X L.obj 1).val) :=
          eqToIso (by
            change (Stacks.SheafOfModules.Tensor.sheafification _).obj
              (Stacks.PresheafOfModules.tensorObj _ _) = _
            rw [Stacks.SheafOfModules.Tensor.sheafification_def]
            rfl)
        exact (e1' ≪≫ e2' ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf _ _).symm).symm ≪≫
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _ ≪≫
          Stacks.Ample.tensorPowModuleAddIso X L.obj (k : ℤ) 1
      let e3 : Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ) :=
        eqToIso (by congr 1)
      let eTau : (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L).obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L ≪≫
          SheafOfModules.tensorUnderlyingIso
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj).symm
      rw [pow_succ, ← hk_eq, ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
      exact ((TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr
        ⟨eTau ≪≫ e1 ≪≫ e2 ≪≫ e3⟩).symm
  refine (Stacks.Ample.isAmple_iff X L.obj).mpr ⟨hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, hforall⟩ := hL.exists_pos_forall_mk_eq x
  obtain ⟨s, hx, haff⟩ := hforall (L.objTensorPow n)
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow L n)
  obtain ⟨hK, hKeq⟩ := hPowClass n
  haveI : Stacks.Ample.IsInvertibleModule X (L.objTensorPow n).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  obtain ⟨ep⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk (L.objTensorPow n) =
      LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow, hKeq])
  refine ⟨n, hn, ep.hom.app ⊤ s, (L.objTensorPow n).obj.nonvanishingLocus s, ?_, hx, haff⟩
  rw [Stacks.Ample.nonvanishingLocus_congr ep s]
  obtain ⟨h', hlocus⟩ :=
    HodgeAtoms.stacksInvertible_exists_tauCetiInvertible_and_nonvanishingLocus_eq
      X (L.objTensorPow n).obj
  rw [← hlocus s]

/-- Over an affine base scheme, projective `n`-space is the relative `Proj` of the symmetric
algebra of the free sheaf of rank `n + 1`, compatibly with the base and with the degree-one
twisting sheaves. -/
private theorem projectiveSpaceOverIsoRelativeProjTwist {S : Scheme.{0}} [IsAffine S] (n : ℕ) :
    ∃ e : Stacks.AlgebraicGeometry.projectiveSpaceOver n S ≅
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj
          (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free S
            (ULift.{0} (Fin (n + 1))))).obj.relativeProj,
      e.hom ≫ ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj
          (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free S
            (ULift.{0} (Fin (n + 1))))).obj.relativeProjToBase =
        pullback.fst (terminal.from S)
          (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} n)) ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj
          (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj
            (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free S
              (ULift.{0} (Fin (n + 1))))).obj.relativeProjTwistingSheaf 1) ≅
        Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S) := by
  classical
  have htop : IsAffineOpen (⊤ : S.Opens) := AlgebraicGeometry.isAffineOpen_top S
  let Utop : S.AffineZariskiSite := ⟨⊤, htop⟩
  let F : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S :=
    TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free S (ULift.{0} (Fin (n + 1)))
  let b : Module.Basis (ULift.{0} (Fin (n + 1))) Γ(S, ⊤)
      ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj) :=
    Stacks.SymGraded.chartBasis n (Opposite.op ⊤)
  let mid : (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (n + 1))) Γ(S, ⊤)) :=
    { toRingHom := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
      map_mem := by
        intro i x hx
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ b i x).mpr hx }
  let midInv : (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (n + 1))) Γ(S, ⊤)) →+*ᵍ
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) :=
    { toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
      map_mem := by
        intro i x hx
        have hx' : (x : MvPolynomial (ULift.{0} (Fin (n + 1))) Γ(S, ⊤)).IsHomogeneous i := hx
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ b i _).mp (by simpa using hx') }
  let hn : ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) →+*ᵍ
      ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) :=
    ((Stacks.SymGraded.chartGradedHom n ⊤).comp mid).comp
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
  let hm : ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) →+*ᵍ
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) :=
    ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop).comp midInv).comp
      (Stacks.SymGraded.chartGradedInv n ⊤)
  have htauInvHom : ∀ y, (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop) y) = y := by
    intro y
    rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv_apply,
      TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_apply]
    exact AlgEquiv.symm_apply_apply _ y
  have htauHomInv : ∀ y, (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop) y) = y := by
    intro y
    rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_apply,
      TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv_apply]
    exact AlgEquiv.apply_symm_apply _ y
  have hmidInvMid : ∀ y, midInv (mid y) = y := by
    intro y
    show (SymmetricAlgebra.equivMvPolynomial b).symm ((SymmetricAlgebra.equivMvPolynomial b) y) = y
    exact AlgEquiv.symm_apply_apply _ y
  have hmidMidInv : ∀ y, mid (midInv y) = y := by
    intro y
    show (SymmetricAlgebra.equivMvPolynomial b) ((SymmetricAlgebra.equivMvPolynomial b).symm y) = y
    exact AlgEquiv.apply_symm_apply _ y
  have hcomp1 : hn.comp hm = GradedRingHom.id _ := by
    apply GradedRingHom.ext
    intro x
    have e1 := GradedRingHom.ext_iff.mp (Stacks.SymGraded.chartGradedHom_comp_inv n ⊤) x
    show (Stacks.SymGraded.chartGradedHom n ⊤)
      (mid ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
          (midInv ((Stacks.SymGraded.chartGradedInv n ⊤) x))))) = x
    rw [htauInvHom, hmidMidInv]
    exact e1
  have hcomp2 : hm.comp hn = GradedRingHom.id _ := by
    apply GradedRingHom.ext
    intro x
    have e2 : (Stacks.SymGraded.chartGradedInv n ⊤)
        ((Stacks.SymGraded.chartGradedHom n ⊤)
          (mid ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop) x))) =
        mid ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop) x) :=
      GradedRingHom.ext_iff.mp (Stacks.SymGraded.chartGradedInv_comp_hom n ⊤) _
    show (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
      (midInv ((Stacks.SymGraded.chartGradedInv n ⊤)
        ((Stacks.SymGraded.chartGradedHom n ⊤)
          (mid ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop) x))))) = x
    rw [e2, hmidInvMid, htauHomInv]
  have hRinv : Function.RightInverse hn hm := fun x => GradedRingHom.ext_iff.mp hcomp2 x
  have hLinv : Function.LeftInverse hn hm := fun x => GradedRingHom.ext_iff.mp hcomp1 x
  let e3 : AlgebraicGeometry.Proj
        ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≅
      AlgebraicGeometry.Proj
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) :=
    (AlgebraicGeometry.Proj.mapIso hm hn hRinv hLinv).symm
  haveI : CategoryTheory.IsIso (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
      (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
      Utop) :=
    Stacks.AlgebraicGeometry.RelativeProjAffineBase.isIso_chart_top _ htop
  let e2 : (Stacks.SymGraded.freeProjectiveBundle n).scheme ≅
      AlgebraicGeometry.Proj
        ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) :=
    (asIso (Stacks.AlgebraicGeometry.RelativeProjGlue.chart _ Utop)).symm
  let e1 : Stacks.AlgebraicGeometry.projectiveSpaceOver n S ≅
      (Stacks.SymGraded.freeProjectiveBundle n).scheme :=
    (Stacks.SymGraded.projectiveBundleIsoProjectiveSpace n).symm
  let e4 : AlgebraicGeometry.Proj
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) ≅
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProj)) :=
    ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjIsoProj)).symm
  have hR : ∀ r : Γ(S, ⊤), hn.gradedZeroRingHom
      (algebraMap Γ(S, ⊤)
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤) 0) r) =
      ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
        Utop) r := by
    intro r
    have h3 : (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
        (algebraMap Γ(S, ⊤)
          (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r) =
        algebraMap Γ(S, ⊤)
          (DirectSum ℕ fun n => Γ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.X n), ⊤)) r := by
      have h2 := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_algebraMap F htop r
      have h2' := congrArg (fun z : ↥((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤) 0) =>
        (z : (DirectSum ℕ fun n => Γ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.X n), ⊤)))) h2
      simpa [GradedRingHom.gradedZeroRingHom_apply_coe] using h2'
    have h1 : (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
        (algebraMap Γ(S, ⊤)
          (DirectSum ℕ fun n => Γ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.X n), ⊤)) r) =
        algebraMap Γ(S, ⊤)
          (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r := by
      calc (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
            (algebraMap Γ(S, ⊤)
              (DirectSum ℕ fun n => Γ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.X n), ⊤)) r)
          = (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
              ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
                (algebraMap Γ(S, ⊤)
                  (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r)) := by
            rw [h3]
        _ = algebraMap Γ(S, ⊤)
              (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r :=
            htauInvHom _
    have h4 : mid (algebraMap Γ(S, ⊤)
          (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r) =
        MvPolynomial.C r := by
      show (SymmetricAlgebra.equivMvPolynomial b)
          (algebraMap Γ(S, ⊤)
            (SymmetricAlgebra Γ(S, ⊤) ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) r) = _
      rw [AlgEquiv.commutes]
      rfl
    have h5 : (Stacks.SymGraded.chartGradedHom n ⊤) (MvPolynomial.C r) =
        (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).strHom ⊤ r := by
      show (Stacks.SymGraded.chartSectionsRingEquiv n ⊤) (MvPolynomial.C r) = _
      exact Stacks.SymGraded.chartSectionsRingEquiv_C n ⊤ r
    apply Subtype.ext
    rw [GradedRingHom.gradedZeroRingHom_apply_coe,
      Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.coe_strZero_apply]
    show (Stacks.SymGraded.chartGradedHom n ⊤)
        (mid ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop)
          (algebraMap Γ(S, ⊤)
            (DirectSum ℕ fun n => Γ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.X n), ⊤)) r))) = _
    rw [h1, h4, h5]
    rfl
  have hP4 : e4.hom ≫ ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjToBase)) =
      AlgebraicGeometry.Proj.toSpecCoeff
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) ≫
        S.isoSpec.inv :=
    ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjIsoProj_inv_relativeProjToBase))
  have hP3 : e3.hom ≫ AlgebraicGeometry.Proj.toSpecCoeff
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) =
      AlgebraicGeometry.Proj.toSpecZero
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≫
        Spec.map ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
          Utop) := by
    have hf : HomogeneousIdeal.irrelevant
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≤
        (HomogeneousIdeal.irrelevant
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤))).map hn :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective hn hLinv.surjective
    have hmap : e3.hom = AlgebraicGeometry.Proj.map hn hf := by
      simp only [e3, Iso.symm_hom, AlgebraicGeometry.Proj.mapIso_inv]
    rw [hmap, AlgebraicGeometry.Proj.toSpecCoeff_def, ← Category.assoc,
      Stacks.AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have hhom : CommRingCat.ofHom (hn.gradedZeroRingHom.comp
        (algebraMap Γ(S, ⊤)
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤) 0))) =
        (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
          Utop := by
      apply ConcreteCategory.hom_ext
      intro r
      exact hR r
    rw [hhom]
  have hP2 : e2.hom ≫ ((AlgebraicGeometry.Proj.toSpecZero
        ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≫
        Spec.map ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
          Utop)) ≫ S.isoSpec.inv) =
      (Stacks.SymGraded.freeProjectiveBundle n).toBase := by
    have hchart : (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
        (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
        (Utop : S.AffineZariskiSite)) ≫ (Stacks.SymGraded.freeProjectiveBundle n).toBase =
        (AlgebraicGeometry.Proj.toSpecZero
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≫
          Spec.map ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
            Utop)) ≫ S.isoSpec.inv := by
      show (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
          (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
          (Utop : S.AffineZariskiSite)) ≫
          Stacks.AlgebraicGeometry.RelativeProjGlue.relativeProjToBase
            (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra = _
      rw [Stacks.AlgebraicGeometry.RelativeProjGlue.chart_relativeProjToBase,
        Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.toBase]
      have hfrom : Utop.property.fromSpec = S.isoSpec.inv :=
        AlgebraicGeometry.IsAffineOpen.fromSpec_top
      rw [hfrom, ← Category.assoc]
      rfl
    have hid : e2.hom ≫ (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
        (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
        Utop) = 𝟙 _ :=
      Iso.inv_hom_id (asIso (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
        (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
        Utop))
    calc e2.hom ≫ ((AlgebraicGeometry.Proj.toSpecZero
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≫
          Spec.map ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra.strZero
            Utop)) ≫ S.isoSpec.inv)
        = e2.hom ≫ ((Stacks.AlgebraicGeometry.RelativeProjGlue.chart
            (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
            Utop) ≫ (Stacks.SymGraded.freeProjectiveBundle n).toBase) := by
          exact congrArg (e2.hom ≫ ·) hchart.symm
      _ = (Stacks.SymGraded.freeProjectiveBundle n).toBase :=
          (Category.assoc e2.hom _ _).symm.trans
            ((congrArg (· ≫ (Stacks.SymGraded.freeProjectiveBundle n).toBase) hid).trans
              (Category.id_comp _))
  have hP1 : e1.hom ≫ (Stacks.SymGraded.freeProjectiveBundle n).toBase =
      pullback.fst (terminal.from S)
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} n)) := by
    have h := Stacks.SymGraded.projectiveBundleIsoProjectiveSpace_hom_comp_fst (n := n) (X := S)
    calc e1.hom ≫ (Stacks.SymGraded.freeProjectiveBundle n).toBase
        = (Stacks.SymGraded.projectiveBundleIsoProjectiveSpace n).inv ≫
            ((Stacks.SymGraded.projectiveBundleIsoProjectiveSpace n).hom ≫
              pullback.fst (terminal.from S)
                (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} n))) := by
          show (Stacks.SymGraded.projectiveBundleIsoProjectiveSpace n).inv ≫
              (Stacks.SymGraded.freeProjectiveBundle n).toBase = _
          rw [h]
      _ = pullback.fst (terminal.from S)
            (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} n)) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hT2 : (Scheme.Modules.pullback e3.hom).obj
        (AlgebraicGeometry.Proj.twistingSheaf
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) 1) ≅
      AlgebraicGeometry.Proj.twistingSheaf
        ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) 1 := by
    have hf : HomogeneousIdeal.irrelevant
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) ≤
        (HomogeneousIdeal.irrelevant
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤))).map hn :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective hn hLinv.surjective
    have hmap : e3.hom = AlgebraicGeometry.Proj.map hn hf := by
      simp only [e3, Iso.symm_hom, AlgebraicGeometry.Proj.mapIso_inv]
    rw [hmap]
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (n + 1))) Γ(S, ⊤)) :=
      MvPolynomial.gradedAlgebra
    have hsurjTau : Function.Surjective
        (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop) :=
      fun y => ⟨(TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv F htop) y,
        htauHomInv y⟩
    have hsurjMid : Function.Surjective midInv := fun y => ⟨mid y, hmidInvMid y⟩
    have hfTau : HomogeneousIdeal.irrelevant
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) ≤
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, ⊤)
            ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj))).map
          (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurjTau
    have hfMid : HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, ⊤)
            ((Scheme.Modules.sectionsFunctor ⊤).obj F.obj)) ≤
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (n + 1))) Γ(S, ⊤))).map midInv :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurjMid
    refine AlgebraicGeometry.Proj.pullbackTwistingSheafIso hn hf
      (fun j => (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
        (midInv (MvPolynomial.X j))) ?_ ?_ 1
    · intro j
      exact (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop).map_mem
        (midInv.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j))
    · have hj : ∀ j : ULift.{0} (Fin (n + 1)),
          AlgebraicGeometry.Proj.basicOpen
              ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤))
              ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
                (midInv (MvPolynomial.X j))) =
            (AlgebraicGeometry.Proj.map
              (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop) hfTau) ⁻¹ᵁ
              ((AlgebraicGeometry.Proj.map midInv hfMid) ⁻¹ᵁ
                (AlgebraicGeometry.Proj.basicOpen
                  (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (n + 1))) Γ(S, ⊤))
                  (MvPolynomial.X j))) := by
        intro j
        rw [← AlgebraicGeometry.Proj.map_preimage_basicOpen,
          ← AlgebraicGeometry.Proj.map_preimage_basicOpen]
      show ⨆ j, AlgebraicGeometry.Proj.basicOpen
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤))
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom F htop)
            (midInv (MvPolynomial.X j))) = ⊤
      simp_rw [hj]
      rw [← AlgebraicGeometry.Scheme.Hom.preimage_iSup, ← AlgebraicGeometry.Scheme.Hom.preimage_iSup,
        AlgebraicGeometry.Proj.iSup_basicOpen_X_eq_top]
      simp
  have hT1 : (Scheme.Modules.pullback e4.hom).obj
        (((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjTwistingSheaf 1))) ≅
      AlgebraicGeometry.Proj.twistingSheaf
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.gradedSectionsGrading ⊤)) 1 := by
    have he4 : e4.hom =
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjCover.f Utop)) :=
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjIsoProj_inv))
    rw [he4]
    haveI : IsOpenImmersion
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjCover.f Utop)) :=
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.isOpenImmersion_relativeProjCover_f
        Utop))
    exact Iso.symm ((Scheme.Modules.restrictFunctorIsoPullback
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj.relativeProjCover.f
          Utop))).app _) ≪≫
      CategoryTheory.CommMon.restrictRelativeProjTwistingSheafIso
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj F).obj)) 1 Utop
  have hT3 : (Scheme.Modules.pullback e2.hom).obj
        (AlgebraicGeometry.Proj.twistingSheaf
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) 1) ≅
      Stacks.Tag01VMVeryAmple.twistOne (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n)) := by
    have ht3a : (Scheme.Modules.pullback
          ((Stacks.AlgebraicGeometry.RelativeProj.relativeProj
            (Stacks.Tag01VMRelativeVeryAmple.symAlgebra
              (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n)))).chart ⊤ htop)).obj
          (Stacks.Tag01VMVeryAmple.twistOne
            (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n))) ≅
        AlgebraicGeometry.Proj.twistingSheaf
          ((Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).grading ⊤) 1 := by
      exact Iso.symm ((Scheme.Modules.restrictFunctorIsoPullback _).app _) ≪≫
        Stacks.Tag01VMVeryAmple.twistOneChartIso
          (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n)) ⊤ htop ≪≫
        Classical.choice (HodgeAtoms.projTwistOne_stacks_tauCeti
          (((Stacks.Tag01VMRelativeVeryAmple.symAlgebra
            (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n))).grading ⊤)))
    exact (Scheme.Modules.pullback e2.hom).mapIso ht3a.symm ≪≫
      (Scheme.Modules.pullbackComp e2.hom _).app _ ≪≫
      (Scheme.Modules.pullbackCongr (Iso.inv_hom_id (asIso
        (Stacks.AlgebraicGeometry.RelativeProjGlue.chart
          (Stacks.SymGraded.freeSymGradedAlgebra (Stacks.SymGraded.coordIndex n)).toGradedAlgebra
          Utop)))).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _
  have hT4 : Nonempty ((Scheme.Modules.pullback e1.hom).obj
        (Stacks.Tag01VMVeryAmple.twistOne (Stacks.SymGraded.freeModule (Stacks.SymGraded.coordIndex n))) ≅
      Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S) := by
    obtain ⟨t4⟩ := Stacks.SymGraded.nonempty_pullback_projectiveSpaceTwistingSheaf_iso_twistOne n
      (Stacks.SymGraded.hasFreeBundleTwistOne S n)
    exact ⟨(Scheme.Modules.pullback e1.hom).mapIso t4.symm ≪≫
      (Scheme.Modules.pullbackComp e1.hom _).app _ ≪≫
      (Scheme.Modules.pullbackCongr (Iso.inv_hom_id (Stacks.SymGraded.projectiveBundleIsoProjectiveSpace n))).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _⟩
  refine ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4, ?_, ⟨?_⟩⟩
  · simp only [Iso.trans_hom, Category.assoc]
    rw [hP4, ← Category.assoc e3.hom, hP3, hP2, hP1]
  · exact (Scheme.Modules.pullbackCongr
        (f := (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).hom)
        (g := e1.hom ≫ e2.hom ≫ e3.hom ≫ e4.hom)
        (by simp only [Iso.trans_hom, Category.assoc])).app _ ≪≫
      Iso.symm ((Scheme.Modules.pullbackComp e1.hom _).app _) ≪≫
      (Scheme.Modules.pullback e1.hom).mapIso
        (Iso.symm ((Scheme.Modules.pullbackComp e2.hom _).app _) ≪≫
          (Scheme.Modules.pullback e2.hom).mapIso
            (Iso.symm ((Scheme.Modules.pullbackComp e3.hom e4.hom).app _) ≪≫
              (Scheme.Modules.pullback e3.hom).mapIso hT1 ≪≫ hT2) ≪≫ hT3) ≪≫ Classical.choice hT4

/-- An invertible sheaf whose underlying module is ample relative to a morphism in the
Stacks sense is relatively ample for that morphism in the sense of
`HodgeAtoms.IsSheafRelativelyAmple`. -/
private theorem isSheafRelativelyAmple_of_stacksRelativelyAmple {S W : Scheme.{0}}
    (w : W ⟶ S) [LocallyOfFiniteType w] (L : InvertibleSheaf W)
    [Stacks.Ample.IsInvertibleModule _ L.obj]
    (h : Stacks.RelativeAmple.IsRelativelyAmple w L.obj) :
    HodgeAtoms.IsSheafRelativelyAmple w L := by
  have hτ : ∀ d : ℕ, Nonempty (TauCeti.tensorPow L.obj d ≅
      Stacks.Ample.tensorPowModule W L.obj (d : ℤ)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨?_⟩
      rw [TauCeti.tensorPow_zero]
      exact (Stacks.Ample.tensorPowModuleZeroIso W L.obj).symm
    | succ k ih =>
      obtain ⟨ih⟩ := ih
      refine ⟨?_⟩
      rw [TauCeti.tensorPow_succ]
      exact MonoidalCategory.tensorIso
          (Stacks.Ample.tensorPowModuleOneIso W L.obj).symm ih ≪≫
        (Stacks.SheafInternalHom.tensorLeftIso W.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf W) _).app _ ≪≫
        Stacks.Ample.tensorPowModuleAddIso W L.obj 1 (k : ℤ) ≪≫
        eqToIso (congrArg (Stacks.Ample.tensorPowModule W L.obj)
          (show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring))
  have hpb : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (M : InvertibleSheaf Y) (d : ℕ),
      Nonempty ((InvertibleSheaf.pullback f).obj (TauCeti.tensorPow M d) ≅
        TauCeti.tensorPow ((InvertibleSheaf.pullback f).obj M) d) := by
    intro X Y f M d
    induction d with
    | zero =>
      refine ⟨?_⟩
      rw [TauCeti.tensorPow_zero, TauCeti.tensorPow_zero]
      exact (InvertibleSheaf.pullback f).mapIso
          (InvertibleSheaf.trivialIsoTensorUnit Y).symm ≪≫
        ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
          (show ((InvertibleSheaf.pullback f).obj (InvertibleSheaf.trivial Y)).obj ≅
            (InvertibleSheaf.trivial X).obj from InvertibleSheaf.pullbackTrivialObjIso f) ≪≫
        InvertibleSheaf.trivialIsoTensorUnit X
    | succ k ih =>
      obtain ⟨ih⟩ := ih
      refine ⟨?_⟩
      rw [TauCeti.tensorPow_succ, TauCeti.tensorPow_succ]
      exact (InvertibleSheaf.pullback f).mapIso
          (InvertibleSheaf.tensorProductIsoTensor M (TauCeti.tensorPow M k)).symm ≪≫
        InvertibleSheaf.pullbackTensorProductIso f M (TauCeti.tensorPow M k) ≪≫
        InvertibleSheaf.tensorProductCongrRight ih ≪≫
        InvertibleSheaf.tensorProductIsoTensor _ _
  rw [HodgeAtoms.isSheafRelativelyAmple_iff]
  obtain ⟨ι, V, hVaff, hcover, hd⟩ :=
    Stacks.AmplePowerImmersionCover.exists_affine_cover_eventually_hasImmersionTwistOver_of_isRelativelyAmple
      w L.obj h
  refine ⟨h.quasiCompact, fun s => ?_⟩
  have hs : s ∈ ⨆ j, V j := by
    rw [hcover]
    exact TopologicalSpace.Opens.mem_top s
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hs
  obtain ⟨d₀, hd₀, hdimm⟩ := hd j
  obtain ⟨n, i, himm, hover, ⟨eiso⟩⟩ := hdimm d₀ le_rfl
  haveI : IsAffine (V j).toScheme := hVaff j
  haveI : IsImmersion i := himm
  obtain ⟨e, heover, ⟨etwist⟩⟩ :=
    projectiveSpaceOverIsoRelativeProjTwist (S := (V j).toScheme) n
  obtain ⟨hτd⟩ := hτ d₀
  obtain ⟨hπ⟩ := hpb (w ⁻¹ᵁ V j).ι L d₀
  obtain ⟨emod⟩ : Nonempty ((Stacks.RingedSpaceModuleAdjunction.modulePullback
        ((w ⁻¹ᵁ V j).ι.toLRSHom.toShHom)).obj
        (Stacks.Ample.tensorPowModule W L.obj (d₀ : ℤ)) ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback (w ⁻¹ᵁ V j).ι).obj L) d₀).obj) := by
    refine ⟨(Stacks.AlgebraicGeometry.modulePullbackIsoSchemePullback (w ⁻¹ᵁ V j).ι).app _ ≪≫
      (Scheme.Modules.pullback (w ⁻¹ᵁ V j).ι).mapIso hτd.symm ≪≫ ?_⟩
    rw [← InvertibleSheaf.tensorPow_obj, ← InvertibleSheaf.pullback_obj_obj]
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso hπ
  refine ⟨V j, hj, d₀, by omega,
    TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free (V j).toScheme (ULift (Fin (n + 1))),
    ⟨inferInstance, inferInstance⟩, i ≫ e.hom, inferInstance, ?_, ⟨?_⟩⟩
  · rw [Category.assoc, heover]
    exact hover
  · exact emod.symm ≪≫ eiso ≪≫
      ((Scheme.Modules.pullback i).mapIso etwist).symm ≪≫
      (Scheme.Modules.pullbackComp i e.hom).app _

/-- The ambient tensor product, read as a tensor product of pullbacks of modules, is ample
relative to the structure morphism in the Stacks sense. -/
private theorem ambientTensorStacksRelativelyAmple {B : Scheme.{0}} (e : ℕ) (Y : Over B)
    [IsGrothendieckProjective Y.hom]
    (A : InvertibleSheaf Y.left)
    [Stacks.Ample.IsInvertibleModule _ (relativeProjectiveO1 B e).obj]
    [Stacks.Ample.IsInvertibleModule _ A.obj]
    (hA : (LineBundleClass.mk A).IsAmple) :
    let P := relativeProjectiveE B e
    let O1 := relativeProjectiveO1 B e
    let q := pullback.fst P.hom Y.hom
    let s := pullback.snd P.hom Y.hom
    let w := q ≫ P.hom
    Stacks.RelativeAmple.IsRelativelyAmple w
      (Stacks.RelativeVeryAmple.tensorModules _
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).obj O1.obj)
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback s.toLRSHom.toShHom).obj A.obj)) := by
  dsimp only
  have hO1 : Stacks.RelativeAmple.IsRelativelyAmple (relativeProjectiveE B e).hom
      (relativeProjectiveO1 B e).obj := by
    have hTau : (LineBundleClass.mk (relativeProjectiveO1 B e)).IsRelativelyAmple
        (relativeProjectiveE B e).hom := by
      refine ⟨fun V hV => ?_⟩
      let F := relativeProjectiveCarrier B e
      haveI : F.IsQuasicoherent :=
        (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B
          (ULift.{0} (Fin (e + 1)))).property
      let G := projectiveBundleGluingData F
      let U : B.directedAffineCover.I₀ := ⟨V, hV⟩
      haveI : IsOpenImmersion (colimit.ι G.functor U) := G.cover.map_prop U
      have hspec := Classical.choose_spec (relativeProjectiveE_package B e).2.2 U
      obtain ⟨eiso⟩ := hspec
      have hb : Module.Basis (Fin (e + 1)) Γ(B, V) Γ(F, V) :=
        (TauCeti.SheafOfModules.freeBasis (R := B.sheaf)
          (ULift.{0} (Fin (e + 1))) (Opposite.op V)).reindex Equiv.ulift
      haveI : Module.Finite Γ(B, V) Γ(F, V) := Module.Finite.of_basis hb
      haveI : IsProper (affineProjectiveBundle.π Γ(B, V) Γ(F, V)) :=
        affineProjectiveBundle.isProper_π
      haveI : CompactSpace ↥(AlgebraicGeometry.Proj
          (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V))) :=
        QuasiCompact.compactSpace_of_compactSpace
          (affineProjectiveBundle.π Γ(B, V) Γ(F, V))
      have hf : ∀ m : Γ(F, V), SymmetricAlgebra.ι Γ(B, V) Γ(F, V) m ∈
          _root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V) 1 := by
        intro m
        show SymmetricAlgebra.ι _ _ m ∈
          (LinearMap.range (SymmetricAlgebra.ι Γ(B, V) Γ(F, V))) ^ 1
        rw [pow_one]
        exact ⟨m, rfl⟩
      have hproj0 : GradedRing.projZeroRingHom
            (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V)) =
          (algebraMap Γ(B, V) (SymmetricAlgebra Γ(B, V) Γ(F, V))).comp
            ((SymmetricAlgebra.algebraMapInv :
              SymmetricAlgebra Γ(B, V) Γ(F, V) →ₐ[Γ(B, V)] Γ(B, V)) :
            SymmetricAlgebra Γ(B, V) Γ(F, V) →+* Γ(B, V)) := by
        ext m
        · rw [RingHom.comp_apply, GradedRing.projZeroRingHom_apply,
            DirectSum.decompose_of_mem_same _ (SetLike.algebraMap_mem_graded _ _)]
          simp [SymmetricAlgebra.algebraMap_leftInverse Γ(F, V) m]
        · simp [DirectSum.decompose_of_mem_ne _ (hf m) one_ne_zero,
            SymmetricAlgebra.algebraMapInv_ι]
      have hirrKer : (HomogeneousIdeal.irrelevant
            (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V))).toIdeal =
          RingHom.ker (SymmetricAlgebra.algebraMapInv :
            SymmetricAlgebra Γ(B, V) Γ(F, V) →ₐ[Γ(B, V)] Γ(B, V)) := by
        ext p
        rw [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker, RingHom.mem_ker,
          hproj0, RingHom.comp_apply,
          map_eq_zero_iff _ (SymmetricAlgebra.algebraMap_leftInverse Γ(F, V)).injective,
          RingHom.coe_coe]
      have hirr : (HomogeneousIdeal.irrelevant
            (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V))).toIdeal =
          Ideal.span (Set.range (SymmetricAlgebra.ι Γ(B, V) Γ(F, V))) := by
        let J := Ideal.span (Set.range (SymmetricAlgebra.ι Γ(B, V) Γ(F, V)))
        let q := Ideal.Quotient.mkₐ Γ(B, V) J
        let ε : SymmetricAlgebra Γ(B, V) Γ(F, V) →ₐ[Γ(B, V)] Γ(B, V) :=
          SymmetricAlgebra.algebraMapInv
        let η := (Algebra.ofId Γ(B, V) (_ ⧸ J)).comp ε
        have hgen (i : Γ(F, V)) : q (SymmetricAlgebra.ι Γ(B, V) Γ(F, V) i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        have hq : q = η := by
          apply SymmetricAlgebra.algHom_ext
          apply LinearMap.ext_on_range
            (show Submodule.span Γ(B, V) (Set.range (id : Γ(F, V) → Γ(F, V))) = ⊤ by simp)
          intro i
          change q (SymmetricAlgebra.ι Γ(B, V) Γ(F, V) (id i)) =
            η (SymmetricAlgebra.ι Γ(B, V) Γ(F, V) (id i))
          dsimp only [η, ε]
          rw [hgen, AlgHom.comp_apply, SymmetricAlgebra.algebraMapInv_ι, map_zero]
        rw [hirrKer]
        refine le_antisymm (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
          (Ideal.span_le.mpr ?_)
        · have ha' : ε a = 0 := RingHom.mem_ker.mp ha
          rw [← Ideal.Quotient.mkₐ_eq_mk Γ(B, V) J]
          simpa only [q, η, AlgHom.comp_apply, ha', map_zero] using DFunLike.congr_fun hq a
        · rintro _ ⟨i, rfl⟩
          exact RingHom.mem_ker.mpr (SymmetricAlgebra.algebraMapInv_ι i)
      have hcover : ⨆ m : Γ(F, V), Proj.basicOpen
          (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V))
          (SymmetricAlgebra.ι Γ(B, V) Γ(F, V) m) = ⊤ :=
        Proj.iSup_basicOpen_eq_top _ _ hirr.le
      have htw := AlgebraicGeometry.Proj.isAmple_twistingSheaf
        (𝒜 := _root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V))
        (SymmetricAlgebra.ι Γ(B, V) Γ(F, V)) hf hcover Nat.one_pos
      have hchart : (LineBundleClass.pullback (colimit.ι G.functor U)
          (LineBundleClass.mk (relativeProjectiveO1 B e))).IsAmple := by
        have hclass : LineBundleClass.mk
            ((InvertibleSheaf.pullback (colimit.ι G.functor U)).obj
              (relativeProjectiveO1 B e)) =
            LineBundleClass.mk ⟨Proj.twistingSheaf
              (_root_.SymmetricAlgebra.grading Γ(B, V) Γ(F, V)) 1,
              AlgebraicGeometry.Proj.isInvertible_twistingSheaf_of_iSup_eq_top
                (SymmetricAlgebra.ι Γ(B, V) Γ(F, V)) hf hcover 1⟩ :=
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr
            ⟨((Scheme.Modules.restrictFunctorIsoPullback (colimit.ι G.functor U)).app
              (relativeProjectiveO1 B e).obj).symm ≪≫ eiso⟩
        have hmk2 : (LineBundleClass.mk
            ((InvertibleSheaf.pullback (colimit.ι G.functor U)).obj
              (relativeProjectiveO1 B e))).IsAmple := by
          rw [hclass]
          exact htw
        exact (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk
          (colimit.ι G.functor U) (relativeProjectiveO1 B e)).symm ▸ hmk2
      haveI : IsOpenImmersion (B.directedAffineCover.f U) := by
        show IsOpenImmersion V.ι
        infer_instance
      have hfU : (B.directedAffineCover.f U).opensRange = V := by
        apply TopologicalSpace.Opens.coe_inj.mp
        rw [AlgebraicGeometry.Scheme.Hom.coe_opensRange]
        show Set.range (V.ι) = (V : Set B)
        exact AlgebraicGeometry.Scheme.Opens.range_ι V
      have hrange : (relativeProjectiveE B e).hom ⁻¹ᵁ V =
          (colimit.ι G.functor U).opensRange := by
        have h1 := G.toBase_preimage_eq_opensRange_ι U
        rw [hfU] at h1
        exact h1
      have hrangeEq : Set.range (((relativeProjectiveE B e).hom ⁻¹ᵁ V).ι) =
          Set.range (colimit.ι G.functor U) := by
        rw [← AlgebraicGeometry.Scheme.Hom.coe_opensRange,
          ← AlgebraicGeometry.Scheme.Hom.coe_opensRange, ← hrange,
          AlgebraicGeometry.Scheme.Opens.opensRange_ι]
        rfl
      let epre := @IsOpenImmersion.isoOfRangeEq _ _ _
        ((relativeProjectiveE B e).hom ⁻¹ᵁ V).ι (colimit.ι G.functor U)
        inferInstance (G.cover.map_prop U) hrangeEq
      have hfac : epre.hom ≫ (colimit.ι G.functor U) =
          ((relativeProjectiveE B e).hom ⁻¹ᵁ V).ι :=
        @IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
          ((relativeProjectiveE B e).hom ⁻¹ᵁ V).ι (colimit.ι G.functor U)
          inferInstance (G.cover.map_prop U) hrangeEq
      rw [← hfac]
      exact (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp epre.hom
        (colimit.ι G.functor U)
        (LineBundleClass.mk (relativeProjectiveO1 B e))) ▸
        (TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pullback_iff_of_isIso
          epre.hom _).mpr hchart
    refine ⟨hTau.quasiCompact, fun V hV => ?_⟩
    have hm := hTau.isAmple_pullback V hV
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk] at hm
    haveI : Stacks.Ample.IsInvertibleModule _
        ((InvertibleSheaf.pullback ((relativeProjectiveE B e).hom ⁻¹ᵁ V).ι).obj
          (relativeProjectiveO1 B e)).obj :=
      HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
    exact stacksIsAmple_of_tauCetiIsAmple _ hm
  have hArel : Stacks.RelativeAmple.IsRelativelyAmple Y.hom A.obj := by
    refine ⟨inferInstance, fun V hV => ?_⟩
    haveI : CompactSpace (Y.hom ⁻¹ᵁ V).toScheme :=
      isCompact_iff_compactSpace.mp
        (AlgebraicGeometry.quasiCompact_iff_forall_isAffineOpen.mp inferInstance V hV)
    exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr
      (Stacks.AmpleRestrict.modulesIsAmple_pullbackModule_ι (Y.hom ⁻¹ᵁ V) A.obj
        (stacksIsAmple_of_tauCetiIsAmple A hA))
  exact Stacks.AmpleExternalTensor.isRelativelyAmple_tensorModules_of_isPullback
    (relativeProjectiveE B e).hom Y.hom (relativeProjectiveO1 B e).obj A.obj
    (IsPullback.of_hasPullback _ _) hO1 hArel

/-- On the product of relative projective `e`-space with a projective scheme over the
same base, the tensor product of the pullback of the degree-one twist and the pullback
of an ample invertible sheaf on the second factor is relatively ample over the base. -/
@[blueprint "hilbert_graph_ambient_tensor_relatively_ample"]
theorem ambientTensorRelativelyAmple {B : Scheme.{0}} (e : ℕ) (Y : Over B)
    [IsGrothendieckProjective Y.hom]
    (A : InvertibleSheaf Y.left) (_hA : (LineBundleClass.mk A).IsAmple) :
    let P := relativeProjectiveE B e
    let O1 := relativeProjectiveO1 B e
    let q := pullback.fst P.hom Y.hom
    let w := q ≫ P.hom
    let L₁ := (InvertibleSheaf.pullback q).obj O1
    let L₂ := (InvertibleSheaf.pullback (pullback.snd P.hom Y.hom)).obj A
    HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂) := by
  dsimp only
  haveI : Stacks.Ample.IsInvertibleModule _ (relativeProjectiveO1 B e).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  haveI : Stacks.Ample.IsInvertibleModule _ A.obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  haveI : Stacks.Ample.IsInvertibleModule _
      (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst (relativeProjectiveE B e).hom Y.hom)).obj
          (relativeProjectiveO1 B e))
        ((InvertibleSheaf.pullback (pullback.snd (relativeProjectiveE B e).hom Y.hom)).obj
          A)).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  haveI : IsGrothendieckProjective (relativeProjectiveE B e).hom :=
    (relativeProjectiveE_package B e).1
  haveI : LocallyOfFinitePresentation (relativeProjectiveE B e).hom :=
    (relativeProjectiveE_package B e).2.1
  haveI : LocallyOfFiniteType
      (pullback.fst (relativeProjectiveE B e).hom Y.hom ≫ (relativeProjectiveE B e).hom) :=
    inferInstance
  refine isSheafRelativelyAmple_of_stacksRelativelyAmple _ _ ?_
  have hstacks := ambientTensorStacksRelativelyAmple e Y A _hA
  dsimp only at hstacks
  obtain ⟨hqc, hamp⟩ := (Stacks.RelativeAmple.isRelativelyAmple_iff _ _).mp hstacks
  refine (Stacks.RelativeAmple.isRelativelyAmple_iff _ _).mpr ⟨hqc, fun V hV => ?_⟩
  let eiso : (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst (relativeProjectiveE B e).hom Y.hom)).obj
          (relativeProjectiveO1 B e))
        ((InvertibleSheaf.pullback (pullback.snd (relativeProjectiveE B e).hom Y.hom)).obj
          A)).obj ≅
      Stacks.RelativeVeryAmple.tensorModules _
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback
          (pullback.fst (relativeProjectiveE B e).hom Y.hom).toLRSHom.toShHom).obj
          (relativeProjectiveO1 B e).obj)
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback
          (pullback.snd (relativeProjectiveE B e).hom Y.hom).toLRSHom.toShHom).obj A.obj) :=
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      MonoidalCategory.tensorIso
        ((Stacks.AlgebraicGeometry.modulePullbackIsoSchemePullback
          (pullback.fst (relativeProjectiveE B e).hom Y.hom)).symm.app
          (relativeProjectiveO1 B e).obj)
        ((Stacks.AlgebraicGeometry.modulePullbackIsoSchemePullback
          (pullback.snd (relativeProjectiveE B e).hom Y.hom)).symm.app A.obj) ≪≫
      (Stacks.SheafInternalHom.tensorLeftIso _
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf _) _).app _
  exact Stacks.AmpleThickeningLimit.isAmple_of_iso'
    ((Stacks.RingedSpaceModuleAdjunction.modulePullback
      ((pullback.fst (relativeProjectiveE B e).hom Y.hom ≫ (relativeProjectiveE B e).hom)
        ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso eiso.symm) (hamp V hV)

end HodgeAtoms.HilbertGraph
