module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_monoidal
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.RelativeProj.Map
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A test point `x` of `P(F)` over a scheme `T` lies in the zero substack `Zθ` of the section `θ`
if and only if the scheme-level composite `𝒪(-1)_x → F_x → L_x` vanishes. -/
theorem projectiveBundleGeometryD_mem_zeroSubstack_iff
    {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ}
    (F L : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (qL : F.carrier ⟶ L.carrier)
    (hPdm : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (T : Scheme.{u})
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj ⟨op T⟩) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let P := stackProjectiveBundleStack Y hY F_et hF_et
    let p := stackProjectiveBundleProj Y hY F_et hF_et
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
    let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale taut.line)
    let pL_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback p.left L))
    let homLine := (ihom Ominus1_comm).obj pL_comm
    let tautComp : Ominus1_comm ⟶ pL_comm :=
      toCommP.map (stackFiniteLocallyFree_toEtaleMap
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL))
    let θ : 𝟙_ _ ⟶ homLine := MonoidalClosed.curry' tautComp
    let hHomLF := projectiveBundleGeometryD_homLine_isFiniteLocallyFree hPdm
      taut.line (stackFiniteLocallyFree_pullback p.left L) 1 1 taut.line_rank_eq
      (fun z t => hL ((Pseudofunctor.CoGrothendieck.map p.left).obj z) t)
    (locallyFreeSectionZeroSubstack hPdm homLine hHomLF θ).objects.prop ⟨op T⟩ x ↔
      stackFiniteLocallyFree_pullbackHom
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) ⟨T, x⟩ = 0 := by
  intro F_et hF_et P p taut toCommP Ominus1_comm pL_comm homLine tautComp θ hHomLF
  rw [locallyFreeSectionZeroSubstack_objects_prop]
  let z : P.X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let φ := inducedEtaleRingedToposMorphism (projectiveBundlePoint z) hPdm
    (schemeStack_isDeligneMumford T)
  let pb := Sheaf.modulePullback (structureSheafCommRing P.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ
  letI : pb.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal
    (structureSheafCommRing P.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ
  haveI : pb.IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (structureSheafCommRing P.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ).isLeftAdjoint
  haveI : pb.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks P.X.toSchPseudofunctor
  have hO1_flf := etaleModuleHasRank_comm_isFiniteLocallyFree hPdm taut.line 1 taut.line_rank_eq
  haveI : Ominus1_comm.IsLocallyFree := hO1_flf.1
  haveI : Ominus1_comm.IsFinitePresentation := hO1_flf.2
  haveI : Ominus1_comm.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation Ominus1_comm
  haveI : homLine.IsLocallyFree := hHomLF.1
  haveI : homLine.IsFinitePresentation := hHomLF.2
  haveI : homLine.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation homLine
  haveI : IsIso ((TauCeti.dualTensorIhom Ominus1_comm).app Ominus1_comm) := by
    haveI := HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree _ Ominus1_comm hO1_flf
    infer_instance
  haveI : IsIso ((TauCeti.dualTensorIhom homLine).app homLine) := by
    haveI := HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree _ homLine hHomLF
    infer_instance
  have h1 : pb.map (Abelian.image.ι
      ((MonoidalClosed.pre θ).app (𝟙_ _) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.X.toSchPseudofunctor)))).hom)) = 0 ↔
      pb.map tautComp = 0 :=
    monoidal_pullback_zero_iff_uncurry pb tautComp
  exact h1.trans (etalePullback_toEtaleMap_eq_zero_iff P hPdm taut.line_rank_eq
    (fun w t => hL ((Pseudofunctor.CoGrothendieck.map p.left).obj w) t)
    (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) z)

end HodgeAtoms.Stack
