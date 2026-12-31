module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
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

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism isomorphic, on both sides, to a closed immersion is a monomorphism. -/
private theorem mono_of_isClosedImmersion_transport {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    (e' : X ≅ X') (e : Y ≅ Y') (m : X' ⟶ Y') (hm : AlgebraicGeometry.IsClosedImmersion m)
    (h : e'.hom ≫ m = f ≫ e.hom) : Mono f := by
  have : Mono m := inferInstance
  have h2 : Mono (f ≫ e.hom) := by rw [← h]; exact mono_comp _ _
  exact mono_of_mono f e.hom

/-- The pointwise projective-bundle inclusion `stackProjTestSameBaseMap` is a monomorphism. -/
theorem stackProjTestSameBaseMap_mono {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ r' : ℕ}
    (F F' : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    Mono (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi x) := by
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let F'_et := stackFiniteLocallyFree_toEtale F'
  let hF'_et := stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'
  let D : QuasicoherentSheaf x.base :=
    ⟨(projectiveBundleTestDual hY F_et hF_et x).obj,
      projectiveBundleTestDual_quasiCoherent hY F_et hF_et x⟩
  let D' : QuasicoherentSheaf x.base :=
    ⟨(projectiveBundleTestDual hY F'_et hF'_et x).obj,
      projectiveBundleTestDual_quasiCoherent hY F'_et hF'_et x⟩
  let θ := stackProjTestSameBaseTheta Y hY F hF F' hF' iF x
  obtain ⟨hθEpi, happ⟩ := stackProjTestSameBaseMap_apply Y hY F hF F' hF' iF hEpi x
  haveI hθ' : Epi ((Scheme.Modules.pullbackId x.base).hom.app D.obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom) := hθEpi
  have hinvEpi : Epi ((Scheme.Modules.pullbackId x.base).inv.app D.obj) :=
    @IsIso.epi_of_iso _ _ _ _ ((Scheme.Modules.pullbackId x.base).inv.app D.obj)
      ((Scheme.Modules.pullbackId x.base).app D.obj).isIso_inv
  have htrans := @projectiveBundleMap_relativeProjMap_transport x.base D D'
    ((Scheme.Modules.pullbackId x.base).hom.app D.obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom) hθEpi
  exact mono_of_isClosedImmersion_transport _ (projectiveBundleIsoRelativeProj D')
    (projectiveBundleIsoRelativeProj D) _
    (@TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isClosedImmersion_mapOfEpi
      x.base D D' _ (epi_comp' hinvEpi hθ'))
    (htrans.trans (congrArg (· ≫ (projectiveBundleIsoRelativeProj D).hom) happ.symm))

end HodgeAtoms.Stack
