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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_free

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inclusion composite against the degree-one quotient on `P(E)`. -/
theorem schemeTautologicalIncl_comp_eq_zero_iff_degreeOne {T : Scheme.{u}} {E L : FiniteLocallyFreeSheaf T} (qE : E ⟶ L)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T) :
    (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s (Scheme.Modules.projectiveBundleπ
        ((dualQuasicoherent E).obj : T.Modules))).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj ≫ qE.hom = 0 ↔
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ
        ((dualQuasicoherent E).obj : T.Modules))).map (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom ≫
        schemeDegreeOneQuotient E) = 0 := by
  obtain ⟨inclf, Qf, codIso, a, b, c⟩ := schemeTautologicalIncl_flf E
  have h1 := @incl_comp_eq_zero_iff_quotient T
    (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) s hs E L qE
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E)))
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E)))
  specialize h1 inclf
  specialize h1 Qf
  specialize h1 codIso
  specialize h1 (schemeTautologicalIncl E)
  specialize h1 a
  specialize h1 (schemeDegreeOneQuotient E)
  have h2 := h1 b
  refine h2 ?_
  with_reducible exact c

end HodgeAtoms.Stack
