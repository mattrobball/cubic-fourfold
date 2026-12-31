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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_b

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The relative-`Proj` form against the universal quotient, for a free sheaf and a free map. -/
private theorem relProjDegreeOneQuotient_comp_eq_zero_iff_universal {S T : Scheme.{u}} (D : QuasicoherentSheaf T) {N : T.Modules}
    (k : N ⟶ D.obj) (t : S ⟶ ((gradedSymmetricAlgebra T).obj D).obj.relativeProj) :
    (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).map k ≫
        relProjDegreeOneQuotient D) = 0 ↔
    (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T D.obj)).map k ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T D.obj) = 0 := by
  rw [relProjDegreeOneQuotient_def]
  exact Iff.rfl

/-- The scheme-level pullback of the tautological composite `𝒪(-1) → π^* E → π^* L` along a
section `s : T ⟶ P(E)` vanishes if and only if the dual pullback
`s_rel^* (π_rel^* qE^∨ ≫ universalQuotient)` vanishes on `projectiveBundle T E^∨`. -/
theorem schemeTautologicalIncl_comp_eq_zero_iff_relProj
    {T : Scheme.{u}} {E L : FiniteLocallyFreeSheaf T} (qE : E ⟶ L)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T) :
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)
    let e := projectiveBundleIsoRelativeProj (dualQuasicoherent E)
    let s_rel := s ≫ e.hom
    let π_rel := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T E.dual.obj
    (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj ≫ qE.hom = 0 ↔
    (Scheme.Modules.pullback s_rel).map
      ((Scheme.Modules.pullback π_rel).map (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T E.dual.obj) = 0 := by
  exact (schemeTautologicalIncl_comp_eq_zero_iff_degreeOne qE s hs).trans ((schemeDegreeOneQuotient_comp_eq_zero_iff_relProj E _ s).trans
    (relProjDegreeOneQuotient_comp_eq_zero_iff_universal (dualQuasicoherent E) (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom _))

end HodgeAtoms.Stack
