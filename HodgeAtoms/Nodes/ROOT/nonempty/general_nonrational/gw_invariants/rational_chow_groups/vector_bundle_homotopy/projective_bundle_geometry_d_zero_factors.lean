module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_factors_free

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over free sheaves: `f ≫ g` vanishes iff the module form of its tail does. -/
private theorem flf_comp_eq_zero_iff_tail {U : Scheme.{u}} {A B C E : FiniteLocallyFreeSheaf U}
    {M N₁ N₂ N₃ : U.Modules} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (hfg : h = f ≫ g)
    (pM : A.obj = M) (j : M ⟶ N₁) (k₁ : N₁ ⟶ N₂) (k₂ : N₂ ⟶ N₃) (k₃ : N₃ ⟶ E.obj) (e : E ⟶ B)
    (hf : f.hom = eqToHom pM ≫ j ≫ k₁ ≫ k₂ ≫ k₃ ≫ e.hom) :
    h = 0 ↔ j ≫ k₁ ≫ k₂ ≫ k₃ ≫ (e ≫ g).hom = 0 := by
  subst hfg
  subst pM
  have h1 : (f ≫ g).hom = j ≫ k₁ ≫ k₂ ≫ k₃ ≫ (e ≫ g).hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom, hf, ObjectProperty.FullSubcategory.comp_hom]
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← h1]
  exact ⟨fun h0 => congrArg (·.hom) h0, fun h0 => ObjectProperty.hom_ext _ h0⟩

/-- Step 1: the point value of the tautological composite, on the scheme. -/
theorem pullbackHom_tautComp_eq_zero_iff
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X) {ρ : ℕ}
    (F L : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (qL : F.carrier ⟶ L.carrier)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let p := stackProjectiveBundleProj Y hY F_et hF_et
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let x := stackProjTestPoint Y hY F_et hF_et y
    let s := stackProjTestSection Y hY F_et hF_et y
    let E : FiniteLocallyFreeSheaf y.base :=
      projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint x)
    let Lx : FiniteLocallyFreeSheaf y.base := L.pullback x
    let qE : E ⟶ Lx := (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom ≫
      stackFiniteLocallyFree_pullbackHom qL x
    stackFiniteLocallyFree_pullbackHom
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) y = 0 ↔
      (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp s.1
          (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y.base.Modules))).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr s.2).hom.app E.obj ≫
        (Scheme.Modules.pullbackId y.base).hom.app E.obj ≫ qE.hom = 0 := by
  intro F_et hF_et p taut x s E Lx qE
  have hfg : stackFiniteLocallyFree_pullbackHom
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) y =
      stackFiniteLocallyFree_pullbackHom taut.inclusion y ≫
        stackFiniteLocallyFree_pullbackHom qL x :=
    (stackFiniteLocallyFree_pullbackHom_comp taut.inclusion
      (stackFiniteLocallyFree_pullbackMap p.left qL) y).trans
      (congrArg (stackFiniteLocallyFree_pullbackHom taut.inclusion y ≫ ·)
        (stackFiniteLocallyFree_pullbackHom_pullbackMap p.left qL y))
  exact flf_comp_eq_zero_iff_tail (U := y.base) (E := E) _ _ _ hfg
    (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 _) _ _ _ _
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom
    (stackFiniteLocallyFree_pullbackHom_tautInclusion Y hY F hF y)

/-- A test-scheme point `y` of `P(F)` lies in the zero substack `Zθ` if and only if its section
`s` factors through `stackProjTestSameBaseMap` (uniquely, since the latter is a monomorphism). -/
theorem stackProjTestSameBaseMap_section_factors_iff
    {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = ρ - 1)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (hPdm : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let F'_et := stackFiniteLocallyFree_toEtale F'
    let hF'_et := stackFiniteLocallyFree_toEtale_hasRank hY F' (ρ - 1) hF'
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
    let x := stackProjTestPoint Y hY F_et hF_et y
    let s := stackProjTestSection Y hY F_et hF_et y
    (locallyFreeSectionZeroSubstack hPdm homLine hHomLF θ).objects.prop ⟨op y.base⟩ y.fiber ↔
      ∃ s' : y.base ⟶ (projectiveBundleTestDual hY F'_et hF'_et x).obj.projectiveBundle,
        s' ≫ (projectiveBundleTestDual hY F'_et hF'_et x).obj.projectiveBundleπ = 𝟙 y.base ∧
        s' ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi x = s.1 := by
  intro F_et hF_et F'_et hF'_et P p taut toCommP Ominus1_comm pL_comm homLine tautComp θ hHomLF x s
  obtain ⟨-, -, hdual_comp, hdual_se⟩ :=
    stackFiniteLocallyFree_shortExact_pullback Y hY hρ F' F L hF' hF hL iF qL hcomp hexact x
  exact (projectiveBundleGeometryD_mem_zeroSubstack_iff Y hY F L hF hL qL hPdm y.base y.fiber).trans
    ((pullbackHom_tautComp_eq_zero_iff Y hY F L hF qL y).trans
      (schemeTautologicalIncl_comp_eq_zero_iff_section_factors
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x)
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F' hF' x)
        (stackFiniteLocallyFree_pullbackHom iF x) (stackFiniteLocallyFree_pullbackHom qL x)
        hdual_comp hdual_se (stackProjTestSameBaseTheta Y hY F hF F' hF' iF x)
        (stackProjTestSameBaseTheta_apply Y hY F hF F' hF' iF x) _
        (stackProjTestSameBaseMap_apply Y hY F hF F' hF' iF hEpi x) s.1 s.2))

end HodgeAtoms.Stack
