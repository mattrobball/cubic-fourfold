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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_factor

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over a free scheme: the tautological composite vanishes along `s` iff `s` factors through any
map `m` that corresponds to `mapOfEpi u` on the relative `Proj`. -/
private theorem section_factors_iff_of_dual_shortExact {T : Scheme.{u}} {E E' L : FiniteLocallyFreeSheaf T}
    (qE : E ⟶ L) (u : E.dual.obj ⟶ E'.dual.obj)
    (hku : (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom ≫ u = 0)
    (hex : (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom u hku).ShortExact)
    (hu : Epi (X := (⟨E.dual.obj, inferInstance⟩ : QuasicoherentSheaf T).obj)
      (Y := (⟨E'.dual.obj, inferInstance⟩ : QuasicoherentSheaf T).obj) u)
    (m : Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules) ⟶
      Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hm : (projectiveBundleIsoRelativeProj (dualQuasicoherent E')).hom ≫
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
          (F := ⟨E.dual.obj, inferInstance⟩) (G := ⟨E'.dual.obj, inferInstance⟩) u =
      m ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T) :
    (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s (Scheme.Modules.projectiveBundleπ
        ((dualQuasicoherent E).obj : T.Modules))).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj ≫ qE.hom = 0 ↔
    ∃ s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules),
      s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T ∧
      s' ≫ m = s := by
  have hb := projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent E)
  have hb' := projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent E')
  have hs_rel : (s ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom) ≫
      TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T E.dual.obj = 𝟙 T :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hb).trans hs)
  refine (schemeTautologicalIncl_comp_eq_zero_iff_relProj qE s hs).trans
    ((projectiveBundle_section_factors_mapOfEpi_iff _ u hku hex _ hs_rel).symm.trans ?_)
  constructor
  · rintro ⟨r, hr, hfac⟩
    refine ⟨r ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E')).inv, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans
        ((congrArg (r ≫ ·) ((Iso.inv_comp_eq _).mpr hb'.symm)).trans hr)
    · refine (cancel_mono (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom).mp ?_
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun z => r ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E')).inv ≫ z)
          hm.symm).trans ((congrArg (r ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans hfac)))
  · rintro ⟨r, hr, hfac⟩
    refine ⟨r ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E')).hom, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hb').trans hr)
    · refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom) hfac)))

/-- A short exact sequence moved along isomorphisms of its middle and last terms. -/
private theorem shortExact_transport {C : Type*} [Category C] [Preadditive C] {K B G B' G' : C}
    (k : K ⟶ B) (v : B ⟶ G) (h : k ≫ v = 0) (hse : (ShortComplex.mk k v h).ShortExact)
    (β : B ≅ B') (γ : G ≅ G') (k' : K ⟶ B') (v' : B' ⟶ G') (hk : k' = k ≫ β.hom)
    (hv : β.hom ≫ v' = v ≫ γ.hom) :
    ∃ h' : k' ≫ v' = 0, (ShortComplex.mk k' v' h').ShortExact := by
  have h' : k' ≫ v' = 0 := by
    rw [hk, Category.assoc, hv, ← Category.assoc, h, zero_comp]
  let e : ShortComplex.mk k v h ≅ ShortComplex.mk k' v' h' :=
    ShortComplex.isoMk (Iso.refl K) β γ ((Category.id_comp k').trans hk) hv
  exact ⟨h', ShortComplex.shortExact_of_iso e hse⟩

/-- The dual short exact sequence moved along `eF : E ≅ F` and `eF' : E' ≅ F'`. -/
private theorem dual_shortExact_transport {T : Scheme.{u}} {E E' F F' L : FiniteLocallyFreeSheaf T}
    (eF : E ≅ F) (eF' : E' ≅ F') (a : F' ⟶ F) (q : F ⟶ L)
    (h : (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom = 0)
    (hse : (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom h).ShortExact) :
    ∃ h' : (FiniteLocallyFreeSheaf.dualFunctor.map (eF.hom ≫ q).op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (eF'.hom ≫ a ≫ eF.inv).op).hom = 0,
      (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map (eF.hom ≫ q).op).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map (eF'.hom ≫ a ≫ eF.inv).op).hom h').ShortExact := by
  have hcat : eF.hom.op ≫ (eF'.hom ≫ a ≫ eF.inv).op = a.op ≫ eF'.hom.op := by
    rw [← op_comp, ← op_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine shortExact_transport _ _ h hse
    ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso eF.op))
    ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso eF'.op)) _ _ ?_ ?_
  · exact congrArg (·.hom) (FiniteLocallyFreeSheaf.dualFunctor.map_comp q.op eF.hom.op)
  · exact congrArg (·.hom) ((FiniteLocallyFreeSheaf.dualFunctor.map_comp _ _).symm.trans
      ((congrArg FiniteLocallyFreeSheaf.dualFunctor.map hcat).trans
        (FiniteLocallyFreeSheaf.dualFunctor.map_comp _ _)))

/-- `mapOfEpi` depends only on the morphism. -/
private theorem mapOfEpi_congr {T : Scheme.{u}} {D D' : QuasicoherentSheaf T} {v w : D.obj ⟶ D'.obj}
    (h : v = w) (hv : Epi v) (hw : Epi w) :
    @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi T D D' v hv =
      @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi T D D' w hw := by
  subst h; rfl

/-- The bundle map of `pullbackId ≫ v` is `mapOfEpi v` on the relative `Proj`. -/
private theorem projectiveBundleMap_id_transport {T : Scheme.{u}} (D D' : QuasicoherentSheaf T)
    (v : D.obj ⟶ D'.obj) (hv : Epi v)
    (hφ : Epi ((Scheme.Modules.pullbackId T).hom.app D.obj ≫ v)) :
    (projectiveBundleIsoRelativeProj D').hom ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi T D D' v hv =
      @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj D.property D'.property
        ((Scheme.Modules.pullbackId T).hom.app D.obj ≫ v) hφ ≫
        (projectiveBundleIsoRelativeProj D).hom :=
  (congrArg ((projectiveBundleIsoRelativeProj D').hom ≫ ·) (mapOfEpi_congr
    (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackId T) D.obj v).symm _ _)).trans
    (@projectiveBundleMap_relativeProjMap_transport T D D' _ hφ)

/-- The whole factorization criterion over free data. -/
theorem schemeTautologicalIncl_comp_eq_zero_iff_section_factors {T : Scheme.{u}}
    {E E' F F' L : FiniteLocallyFreeSheaf T}
    (eF : E ≅ F) (eF' : E' ≅ F') (a : F' ⟶ F) (q : F ⟶ L)
    (h : (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom = 0)
    (hse : (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map a.op).hom h).ShortExact)
    (θ : E' ⟶ E) (hθ : θ = eF'.hom ≫ a ≫ eF.inv)
    (m : Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules) ⟶
      Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hm : ∃ hφ : Epi ((Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
        (show (dualQuasicoherent E).obj ⟶ (dualQuasicoherent E').obj from
          (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom)),
      m = @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj
        (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property
        _ hφ)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T) :
    (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp s (Scheme.Modules.projectiveBundleπ
        ((dualQuasicoherent E).obj : T.Modules))).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj ≫ (eF.hom ≫ q).hom = 0 ↔
    ∃ s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules),
      s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T ∧
      s' ≫ m = s := by
  subst hθ
  obtain ⟨hφ, rfl⟩ := hm
  obtain ⟨hku, hex⟩ := dual_shortExact_transport eF eF' a q h hse
  have hu := hex.epi_g
  exact section_factors_iff_of_dual_shortExact (eF.hom ≫ q) _ hku hex hu _
    (projectiveBundleMap_id_transport (dualQuasicoherent E) (dualQuasicoherent E') _ hu hφ) s hs

end HodgeAtoms.Stack
