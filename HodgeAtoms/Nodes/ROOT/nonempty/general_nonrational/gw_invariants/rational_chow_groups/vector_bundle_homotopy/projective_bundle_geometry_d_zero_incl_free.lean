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

/-- A functor kills a morphism iff it kills its composite with isomorphisms on both sides. -/
private theorem map_eq_zero_iff_of_isos {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) {X Y Z W : C}
    (i : X ≅ Y) (j : Z ≅ W) (a : Y ⟶ Z) (b : X ⟶ W) (h : b = i.hom ≫ a ≫ j.hom) :
    F.map b = 0 ↔ F.map a = 0 := by
  constructor
  · intro h0
    have h1 : a = i.inv ≫ b ≫ j.inv := by rw [h]; simp
    rw [h1, F.map_comp, F.map_comp, h0, zero_comp, comp_zero]
  · intro h0
    rw [h, F.map_comp, F.map_comp, h0, zero_comp, comp_zero]

/-- Step 1: along a section `s` of `π`, move `q` inside the pullback. -/
private theorem pullback_section_comp_eq_zero_iff {T P : Scheme.{u}} (π : P ⟶ T) (s : T ⟶ P)
    (hs : s ≫ π = 𝟙 T) {O : P.Modules} {E L : T.Modules}
    (j : O ⟶ (Scheme.Modules.pullback π).obj E) (q : E ⟶ L) :
    (Scheme.Modules.pullback s).map j ≫ (Scheme.Modules.pullbackComp s π).hom.app E ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E ≫ (Scheme.Modules.pullbackId T).hom.app E ≫ q = 0 ↔
    (Scheme.Modules.pullback s).map (j ≫ (Scheme.Modules.pullback π).map q) = 0 := by
  let w := (Scheme.Modules.pullbackComp s π).app L ≪≫ (Scheme.Modules.pullbackCongr hs).app L ≪≫
    (Scheme.Modules.pullbackId T).app L
  have hnat : (Scheme.Modules.pullback s).map (j ≫ (Scheme.Modules.pullback π).map q) ≫ w.hom =
      (Scheme.Modules.pullback s).map j ≫ (Scheme.Modules.pullbackComp s π).hom.app E ≫
        (Scheme.Modules.pullbackCongr hs).hom.app E ≫
          (Scheme.Modules.pullbackId T).hom.app E ≫ q := by
    have hn1 := (Scheme.Modules.pullbackComp s π).hom.naturality q
    have hn2 := (Scheme.Modules.pullbackCongr hs).hom.naturality q
    have hn3 := (Scheme.Modules.pullbackId T).hom.naturality q
    dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2 hn3
    dsimp only [w, Iso.trans_hom, Iso.app_hom]
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn1).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hn2).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn3))))))))
  rw [← hnat]
  exact Preadditive.IsIso.comp_right_eq_zero _ w.hom

/-- Step 2: vanishing of a pullback can be read on the underlying modules. -/
private theorem flf_pullback_map_eq_zero_iff {P S' : Scheme.{u}} (s : S' ⟶ P)
    {A B : FiniteLocallyFreeSheaf P} (f : A ⟶ B) :
    (FiniteLocallyFreeSheaf.pullback s).map f = 0 ↔ (Scheme.Modules.pullback s).map f.hom = 0 := by
  have h := FiniteLocallyFreeSheaf.pullback_map_hom s f
  have h1 : ((FiniteLocallyFreeSheaf.pullback s).map f).hom = 0 ↔
      (Scheme.Modules.pullback s).map f.hom = 0 := by
    rw [h, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]
  exact Iff.trans ⟨fun h0 => congrArg (·.hom) h0, fun h0 => ObjectProperty.hom_ext _ h0⟩ h1

/-- Step 3: a pullback vanishes iff the pullback of the dual map vanishes. -/
private theorem flf_pullback_map_eq_zero_iff_dual {P S' : Scheme.{u}} (s : S' ⟶ P)
    {A B : FiniteLocallyFreeSheaf P} (f : A ⟶ B) :
    (FiniteLocallyFreeSheaf.pullback s).map f = 0 ↔
      (FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.dualFunctor.map f.op) = 0 := by
  have hz : ∀ {A' B' : FiniteLocallyFreeSheaf S'} (g : A' ⟶ B'), g = 0 →
      FiniteLocallyFreeSheaf.dualFunctor.map g.op = 0 := by
    intro A' B' g hg
    rw [hg]
    apply ObjectProperty.hom_ext
    change (MonoidalClosed.pre (0 : A'.obj ⟶ B'.obj)).app (𝟙_ _) = 0
    rw [MonoidalClosed.pre_app_zero]
  have hd : ∀ {A' B' : FiniteLocallyFreeSheaf S'} (g : A' ⟶ B'),
      g = 0 ↔ FiniteLocallyFreeSheaf.dualFunctor.map g.op = 0 := by
    intro A' B' g
    refine ⟨hz g, fun hg => ?_⟩
    have hnat := (FiniteLocallyFreeSheaf.evalIso_naturality g).trans
      ((congrArg (_ ≫ ·) (hz _ hg)).trans Limits.comp_zero)
    exact (cancel_mono (FiniteLocallyFreeSheaf.evalIso B').hom).mp
      (hnat.trans Limits.zero_comp.symm)
  have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality s f
  have hA := Iso.isIso_hom (FiniteLocallyFreeSheaf.pullbackDualIso s A)
  have hB := Iso.isIso_hom (FiniteLocallyFreeSheaf.pullbackDualIso s B)
  refine (hd _).trans ?_
  constructor
  · intro h0
    refine (@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ hA) _ _).mp ?_
    exact hnat.trans ((congrArg (_ ≫ ·) h0).trans (Limits.comp_zero.trans Limits.zero_comp.symm))
  · intro h0
    refine (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ hB) _ _).mp ?_
    exact hnat.symm.trans ((congrArg (· ≫ _) h0).trans
      (Limits.zero_comp.trans Limits.comp_zero.symm))

private theorem comp_square_aux {C : Type*} [Category C] {A B I J D E : C} (a : A ⟶ B) (i : B ⟶ I)
    (j : A ⟶ J) (g₁ : J ⟶ I) (d : I ⟶ D) (c : D ⟶ E) (q : B ⟶ E) (g : J ⟶ D)
    (h₁ : a ≫ i = j ≫ g₁) (h₂ : i ≫ d ≫ c = q) (h₃ : g = g₁ ≫ d) : a ≫ q = j ≫ g ≫ c := by
  subst h₂ h₃
  rw [← Category.assoc, h₁]
  simp only [Category.assoc]

/-- The dual of `jf ≫ π^* qE`, read through the dual pullback comparison. -/
private theorem dual_comp_quotient {T P : Scheme.{u}} (π : P ⟶ T) {E L : FiniteLocallyFreeSheaf T}
    (qE : E ⟶ L) {O O' : FiniteLocallyFreeSheaf P}
    (jf : O ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (Qf : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O') (c : O.dual ≅ O')
    (hdual : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map jf.op ≫ c.hom = Qf) :
    (FiniteLocallyFreeSheaf.pullback π).map (FiniteLocallyFreeSheaf.dualFunctor.map qE.op) ≫ Qf =
      (FiniteLocallyFreeSheaf.pullbackDualIso π L).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (jf ≫ (FiniteLocallyFreeSheaf.pullback π).map qE).op ≫ c.hom :=
  comp_square_aux _ _ _ _ _ _ _ _ (FiniteLocallyFreeSheaf.pullbackDualIso_naturality π qE) hdual
    (FiniteLocallyFreeSheaf.dualFunctor.map_comp
      ((FiniteLocallyFreeSheaf.pullback π).map qE).op jf.op)

/-- The module form of a composite with a pulled-back map. -/
private theorem modules_comp_quotient {T P : Scheme.{u}} (π : P ⟶ T) {A B : FiniteLocallyFreeSheaf T}
    (a : A ⟶ B) {O' : FiniteLocallyFreeSheaf P} (Qf : (FiniteLocallyFreeSheaf.pullback π).obj B ⟶ O')
    (Q : (Scheme.Modules.pullback π).obj B.obj ⟶ O'.obj)
    (hQ : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π B).symm ≫ Qf.hom = Q) :
    (Scheme.Modules.pullback π).map a.hom ≫ Q =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π A).symm).hom ≫
        ((FiniteLocallyFreeSheaf.pullback π).map a ≫ Qf).hom ≫ (Iso.refl _).hom := by
  have h1 : ((FiniteLocallyFreeSheaf.pullback π).map a ≫ Qf).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π A) ≫
        (Scheme.Modules.pullback π).map a.hom ≫ Q :=
    (congrArg (· ≫ Qf.hom) (FiniteLocallyFreeSheaf.pullback_map_hom π a)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hQ))))
  rw [h1, Iso.refl_hom, Category.comp_id, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Steps 1 to 3 over a free scheme `P` with a section `s` of `π`. -/
theorem incl_comp_eq_zero_iff_quotient {T P : Scheme.{u}} (π : P ⟶ T) (s : T ⟶ P)
    (hs : s ≫ π = 𝟙 T) {E L : FiniteLocallyFreeSheaf T} (qE : E ⟶ L)
    {O O' : FiniteLocallyFreeSheaf P} (jf : O ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (Qf : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O') (c : O.dual ≅ O')
    (j : O.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (hj : jf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = j)
    (Q : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O'.obj)
    (hQ : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).symm ≫ Qf.hom = Q)
    (hdual : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map jf.op ≫ c.hom = Qf) :
    (Scheme.Modules.pullback s).map j ≫ (Scheme.Modules.pullbackComp s π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj ≫ qE.hom = 0 ↔
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map
      (FiniteLocallyFreeSheaf.dualFunctor.map qE.op).hom ≫ Q) = 0 := by
  refine (pullback_section_comp_eq_zero_iff π s hs j qE.hom).trans ?_
  let f : O ⟶ (FiniteLocallyFreeSheaf.pullback π).obj L :=
    jf ≫ (FiniteLocallyFreeSheaf.pullback π).map qE
  have hf : j ≫ (Scheme.Modules.pullback π).map qE.hom =
      (Iso.refl _).hom ≫ f.hom ≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π L)).hom := by
    dsimp only [f]
    rw [← hj, ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [Iso.refl_hom, Category.id_comp, eqToIso.hom, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  refine (map_eq_zero_iff_of_isos (Scheme.Modules.pullback s) _ _ _ _ hf).trans ?_
  refine (flf_pullback_map_eq_zero_iff s f).symm.trans ?_
  refine (flf_pullback_map_eq_zero_iff_dual s f).trans ?_
  have hb := dual_comp_quotient π qE jf Qf c hdual
  refine (map_eq_zero_iff_of_isos (FiniteLocallyFreeSheaf.pullback s) _ _ _ _ hb).symm.trans ?_
  refine (flf_pullback_map_eq_zero_iff s _).trans ?_
  have hd := modules_comp_quotient π (FiniteLocallyFreeSheaf.dualFunctor.map qE.op) Qf Q hQ
  exact (map_eq_zero_iff_of_isos (Scheme.Modules.pullback s) _ _ _ _ hd).symm

/-- Step 4: transport along a map `e` over the base matching two quotients. -/
private theorem quotient_eq_zero_iff_transport {T P P' : Scheme.{u}} (e : P ⟶ P') (π' : P' ⟶ T)
    (π : P ⟶ T) (he : e ≫ π' = π) (s : T ⟶ P) {N D : T.Modules} {O' : P'.Modules} {O : P.Modules}
    (U : (Scheme.Modules.pullback π').obj D ⟶ O') (c : (Scheme.Modules.pullback e).obj O' ≅ O)
    (Q : (Scheme.Modules.pullback π).obj D ⟶ O)
    (hQ : Q = (Scheme.Modules.pullbackCongr he.symm).hom.app D ≫
      (Scheme.Modules.pullbackComp e π').inv.app D ≫ (Scheme.Modules.pullback e).map U ≫ c.hom)
    (k : N ⟶ D) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map k ≫ Q) = 0 ↔
      (Scheme.Modules.pullback (s ≫ e)).map ((Scheme.Modules.pullback π').map k ≫ U) = 0 := by
  let i := (Scheme.Modules.pullbackCongr he.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp e π').app N).symm
  have h : (Scheme.Modules.pullback π).map k ≫ Q =
      i.hom ≫ (Scheme.Modules.pullback e).map ((Scheme.Modules.pullback π').map k ≫ U) ≫ c.hom := by
    have hn1 := (Scheme.Modules.pullbackCongr he.symm).hom.naturality k
    have hn2 := (Scheme.Modules.pullbackComp e π').inv.naturality k
    dsimp only [Functor.comp_map] at hn1 hn2
    dsimp only [i, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
    rw [hQ, reassoc_of% hn1, reassoc_of% hn2, Functor.map_comp]
    simp only [Category.assoc]
  refine (map_eq_zero_iff_of_isos (Scheme.Modules.pullback s) i c _ _ h).trans ?_
  have hn := (Scheme.Modules.pullbackComp s e).hom.naturality
    ((Scheme.Modules.pullback π').map k ≫ U)
  dsimp only [Functor.comp_map] at hn
  rw [← Preadditive.IsIso.comp_right_eq_zero _ ((Scheme.Modules.pullbackComp s e).hom.app O'), hn,
    Preadditive.IsIso.comp_left_eq_zero]

/-- The same with the comparison given as an equality of objects. -/
theorem quotient_eq_zero_iff_transport_eqToHom {T P P' : Scheme.{u}} (e : P ⟶ P')
    (π' : P' ⟶ T) (π : P ⟶ T) (he : e ≫ π' = π) (s : T ⟶ P) {N D : T.Modules} {O' : P'.Modules}
    {O : P.Modules} (U : (Scheme.Modules.pullback π').obj D ⟶ O')
    (p : (Scheme.Modules.pullback e).obj O' = O) (Q : (Scheme.Modules.pullback π).obj D ⟶ O)
    (hQ : Q = (Scheme.Modules.pullbackCongr he.symm).hom.app D ≫
      (Scheme.Modules.pullbackComp e π').inv.app D ≫ (Scheme.Modules.pullback e).map U ≫ eqToHom p)
    (k : N ⟶ D) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map k ≫ Q) = 0 ↔
      (Scheme.Modules.pullback (s ≫ e)).map ((Scheme.Modules.pullback π').map k ≫ U) = 0 :=
  quotient_eq_zero_iff_transport e π' π he s U (eqToIso p) Q hQ k

end HodgeAtoms.Stack
