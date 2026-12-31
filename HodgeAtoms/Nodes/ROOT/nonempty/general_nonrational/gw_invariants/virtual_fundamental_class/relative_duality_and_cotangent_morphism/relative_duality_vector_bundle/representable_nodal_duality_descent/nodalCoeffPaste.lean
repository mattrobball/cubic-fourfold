module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualityTargetTransport_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import TauCeti.AlgebraicGeometry.Curves.Prestable

public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "K[" f "," hS "," hX "]" => L(E[f,hS,hX])
local notation "V₀[" V "]" => Functor.obj (DerivedCategory.singleFunctor _ 0) V
local notation "ω₁[" ω "]" => Functor.obj (DerivedCategory.singleFunctor _ (-1)) ω
local notation "ω[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- Pasting of the native-to-étale dual-tensor coefficient transport along the
Zariski pullback comparison and the native pullback comparison. -/
theorem nodalCoeffPaste
    {C T C' T' : Scheme.{0}} {q : C ⟶ T} {q' : C' ⟶ T'}
    {g : T' ⟶ T} {k : C' ⟶ C}
    (sq : IsPullback k q' q g) [hPre : PrestableFamily q]
    [J[C].Monoidal] [J[C'].Monoidal]
    (N : C.Modules) (N' : C'.Modules)
    {A H : Db[schemeStack C]} {A' H' : Db[schemeStack C']}
    (a : (J[C]).obj V₀[N] ≅ A) (a' : (J[C']).obj V₀[N'] ≅ A')
    (h : (J[C]).obj ω₁[ω[q]] ≅ H)
    (h' : letI := PrestableFamily.of_isPullback sq; (J[C']).obj ω₁[ω[q']] ≅ H')
    (bundleIso : (K[schemeStackMap k,DM[C],DM[C']]).obj A ≅ A')
    (lineMap : (K[schemeStackMap k,DM[C],DM[C']]).obj H ⟶ H')
    (φ : (Scheme.Modules.pullback k).obj N ≅ N')
    [MonoidalClosed (Db[schemeStack C])]
    [MonoidalClosed (Db[schemeStack C'])]
    [K[schemeStackMap k,DM[C],DM[C']].Braided]
    [haZ : IsIso (schemeDegreeZeroPullbackComparison k N)]
    [LZ[k].Monoidal]
    [hmon : NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison k)]
    (hbundle : (K[schemeStackMap k,DM[C],DM[C']]).map a.hom ≫ bundleIso.hom =
      (nativeEtaleDerivedPullbackComparison k).app V₀[N] ≫
        (J[C']).map (schemeDegreeZeroPullbackComparison k N) ≫
        (J[C']).map ((DerivedCategory.singleFunctor C'.Modules 0).mapIso φ).hom ≫ a'.hom)
    (hline : (K[schemeStackMap k,DM[C],DM[C']]).map h.hom ≫ lineMap =
      (nativeEtaleDerivedPullbackComparison k).app ω₁[ω[q]] ≫
        (J[C']).map (schemeShiftedLinePullback q q' g k sq hPre) ≫ h'.hom)
    (heC : IsIso (dualTensorTransport J[C] a h.hom))
    (heC' : IsIso (dualTensorTransport J[C'] a' h'.hom))
    (hcNat : IsIso (dualTensorTransport LZ[k]
      (asIso (schemeDegreeZeroPullbackComparison k N) ≪≫
        (DerivedCategory.singleFunctor C'.Modules 0).mapIso φ)
      (schemeShiftedLinePullback q q' g k sq hPre)))
    (hW : IsIso ((nativeEtaleDerivedPullbackComparison k).app
      (schemeTraceSource N ω[q]))) :
    letI : PrestableFamily q' := PrestableFamily.of_isPullback sq
    let K := K[schemeStackMap k,DM[C],DM[C']]
    let aZ := schemeDegreeZeroPullbackComparison k N
    let lZ := schemeShiftedLinePullback q q' g k sq hPre
    let φ₀ := (DerivedCategory.singleFunctor C'.Modules 0).mapIso φ
    let eC := dualTensorTransport J[C] a h.hom
    let eC' := dualTensorTransport J[C'] a' h'.hom
    let cNat := dualTensorTransport LZ[k] (asIso aZ ≪≫ φ₀) lZ
    let cEt := dualTensorTransport K bundleIso lineMap
    (K.map eC ≫ cEt =
      (nativeEtaleDerivedPullbackComparison k).app (schemeTraceSource N ω[q]) ≫
        (J[C']).map cNat ≫ eC') ∧ IsIso cEt := by
  classical
  letI : PrestableFamily q' := PrestableFamily.of_isPullback sq
  let K0 := K[schemeStackMap k,DM[C],DM[C']]
  let aZ := schemeDegreeZeroPullbackComparison k N
  let lZ := schemeShiftedLinePullback q q' g k sq hPre
  let φ₀ := (DerivedCategory.singleFunctor C'.Modules 0).mapIso φ
  let eC := dualTensorTransport J[C] a h.hom
  let eC' := dualTensorTransport J[C'] a' h'.hom
  let cNat := dualTensorTransport LZ[k] (asIso aZ ≪≫ φ₀) lZ
  let cEt := dualTensorTransport K0 bundleIso lineMap
  have h1 := dualTensorTransport_paste (G₁ := J[C]) (G₂ := K0) (G₃ := J[C] ⋙ K0)
    (𝟙 (J[C] ⋙ K0)) a bundleIso (K0.mapIso a ≪≫ bundleIso)
    (by simp only [NatTrans.id_app, Iso.trans_hom, Functor.mapIso_hom, Category.id_comp])
    h.hom lineMap (K0.map h.hom ≫ lineMap)
    (by simp only [NatTrans.id_app, Category.id_comp])
  have h1' : K0.map eC ≫ cEt =
      dualTensorTransport (J[C] ⋙ K0) (K0.mapIso a ≪≫ bundleIso)
        (K0.map h.hom ≫ lineMap) := by
    simpa only [NatTrans.id_app, Category.id_comp, eC, cEt] using h1
  have h2 := dualTensorTransport_paste (G₁ := LZ[k]) (G₂ := J[C']) (G₃ := J[C] ⋙ K0)
    (nativeEtaleDerivedPullbackComparison k)
    (asIso aZ ≪≫ φ₀) a' (K0.mapIso a ≪≫ bundleIso)
    (by
      simp only [Iso.trans_hom, Functor.mapIso_hom]
      rw [Functor.map_comp, asIso_hom]
      simp only [Category.assoc]
      exact hbundle.symm)
    lZ h'.hom (K0.map h.hom ≫ lineMap)
    (hline.symm)
  have h2' : (nativeEtaleDerivedPullbackComparison k).app (schemeTraceSource N ω[q]) ≫
      (J[C']).map cNat ≫ eC' =
        dualTensorTransport (J[C] ⋙ K0) (K0.mapIso a ≪≫ bundleIso)
          (K0.map h.hom ≫ lineMap) := by
    dsimp only [schemeTraceSource, cNat, eC']
    exact h2
  have hcoeff : K0.map eC ≫ cEt =
      (nativeEtaleDerivedPullbackComparison k).app (schemeTraceSource N ω[q]) ≫
        (J[C']).map cNat ≫ eC' := h1'.trans h2'.symm
  haveI heC_i : IsIso eC := heC
  haveI heC'_i : IsIso eC' := heC'
  haveI hcNat_i : IsIso cNat := hcNat
  haveI hW_i : IsIso ((nativeEtaleDerivedPullbackComparison k).app
    (schemeTraceSource N ω[q])) := hW
  haveI hmeC : IsIso (K0.map eC) := Functor.map_isIso K0 eC
  haveI hmcNat : IsIso ((J[C']).map cNat) := Functor.map_isIso (J[C']) cNat
  have hcomp : IsIso (K0.map eC ≫ cEt) := by
    rw [hcoeff]
    infer_instance
  have hcEt : IsIso cEt :=
    CategoryTheory.IsIso.of_isIso_comp_left (K0.map eC) cEt
  exact ⟨hcoeff, hcEt⟩

end HodgeAtoms
