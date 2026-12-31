module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_two_fibre_product_is_deligne_mumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalCoefficientBaseChangeShifted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineTraceAtlasDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidalBraided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.traceDualityOfMonoidalMate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualTensorTransport_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.monoidalSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.structure_sheaf_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison.mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtaleNodalSquareTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtaleNodalSquareTransport.api
public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "ringCatSheaf" => TauCeti.SheafOfModules.ringCatSheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)

set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "F[" f "," hS "," hX "]" => R(E[f,hS,hX])
local notation "OZ[" T "]" => Scheme.Modules.derivedStructureSheaf T
local notation "V₀[" V "]" => Functor.obj (DerivedCategory.singleFunctor _ 0) V
local notation "ω₁[" ω "]" => Functor.obj (DerivedCategory.singleFunctor _ (-1)) ω
set_option quotPrecheck false in
local notation "RZ[" f "]" =>
  Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed schemeDerivedSymmetric

/-- The compatibility of the transported internal-duality morphism with étale trace
duality for a prestable family. -/
@[blueprint "native_etale_trace_duality_transport_prestable_square"]
theorem nativeEtaleTraceDualityTransport_prestable_square
    {C T : Scheme.{0}} [CompactSpace T] [QuasiSeparatedSpace T]
    (q : C ⟶ T) [PrestableFamily q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N)
    (τ : (RZ[q]).obj ω₁[schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)] ⟶ OZ[T])
    (liftMonoidal : ∀ Z : Scheme.{0}, NativeZariskiLiftMonoidal Z)
    (hCanon : ∀ Z : Scheme.{0}, IsCanonicalNativeZariskiLiftMonoidal Z (liftMonoidal Z))
    (hPullMon : ∀ {C' T' : Scheme.{0}} (g : C' ⟶ T'),
      letI := nativeEtaleCompositeMonoidal C' (liftMonoidal C')
      letI := nativeEtaleCompositeMonoidal T' (liftMonoidal T')
      NativeEtalePullbackMonoidalCompatibility g)
    {A : Db[schemeStack C]}
    (a : (J[C]).obj V₀[N] ≅ A)
    (hm : IsIso ((nativeEtaleDerivedPushforwardComparison q).app
      ω₁[schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)])) :
    letI := nativeEtaleCompositeMonoidal C (liftMonoidal C)
    letI := nativeEtaleCompositeMonoidal T (liftMonoidal T)
    letI := derivedSheafMonoidalClosedData (Ring[schemeStack C])
    letI := derivedSheafMonoidalClosedData (Ring[schemeStack T])
    let ω := schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)
    let H' := (J[C]).obj ω₁[ω]
    let F := F[schemeStackMap q,DM[T],DM[C]]
    let mFam := nativeEtaleDerivedPushforwardComparison q
    let P := (RZ[q]).obj V₀[N]
    let PEt := F.obj A
    let p : (J[T]).obj P ⟶ PEt := mFam.app V₀[N] ≫ F.map a.hom
    let b := mFam.app (schemeTraceSource N ω) ≫
      F.map (dualTensorTransport J[C] a (Iso.refl H').hom)
    (hp : IsIso p) →
    letI := hm
    let mComp := mFam.app ω₁[ω]
    letI := hp
    let d := dualityTargetTransport J[T] (asIso p) (nativeEtaleStructureSheaf T)
    (J[T]).map (schemeTraceVectorBundleDualityMorphism q N ω τ) ≫ d =
      b ≫ etaleNodalTraceDuality (schemeStackMap q) (DM[C]) (DM[T]) A H'
        (inv mComp ≫ (J[T]).map τ ≫ nativeEtaleStructureSheaf T) := by
  refine fun hp => ?_
  letI := nativeEtaleCompositeMonoidal C (liftMonoidal C)
  letI := nativeEtaleCompositeMonoidal T (liftMonoidal T)
  letI := derivedSheafMonoidalClosedData (Ring[schemeStack C])
  letI := derivedSheafMonoidalClosedData (Ring[schemeStack T])
  let ω := schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)
  let H' := (J[C]).obj ω₁[ω]
  let F := F[schemeStackMap q,DM[T],DM[C]]
  let mFam := nativeEtaleDerivedPushforwardComparison q
  let P := (RZ[q]).obj V₀[N]
  let PEt := F.obj A
  let p : (J[T]).obj P ⟶ PEt := mFam.app V₀[N] ≫ F.map a.hom
  let b := mFam.app (schemeTraceSource N ω) ≫
    F.map (dualTensorTransport J[C] a (Iso.refl H').hom)
  letI := hm
  let mComp := mFam.app ω₁[ω]
  letI := hp
  let d := dualityTargetTransport J[T] (asIso p) (nativeEtaleStructureSheaf T)
  letI : (J[C]).Braided :=
    { toMonoidal := nativeEtaleCompositeMonoidal C (liftMonoidal C),
      braided := nativeEtaleCompositeMonoidalBraided C (liftMonoidal C) (hCanon C) }
  letI : (J[T]).Braided :=
    { toMonoidal := nativeEtaleCompositeMonoidal T (liftMonoidal T),
      braided := nativeEtaleCompositeMonoidalBraided T (liftMonoidal T) (hCanon T) }
  let E := E[schemeStackMap q,DM[T],DM[C]]
  letI : (L(E)).Braided := pullback_symmetric_monoidal _ _ E
  obtain ⟨hsStrong, hMonQ⟩ := NativeEtalePullbackMonoidalCompatibility.elim q (hPullMon q)
  let Z := LZ[q]
  letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax q
  letI : IsIso (Functor.OplaxMonoidal.η Z) := hsStrong.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hsStrong.1
  letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
  letI : NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison q) := hMonQ
  exact traceDualityOfMonoidalMate
    (Scheme.Modules.derivedAdjunction q)
    (derivedPullbackDirectImageAdjunction _ _ E).derivedAdj
    (J[C]) (J[T]) (nativeEtaleDerivedPullbackComparison q)
    (nativeEtaleDerivedPushforwardComparison q)
    (nativeEtaleDerivedPushforwardComparison_mate_counit q)
    (V := V₀[N]) (H := ω₁[ω]) a τ (nativeEtaleStructureSheaf T)
    (schemeTraceVectorBundleDualityMorphism q N ω τ)
    (etaleNodalTraceDuality (schemeStackMap q) (DM[C]) (DM[T]) A H'
      (inv mComp ≫ (J[T]).map τ ≫ nativeEtaleStructureSheaf T))
    (schemeTraceVectorBundleDualityMorphism_eq_traceDualityMorphism q N ω τ)
    (etaleNodalTraceDuality_eq_traceDualityMorphism (schemeStackMap q) (DM[C]) (DM[T])
      A H' (inv mComp ≫ (J[T]).map τ ≫ nativeEtaleStructureSheaf T))

end HodgeAtoms

