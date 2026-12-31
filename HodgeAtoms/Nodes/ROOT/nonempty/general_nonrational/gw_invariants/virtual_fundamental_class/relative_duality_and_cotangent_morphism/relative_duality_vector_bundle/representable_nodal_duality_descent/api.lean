module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.chart_duality_of_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.duality_detected_on_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single_deg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.normalized_scheme_nodal_trace_duality
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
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
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)

set_option quotPrecheck false in
local notation "NativeLine[" U "]" =>
  Functor.obj (DerivedCategory.singleFunctor (Scheme.Modules (NodalSchemeChart.curve U)) (-1))
    (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U)) (NodalSchemeChart.family U)
      (NodalSchemeChart.family U) (Category.comp_id (NodalSchemeChart.family U)))

set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (Oet[X]))
local notation "K[" f "," hS "," hX "]" => L(E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => R(E[f,hS,hX])
local notation "OZ[" T "]" => Scheme.Modules.derivedStructureSheaf T
local notation "V₀[" V "]" => Functor.obj (DerivedCategory.singleFunctor _ 0) V
local notation "ω₁[" ω "]" => Functor.obj (DerivedCategory.singleFunctor _ (-1)) ω
local notation "Dual[" A "]" => Functor.obj (ihom A) (𝟙_ _)
local notation "Qcoeff[" A "," H "]" => Dual[A] ⊗ H
local notation "ω[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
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
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

/-- For a representable family with a surjective étale nodal scheme chart, the trace of a normalized descent system induces duality on every finite locally free module in degree zero. -/
theorem nodalBundleTraceChart {X S : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    (D : NodalTraceData f hX hS tr)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) :
    IsIso (etaleNodalTraceDuality f hX hS ((Single[X]).obj V)
      ((Shift[X]).obj D.line) D.trace) := by
  classical
  have : CompactSpace U.base := U.baseCompact
  have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  have : PrestableFamily U.family := U.prestable
  have : CompactSpace U.curve := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  obtain ⟨hm,hsq⟩ := nodalChart_traceDualityBaseChangeSquare_of_single D U het hsurj V hV
    (fun W => nodalCartesianDerivedComparison_isIso_single W.cartesian hX hS _ _ hf U het hsurj V hV 0)
    U (fun W hW => nodalCartesianDerivedComparison_isIso_single U.cartesian hX hS _ _ hf U het hsurj W hW (-1))
  apply (etaleNodalTraceDuality_isIso_iff_on_chart hX hS U het hsurj _ _ _ _ _ _ hsq).mpr
  obtain ⟨N,hN,⟨a⟩⟩ := etaleBundle_pullback_native_exists_deg hX V hV U.toCurve 0
  choose liftMonoidal hCanon using nativeZariskiLiftMonoidal_exists
  have hPullMon : ∀ {C T : Scheme.{0}} (g : C ⟶ T),
      letI := nativeEtaleCompositeMonoidal C (liftMonoidal C)
      letI := nativeEtaleCompositeMonoidal T (liftMonoidal T)
      NativeEtalePullbackMonoidalCompatibility g := fun {C T} g =>
    nativeEtalePullbackMonoidal_of_canonical g (liftMonoidal C) (liftMonoidal T)
      (hCanon C) (hCanon T)
  let : (J[U.curve]).Monoidal := nativeEtaleCompositeMonoidal U.curve (liftMonoidal U.curve)
  let : (J[U.base]).Monoidal := nativeEtaleCompositeMonoidal U.base (liftMonoidal U.base)
  have hTrans := nativeEtaleTraceDualityTransport_prestable U.family N hN
    (@tr.trace U.base U.curve U.family U.prestable) liftMonoidal hCanon hPullMon a hm
  rw [← NodalSchemeChart.etaleTrace_def U tr] at hTrans
  rcases hTrans with ⟨hpNat,hbNat,hdNat,_,hTransComm⟩
  have hDeltaNatIso : IsIso (schemeTraceVectorBundleDualityMorphism U.family N ω[U.family]
      (@tr.trace U.base U.curve U.family U.prestable)) := by
    rw [normalizedSchemeTrace_eq tr htr U.family]
    exact nodalBundleTraceIso U.family N hN
  let := derivedSheafMonoidalClosedData (Ring[schemeStack U.curve])
  let := derivedSheafMonoidalClosedData (Ring[schemeStack U.base])
  have := hbNat
  have := hdNat
  let A := (Single[X]).obj V
  let bNat := (nativeEtaleDerivedPushforwardComparison U.family).app
      (schemeTraceSource N ω[U.family]) ≫
    (F[schemeStackMap U.family,DM[U.base],DM[U.curve]]).map
      (dualTensorTransport J[U.curve] a (Iso.refl _).hom)
  have : IsIso ((J[U.base]).map
        (schemeTraceVectorBundleDualityMorphism U.family N ω[U.family]
          (@tr.trace U.base U.curve U.family U.prestable))) := inferInstance
  have hLhs : IsIso (bNat ≫ etaleNodalTraceDuality (schemeStackMap U.family)
        (DM[U.curve]) (DM[U.base]) ((K[U.toCurve,hX,DM[U.curve]]).obj A)
        ((J[U.curve]).obj NativeLine[U])
        (inv ((nativeEtaleDerivedPushforwardComparison U.family).app NativeLine[U]) ≫
          U.etaleTrace (@tr))) := by
      rw [← hTransComm]
      exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left bNat _

end HodgeAtoms
