module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtaleNodalSquareTransport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtaleNodalSquareTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison

public section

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

/-- API for `NativeEtalePullbackMonoidalCompatibility`: build the compatibility predicate from
its two components (the strong derived pullback structure and the monoidal naturality of the
native-to-étale pullback comparison). -/
theorem NativeEtalePullbackMonoidalCompatibility.of
    {C T : Scheme.{0}} (g : C ⟶ T) [J[C].Monoidal] [J[T].Monoidal]
    (hs : schemeDerivedPullbackIsStrong g)
    (h : letI : (L(E[schemeStackMap g,DM[T],DM[C]])).Braided := pullback_symmetric_monoidal _ _ E[schemeStackMap g,DM[T],DM[C]]
         letI : (LZ[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
         letI : IsIso (Functor.OplaxMonoidal.η (LZ[g])) := hs.2
         letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ (LZ[g]) A B) := hs.1
         letI : (LZ[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal (LZ[g])
         NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison g)) :
    NativeEtalePullbackMonoidalCompatibility g :=
  ⟨hs, h⟩

/-- API for `NativeEtalePullbackMonoidalCompatibility`: eliminate a compatibility witness to
its two components. -/
theorem NativeEtalePullbackMonoidalCompatibility.elim
    {C T : Scheme.{0}} (g : C ⟶ T) [J[C].Monoidal] [J[T].Monoidal]
    (h : NativeEtalePullbackMonoidalCompatibility g) :
    ∃ hs : schemeDerivedPullbackIsStrong g,
      letI : (L(E[schemeStackMap g,DM[T],DM[C]])).Braided := pullback_symmetric_monoidal _ _ E[schemeStackMap g,DM[T],DM[C]]
      letI : (LZ[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
      letI : IsIso (Functor.OplaxMonoidal.η (LZ[g])) := hs.2
      letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ (LZ[g]) A B) := hs.1
      letI : (LZ[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal (LZ[g])
      NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison g) := h

end HodgeAtoms
