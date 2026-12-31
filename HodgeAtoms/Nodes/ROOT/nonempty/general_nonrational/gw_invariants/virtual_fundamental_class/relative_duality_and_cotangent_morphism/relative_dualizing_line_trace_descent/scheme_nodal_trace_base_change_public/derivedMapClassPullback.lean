module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPullbackToSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.chase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.sheafUnit

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- If a map from the structure sheaf to `T[-n]` has class `c`, then its derived pullback has the
pullback of `c` as class. -/
theorem derivedMapHasClass.pullback {P P' : Scheme.{u}} (h : P' ⟶ P) {T : P.Modules}
    {T' : P'.Modules} (θ : (pullback h).obj T ≅ T') (n : ℕ) {c : Cohomology T n}
    {x : derivedStructureSheaf P ⟶ (D[P, -(n : ℤ)]).obj T} (hx : derivedMapHasClass T n c x) :
    derivedMapHasClass T' n ((cohomologyFunctor P' n).map θ.hom (h.cohomologyPullback T n c))
      ((derivedPullbackStructureSheafIso h).inv ≫ L[h].map x ≫
        isSchemeAffinePullSingle h (-(n : ℤ)) θ) := by
  rw [derivedMapHasClass_iff] at hx
  refine (derivedMapHasClass_iff T' n _ _).mpr ?_
  obtain ⟨η, hη⟩ := exists_derivedPullback_toSheaf_comparison h
  let FP : P.Modules ⥤ Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf P.ringCatSheaf
  let FP' : P'.Modules ⥤ Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf P'.ringCatSheaf
  let OP : P.Modules := SheafOfModules.unit P.ringCatSheaf
  let OP' : P'.Modules := SheafOfModules.unit P'.ringCatSheaf
  let ZP := (constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let TP := FP.obj T
  let TP' := FP'.obj T'
  let F := derivedInverseImage h
  let pb := (Opens.map h.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
  let c0 := ((Opens.map h.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
    (AddCommGrpCat.of (ULift.{u} ℤ))).inv
  let e0 := _root_.AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso h
  let iso0 := _root_.AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso h
  let comp0 : pb.obj (FP.obj OP) ⟶ FP'.obj OP' :=
    (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison h).app OP ≫ FP'.map e0.hom
  let compθ : pb.obj (FP.obj T) ⟶ FP'.obj T' :=
    (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison h).app T ≫ FP'.map θ.hom
  let SP0 := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) 0
  let SP'0 := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) 0
  let SP'm := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) (-(n : ℤ))
  let shP' := ((DerivedCategory.singleFunctors (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u})).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _))
  have h0 := hη 0 OP OP' e0
  rw [isSchemeAffinePullSingle_unit] at h0
  let y := SP0.map (constantUnitSection P) ≫ (derivedToSheafSingle P 0).inv.app OP ≫
    (derivedToSheaf P).map x ≫ (derivedToSheafSingle P (-(n : ℤ))).hom.app T
  have hy : y ≫ (((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel _)).inv.app TP) = Abelian.Ext.hom c := by
    simpa only [y, Category.assoc] using hx
  refine Eq.trans ?_ (cohomologyPullback_ext_hom h θ n c y hy).symm
  exact derivedMapClass_chase (derivedToSheaf P) (derivedToSheaf P') L[h] F η
    SP0 SP'0 pb (derivedInverseImageSingle h 0) iso0 x
    (isSchemeAffinePullSingle h (-(n : ℤ)) θ) (constantUnitSection P) (constantUnitSection P')
    c0 comp0 (constantUnitSection_pullback h) ((derivedToSheafSingle P 0).app OP)
    ((derivedToSheafSingle P' 0).app OP') ((derivedToSheafSingle P (-(n : ℤ))).hom.app T)
    ((derivedToSheafSingle P' (-(n : ℤ))).hom.app T')
    ((derivedInverseImageSingle h (-(n : ℤ))).hom.app TP) (SP'm.map compθ)
    (shP'.inv.app TP') h0 (hη _ T T' θ)

end HodgeAtoms
