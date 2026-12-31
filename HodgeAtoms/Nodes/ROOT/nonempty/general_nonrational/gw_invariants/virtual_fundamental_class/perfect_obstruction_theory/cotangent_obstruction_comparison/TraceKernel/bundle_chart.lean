module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bundle_transport

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

/-- Projection for a vector bundle after restriction to a nodal scheme chart. -/
theorem nodalBundleProjectionOnChart
    {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hrep : IsRepresentableWith (fun _ _ _ => True) π)
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (Oet U) N)
    (K : DerivedCategory.{1} (DifferentialStackModules M))
    (hKle : ∃ n : ℤ, DerivedCategory.IsLE K n)
    (hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
    (U' : HodgeAtoms.NodalSchemeChart π)
    (htoBase : IsRepresentableWith (fun _ _ _ => True) U'.toBase)
    (htoBaseEt : IsRepresentableWith (HoldsViaSome @Etale) U'.toBase) :
    IsIso ((dmStackDerivedPullback U'.toBase hM
        (schemeStack_isDeligneMumford U'.base)).map
      ((canonicalProjectionMorphism.{1}
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism π hM hU)).1
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (Oet U)) 0).obj N) K)) := by
  -- Chart case: reduce to the scheme projection formula on the chart curve.
  let C := U'.curve
  let B := U'.base
  let k := U'.family
  have : CompactSpace B := U'.baseCompact
  have : QuasiSeparatedSpace B := U'.baseQuasiSeparated
  have hPrest := U'.prestable
  have := hPrest
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace k
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated k
  have hB' : IsDeligneMumford (schemeStack B) :=
    schemeStack_isDeligneMumford B
  have hC' : IsDeligneMumford (schemeStack C) :=
    schemeStack_isDeligneMumford C
  have hP : IsDeligneMumford (twoFibreProductStack π U'.toBase) :=
    twoFibreProductStack_isDeligneMumford π U'.toBase hU hM.isAlgebraicStack
      (schemeStack_isAlgebraicStack B) htoBase
  -- the cartesian square gives an equivalence with the 2-fibre product
  let P := twoFibreProductStack π U'.toBase
  let p' : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π U'.toBase
  let q' : StackInGroupoids.Hom P (schemeStack B) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} π U'.toBase
  let sq := U'.cartesian
  have hliftApp : ∀ b, ((twoFibreProductLift π U'.toBase U'.toCurve
      (schemeStackMap U'.family) (cartesianSquareCell sq)).app b).toFunctor.IsEquivalence :=
    fun b => by
      have h := twoCartesianSquareAt_lift_app_isEquivalence sq.square U'.toCurve
        (schemeStackMap U'.family) sq.apex_eq sq.fst_heq sq.snd_heq b
      rwa [cartesianSquareCell_eq sq] at h
  letI : ∀ b, ((twoFibreProductLift π U'.toBase U'.toCurve
      (schemeStackMap U'.family) (cartesianSquareCell sq)).app b).toFunctor.IsEquivalence :=
    hliftApp
  let lift := twoFibreProductLift π U'.toBase U'.toCurve (schemeStackMap U'.family)
    (cartesianSquareCell sq)
  let e := lift.equivalenceOfIsEquivalence
  have aCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (e.hom.vcomp q') (schemeStackMap U'.family) :=
    twoFibreProductLift_sndIso π U'.toBase U'.toCurve (schemeStackMap U'.family)
      (cartesianSquareCell sq)
  exact nodalBundleProjectionViaEquivalence π hU hM hrep N hN K hKle hKqc U'
    htoBaseEt hP e aCell

end HodgeAtoms.Stack
