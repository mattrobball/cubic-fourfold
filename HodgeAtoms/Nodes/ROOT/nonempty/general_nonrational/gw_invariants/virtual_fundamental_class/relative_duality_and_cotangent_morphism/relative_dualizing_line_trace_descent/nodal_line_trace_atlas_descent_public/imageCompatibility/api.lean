module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.imageCompatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.imageCompatibility

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)





set_option quotPrecheck false in
local notation "Rs[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]

/-- Image compatibility consists of the flat comparison and the equation for the image maps. -/
theorem NodalChartRefinement.imageCompatibility_def
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (b : NodalTraceChartComparison (hX := hX) (hS := hS) ω U) (c : NodalTraceChartComparison (hX := hX) (hS := hS) ω V) :
    r.imageCompatibility b c ↔ (by
      letI : PrestableFamily U.family := U.prestable
      letI : PrestableFamily V.family := V.prestable
      let g := r.baseMap
      let aE := E[schemeStackMap g,DM[U.base],DM[V.base]]
      let A := As[U.curve,U.family]
      let F := Rs[V.family]
      let χ := dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap g) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])
      let m := (Scheme.Modules.derivedPushforwardBaseChange U.family V.family g r.curveMap
        ⟨r.cartesian.w⟩).app A
      let lineBaseChange := schemeShiftedLinePullback U.family V.family g r.curveMap
        r.cartesian U.prestable
      let nativePullback := (nativeEtaleDerivedPullbackComparison g).app Es[U.curve,U.family]
      exact SchemeEtaleZariski.IsSchemeDerivedFlatBaseChangeComparison U.family g V.family
          r.curveMap r.cartesian A ∧
        χ.inv.app (nodalLineImage f hX hS ω) ≫ (L(aE)).map b.image.hom ≫ nativePullback ≫
          (J[V.base]).map (m ≫ F.map lineBaseChange) = c.image.hom) := by
  refine Iff.trans (Iff.of_eq (NodalChartRefinement.imageCompatibility.eq_def r b c)) ?_
  refine and_congr Iff.rfl (iff_of_eq ?_)
  refine congrArg (fun m => m = c.image.hom) ?_
  refine congrArg₂ CategoryStruct.comp ?_ ?_
  · as_aux_lemma => rfl
  refine congrArg₂ CategoryStruct.comp ?_ ?_
  · as_aux_lemma => rfl
  refine congrArg₂ CategoryStruct.comp ?_ ?_
  · as_aux_lemma => rfl
  refine congrArg (J[V.base]).map ?_
  refine congrArg₂ CategoryStruct.comp ?_ ?_
  · as_aux_lemma =>
      let : PrestableFamily U.family := U.prestable
      let m := Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap
        r.curveMap ⟨r.cartesian.w⟩
      refine congrArg₂ (γ := type_of% (m.app As[U.curve,U.family]))
        (fun (t : type_of% m) (h : U.family ≫ 𝟙 U.base = U.family) =>
        NatTrans.app t ((DerivedCategory.singleFunctor (Scheme.Modules U.curve) (-1)).obj
          (schemeNodalDualizingLine (𝟙 U.base) U.family U.family h))) ?_ ?_
      · rfl
      · rfl
  refine congrArg (Stacks.Duality.derivedPushforward V.family).map ?_
  as_aux_lemma => rfl

end HodgeAtoms
