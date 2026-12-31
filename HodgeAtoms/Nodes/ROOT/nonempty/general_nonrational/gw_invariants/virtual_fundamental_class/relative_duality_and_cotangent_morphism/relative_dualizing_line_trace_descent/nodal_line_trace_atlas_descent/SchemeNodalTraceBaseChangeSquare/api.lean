module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "Rs[" f "]" =>
  Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "αs[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- Unfolding equation for `schemeShiftedLinePullback`. -/
theorem schemeShiftedLinePullback_def {C T C' T' : Scheme.{u}}
    (p : C ⟶ T) (r : C' ⟶ T') (g : T' ⟶ T) (k : C' ⟶ C)
    (sq : IsPullback k r p g) (hp : PrestableFamily p) :
    letI : PrestableFamily r := PrestableFamily.of_isPullback sq
    let b := schemeNodalDualizingLineBaseChangeIso hp sq
    let F := Scheme.Modules.pullback k
    let Q := DerivedCategory.Q (C := C'.Modules)
    let K := (CochainComplex.singleFunctor C.Modules (-1)).obj ωs[p]
    schemeShiftedLinePullback p r g k sq hp =
      αs[k].app K ≫ Q.map
        (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).app ωs[p]).hom ≫
          (CochainComplex.singleFunctor C'.Modules (-1)).map b.hom) := by
  rfl

/-- Unfolding equation for `SchemeNodalTraceBaseChangeSquare`. -/
theorem SchemeNodalTraceBaseChangeSquare_def
    (tr : SchemeNodalTraceFamily.{u})
    {C T C' T' : Scheme.{u}} {p : C ⟶ T} {r : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (sq : IsPullback k r p g) [hp : PrestableFamily p] :
    letI : PrestableFamily r := PrestableFamily.of_isPullback sq
    let c := (Scheme.Modules.derivedPushforwardBaseChange p r g k ⟨sq.w⟩).app As[C,p]
    let d := schemeShiftedLinePullback p r g k sq hp
    SchemeNodalTraceBaseChangeSquare tr sq =
      (c ≫ Rs[r].map d ≫ tr.trace r =
        Ls[g].map (tr.trace p) ≫
          (Scheme.Modules.derivedPullbackStructureSheafIso g).hom) :=
  propext ⟨fun h => h.eq, fun h => ⟨h⟩⟩

end HodgeAtoms
