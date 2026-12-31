module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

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
local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]

/-- The scheme base change on the relative line, in degree `-1`. -/
def schemeShiftedLinePullback {C T C' T' : Scheme.{u}}
    (p : C ⟶ T) (r : C' ⟶ T') (g : T' ⟶ T) (k : C' ⟶ C)
    (sq : IsPullback k r p g) (hp : PrestableFamily p) :
    letI : PrestableFamily r := PrestableFamily.of_isPullback sq
    Ls[k].obj As[C,p] ⟶ As[C',r] := by
  letI : PrestableFamily r := PrestableFamily.of_isPullback sq
  let b := schemeNodalDualizingLineBaseChangeIso hp sq
  let F := Scheme.Modules.pullback k
  let Q := DerivedCategory.Q (C := C'.Modules)
  let K := (CochainComplex.singleFunctor C.Modules (-1)).obj ωs[p]
  exact αs[k].app K ≫ Q.map
    (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).app ωs[p]).hom ≫
      (CochainComplex.singleFunctor C'.Modules (-1)).map b.hom)

/-- A choice of derived trace for every prestable family of schemes. -/
structure SchemeNodalTraceFamily where
  /-- The trace from the derived pushforward of the shifted dualizing line
  to the derived structure sheaf of the base. -/
  trace {T C : Scheme.{u}} (q : C ⟶ T) [PrestableFamily q] :
    Es[C,q] ⟶ Scheme.Modules.derivedStructureSheaf T

/-- Squarewise base-change equation for a scheme nodal trace family `tr` across a
Cartesian square of schemes with prestable vertical family `p : C ⟶ T`. -/
@[blueprint "HodgeAtoms.SchemeNodalTraceBaseChangeSquare"]
structure SchemeNodalTraceBaseChangeSquare
    (tr : SchemeNodalTraceFamily.{u})
    {C T C' T' : Scheme.{u}} {p : C ⟶ T} {r : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (sq : IsPullback k r p g) [hp : PrestableFamily p] : Prop where
  /-- The derived direct-image base-change comparison followed by `Rr_*` of the shifted-line
  pullback comparison and `tr.trace r` equals `Lg^*(tr.trace p)` followed by the derived pullback
  structure-sheaf isomorphism. -/
  eq :
    letI : PrestableFamily r := PrestableFamily.of_isPullback sq
    let c := (Scheme.Modules.derivedPushforwardBaseChange p r g k ⟨sq.w⟩).app As[C,p]
    let d := schemeShiftedLinePullback p r g k sq hp
    c ≫ Rs[r].map d ≫ tr.trace r =
      Ls[g].map (tr.trace p) ≫
        (Scheme.Modules.derivedPullbackStructureSheafIso g).hom

end HodgeAtoms
