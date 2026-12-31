module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Nodal trace base change on each composite scheme test, with an optional condition
on the same cartesian square and nodal charts. -/
def nodalTraceOnCompositeSchemeTestsWith
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescentSystem tr)
    (extra : Option (∀ {Y S : StackInGroupoids.{u}} {k : StackInGroupoids.Hom Y U}
      {m : StackInGroupoids.Hom S M} {q : StackInGroupoids.Hom Y S},
      @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y.toSchPseudofunctor π m k q →
      IsDeligneMumford Y → IsDeligneMumford S → hasAffineNodalSchemeCharts q → Prop)) : Prop :=
  let respectsPasting {X S B U V T : SchPseudofunctor.{u}}
      (π : X ⟶ S) (p : S ⟶ B) (a : T ⟶ B) (k : U ⟶ X) (m : V ⟶ S)
      (kT : U ⟶ T) (mT : V ⟶ T) (πT : U ⟶ V)
      (cell : k ≫ π ≅ πT ≫ m) (overT : πT ≫ mT ≅ kT)
      (inner : m ≫ p ≅ mT ≫ a) (outer : k ≫ (π ≫ p) ≅ kT ≫ a) : Prop :=
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      inner.inv cell.inv
    outer.inv = (overT.inv ▷ a) ≫ pasted
  ∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) B),
    let MT := twoFibreProductStack p a
    let toB : StackInGroupoids.Hom U B := Pseudofunctor.StrongTrans.vcomp
      (F := U.toSchPseudofunctor) (G := M.toSchPseudofunctor) (H := B.toSchPseudofunctor) π p
    let UT := twoFibreProductStack toB a
    let m : StackInGroupoids.Hom MT M := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} p a
    let k : StackInGroupoids.Hom UT U := TauCeti.Stack.twoFiberProduct.fst.{u+1, u} toB a
    let mT : StackInGroupoids.Hom MT (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} p a
    let kT : StackInGroupoids.Hom UT (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u+1, u} toB a
    ∃ (hMT : IsDeligneMumford MT) (hUT : IsDeligneMumford UT)
      (πT : StackInGroupoids.Hom UT MT)
      (sq : TwoCartesianSquare π m)
      (hSq : sq.apex = UT.toSchPseudofunctor ∧ HEq sq.fst k ∧ HEq sq.snd πT)
      (overT : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := UT.toSchPseudofunctor) (G := (schemeStack T).toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (F := UT.toSchPseudofunctor)
          (G := MT.toSchPseudofunctor) (H := (schemeStack T).toSchPseudofunctor) πT mT) kT)
      (hcT : hasAffineNodalSchemeCharts πT),
      let sqAt := TwoCartesianSquareAt.mk sq hSq.1 hSq.2.1 hSq.2.2
      let cell := cartesianSquareCell (f := π) (a := m) (k := k) (p := πT) sqAt
      -- Use exactly the trace comparison specified by the descent system.
      let traceComparison := (fun {comparison : Prop} (_ : comparison) => comparison)
        (D.traceBaseChange (X := U) (S := M) (Y := UT) (T := MT)
          (f := π) (a := m) (k := k) (p := πT)
          sqAt hU hM hUT hMT hc hcT)
      respectsPasting π p a k m kT mT πT cell overT
        (twoFibreProductComm.{u,u+1} p a) (twoFibreProductComm.{u,u+1} toB a) ∧
      match extra with
      | none => traceComparison
      | some condition => traceComparison ∧ condition sqAt hUT hMT hcT

/-- Compatibility of nodal duality descent on the two pullbacks along a scheme test of a composite. -/
@[blueprint "nodal_trace_on_composite_scheme_tests"]
def nodalTraceOnCompositeSchemeTests
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescentSystem tr) : Prop :=
  nodalTraceOnCompositeSchemeTestsWith π p hU hM hc D none

end HodgeAtoms
