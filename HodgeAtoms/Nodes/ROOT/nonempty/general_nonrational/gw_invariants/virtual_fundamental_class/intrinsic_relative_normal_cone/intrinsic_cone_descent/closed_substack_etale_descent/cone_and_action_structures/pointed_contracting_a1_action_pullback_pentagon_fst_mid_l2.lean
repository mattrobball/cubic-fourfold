module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import TauCeti.CategoryTheory.EqToHom

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

/-- Postcompose a square with one more arrow. The two sides may name their end objects
differently, so each side keeps its own objects and the equalities between them are inputs. -/
private theorem pullbackAssocCoherencePentagonFstMidL2Abstract
    {C : Type*} [Category C] {X0 X1 X2 X3 X4 X0' Y X3' X4' : C}
    (e0 : X0 = X0') (e3 : X3 = X3') (e4 : X4 = X4')
    {m1 : X0 ⟶ X1} {m2 : X1 ⟶ X2} {m3 : X2 ⟶ X3} {m4 : X3 ⟶ X4}
    {n1 : X0' ⟶ Y} {n2 : Y ⟶ X3'} {m4' : X3' ⟶ X4'}
    (hm : HEq m4 m4') (h : HEq (m1 ≫ m2 ≫ m3) (n1 ≫ n2)) :
    HEq (m1 ≫ m2 ≫ m3 ≫ m4) (n1 ≫ n2 ≫ m4') := by
  subst e0 e3 e4
  cases hm
  refine heq_of_eq ?_
  simpa only [Category.assoc] using congrArg (fun k => k ≫ m4) (eq_of_heq h)

/-- Associativity pentagon, first projection, left part second quarter at concrete pullback
data. With `P_T` the first-projection functor at `T`, `B_u` the scaled functor on the pullback
stack at `T`, `M_u = A.m T u` the scaled functor on `Z` at `T`, `b_{u,v} = assocIso T u v`,
`a_{u,v} = A.assocIso T u v` and `theta_u = mProj T u`, and assuming the multiplication
compatibility `hMulCompat` (the composite `P_T.map (b_{u,v} at w) ≫ theta_u at (B_v w) ≫
M_u.map (theta_v at w)` equals `theta_{u*v} at w ≫ a_{u,v} at w.fst`), the conclusion is
`P_T.map (b_{r, s*t} at z) ≫ theta_r at (B_{s*t} z) ≫ M_r.map (theta_{s*t} at z) ≫
M_r.map (a_{s,t} at z.fst) = theta_{r*(s*t)} at z ≫ a_{r, s*t} at z.fst ≫
M_r.map (a_{s,t} at z.fst)`, where the last factor on each side is `M_r` applied to the
separate comparison `a_{s,t}` at `z.fst`. -/
@[blueprint "pointed_contracting_a1_action_pullback_pentagon_fst_mid_l2"]
theorem pullbackAssocCoherencePentagonFstMidL2
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T)) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T)))
      (hMulCompat : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
              (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(first, T).map ((assocIso T r (s * t)).hom.app z) ≫
        (mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(aY, T))).obj z) ≫
        (A.m T r).map ((mProj T (s * t)).hom.app z) ≫
        (A.m T r).map ((A.assocIso T s t).hom.app z.fst) =
           (mProj T (r * (s * t))).hom.app z ≫
        (A.assocIso T r (s * t)).hom.app z.fst ≫
        (A.m T r).map ((A.assocIso T s t).hom.app z.fst) := by
  intro W qY first mProj assocIso hMulCompat T r s t z
  -- every arrow is read off the goal, so none of them is written a second time.
  refine eq_of_heq (pullbackAssocCoherencePentagonFstMidL2Abstract ?_ ?_ ?_ ?_ ?_)
  · exact rfl
  · exact rfl
  · exact rfl
  · exact CategoryTheory.Functor.map_heq (A.m T r) rfl rfl HEq.rfl
  · exact heq_of_eq (hMulCompat T r (s * t) z)

end HodgeAtoms.Cones
