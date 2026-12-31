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

/-- Two chains with a common two-arrow prefix and a common final arrow, and a central
two-factor chain on one side matching a central three-factor chain on the other, are equal
when the corresponding end objects are equal and the corresponding arrows are
heterogeneously equal. Each side keeps its own objects. -/
private theorem pullbackAssocCoherencePentagonFstMidR2HEq
    {C : Type*} [Category C] {L0 L1 L2 L3 L4 L5 R0 R1 R2 M N R4 R5 : C}
    (e0 : L0 = R0) (e1 : L1 = R1) (e2 : L2 = R2) (e4 : L4 = R4) (e5 : L5 = R5)
    {p1 : L0 ⟶ L1} {p2 : L1 ⟶ L2} {c1 : L2 ⟶ L3} {c2 : L3 ⟶ L4} {tl : L4 ⟶ L5}
    {p1' : R0 ⟶ R1} {p2' : R1 ⟶ R2} {d1 : R2 ⟶ M} {d2 : M ⟶ N} {d3 : N ⟶ R4}
    {tl' : R4 ⟶ R5}
    (hp1 : HEq p1 p1') (hp2 : HEq p2 p2') (htl : HEq tl tl')
    (hmid : HEq (d1 ≫ d2 ≫ d3) (c1 ≫ c2)) :
    HEq (p1 ≫ p2 ≫ c1 ≫ c2 ≫ tl) (p1' ≫ p2' ≫ d1 ≫ d2 ≫ d3 ≫ tl') := by
  subst e0 e1 e2 e4 e5
  obtain rfl : p1 = p1' := eq_of_heq hp1
  obtain rfl : p2 = p2' := eq_of_heq hp2
  obtain rfl : tl = tl' := eq_of_heq htl
  refine heq_of_eq ?_
  have hm := eq_of_heq hmid
  simpa only [Category.assoc] using congrArg (fun k => p1 ≫ p2 ≫ k ≫ tl) hm.symm

/-- Associativity pentagon, first projection, right part second quarter at concrete pullback
data: with `P` the first projection, `B_s` the `s`-scaled functor on `W`, `M_s` the
`s`-scaled functor on `Z`, `b` the pulled-back multiplication comparison, `a` the original
one, `theta` `mProj`, and `delta_z` the `eqToHom` reindexing from `r*(s*t)` to `(r*s)*t`
at `z`, the composite `P(delta_z); P(b_{(r*s),t}(z)); theta_{r*s}(B_t z);
a_{r,s}(P(B_t z)); M_r(M_s(theta_t(z)))` equals `P(delta_z); P(b_{(r*s),t}(z));
P(b_{r,s}(B_t z)); theta_r(B_s(B_t z)); M_r(theta_s(B_t z)); M_r(M_s(theta_t(z)))`,
in diagrammatic composition order. -/
@[blueprint "pointed_contracting_a1_action_pullback_pentagon_fst_mid_r2"]
theorem pullbackAssocCoherencePentagonFstMidR2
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
      (hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
              (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(first, T).map (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T c ⋙ atTest(aY, T))).obj z) (mul_assoc r s t).symm)) ≫
        atTest(first, T).map ((assocIso T (r * s) t).hom.app z) ≫
        (mProj T (r * s)).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z) ≫
        (A.assocIso T r s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z).fst ≫
        (A.m T r).map ((A.m T s).map ((mProj T t).hom.app z)) =
           atTest(first, T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T c ⋙ atTest(aY, T))).obj z) (mul_assoc r s t).symm)) ≫
        atTest(first, T).map ((assocIso T (r * s) t).hom.app z) ≫
        atTest(first, T).map ((assocIso T r s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) ≫
        ((mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T))).obj (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) ≫
        (A.m T r).map ((mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) ≫
        (A.m T r).map ((A.m T s).map ((mProj T t).hom.app z))) := by
  refine fun mProj assocIso hCF T r s t z => ?_
  refine eq_of_heq (pullbackAssocCoherencePentagonFstMidR2HEq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · as_aux_lemma =>
      refine CategoryTheory.Functor.map_heq (A.m T r) ?_ ?_ ?_
      · as_aux_lemma => exact rfl
      · as_aux_lemma => exact rfl
      · as_aux_lemma =>
          refine CategoryTheory.Functor.map_heq (A.m T s) ?_ ?_ ?_
          · as_aux_lemma => exact rfl
          · as_aux_lemma => exact rfl
          · as_aux_lemma => exact HEq.rfl
  · exact heq_of_eq (hCF T r s _)

end HodgeAtoms.Cones
