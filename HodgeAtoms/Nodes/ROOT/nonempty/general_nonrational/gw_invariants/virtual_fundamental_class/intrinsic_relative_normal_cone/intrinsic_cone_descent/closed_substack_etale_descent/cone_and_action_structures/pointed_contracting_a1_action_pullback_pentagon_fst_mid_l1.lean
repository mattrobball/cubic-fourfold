module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pullback_assoc_coherence_map_merge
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

/-- Abstract form of the first-projection pentagon step (`fst_mid_l1`): for functors
`P`, the scaled functors on the source (`Br`, `Bs`, `Bt`, `Bst`, `Brst`) and on the
target (`Mr`, `Ms`, `Mst`, `Mt`), projection comparisons `θr`, `θs`, `θt`, `θst` as
natural isomorphisms whose components are `P` after scaling to scaled `P`, a target
comparison `ast` as a natural isomorphism, and pulled-back comparisons `br` and
`bst` satisfying naturality `hnat` and multiplication compatibility `hCF` as stated,
the composite at `z` obtained from `br` and `bst` by `P.map`, then the `θr`
component at `Bs(Bt(z))`, then `Mr.map` of the `θs` component at `Bt(z)`, then
`Mr.map (Ms.map ...)` of the `θt` component at `z`, equals the composite of
`P.map br`, the `θr` component at `Bst(z)`, `Mr.map` of the `θst` component at
`z`, and `Mr.map` of the `ast` component at `P(z)`. -/
theorem pullbackAssocCoherencePentagonFstMidL1Abstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {P : C₁ ⥤ C₂} {Br Bs Bt Bst Brst : C₁ ⥤ C₁} {Mr Ms Mst Mt : C₂ ⥤ C₂}
    (θr : Br ⋙ P ≅ P ⋙ Mr) (θs : Bs ⋙ P ≅ P ⋙ Ms) (θt : Bt ⋙ P ≅ P ⋙ Mt)
    (θst : Bst ⋙ P ≅ P ⋙ Mst) (ast : Mst ≅ Mt ⋙ Ms)
    {z : C₁}
    (br : Brst.obj z ⟶ Br.obj (Bst.obj z))
    (bst : Bst.obj z ⟶ Bs.obj (Bt.obj z))
    (hnat : P.map (Br.map bst) ≫ θr.hom.app (Bs.obj (Bt.obj z)) =
      θr.hom.app (Bst.obj z) ≫ Mr.map (P.map bst))
    (hCF : P.map bst ≫ θs.hom.app (Bt.obj z) ≫ Ms.map (θt.hom.app z) =
      θst.hom.app z ≫ ast.hom.app (P.obj z)) :
    P.map (br ≫ Br.map bst) ≫ θr.hom.app (Bs.obj (Bt.obj z)) ≫
        Mr.map (θs.hom.app (Bt.obj z)) ≫ Mr.map (Ms.map (θt.hom.app z)) =
      P.map br ≫ θr.hom.app (Bst.obj z) ≫ Mr.map (θst.hom.app z) ≫
        Mr.map (ast.hom.app (P.obj z)) := by
  have hm2 : Mr.map (P.map bst) ≫ Mr.map (θs.hom.app (Bt.obj z)) ≫
        Mr.map (Ms.map (θt.hom.app z)) =
      Mr.map (θst.hom.app z) ≫ Mr.map (ast.hom.app (P.obj z)) := by
    have hm := congrArg Mr.map hCF
    rw [Functor.map_comp] at hm
    rw [Functor.map_comp] at hm
    rw [Functor.map_comp] at hm
    exact hm
  rw [Functor.map_comp, Category.assoc]
  nth_rewrite 2 [← Category.assoc]
  rw [hnat, Category.assoc, hm2]

/-- Paste `p = f ≫ q`, `q ≫ a' = th' ≫ m` and `m ≫ b' ≫ c' = d' ≫ e'`, where each arrow of
the two composites in the conclusion keeps its own objects and is only heterogeneously equal
to the arrow used in these three equations. -/
private theorem pullbackAssocCoherencePentagonFstMidL1HEq
    {C : Type*} [Category C] {L0 L1 L2 L3 L4 R0 R1 R2 R3 R4 S0 S1 S2 S3 S4 S5 T2 T3 : C}
    (e0 : L0 = S0) (e1 : L1 = S2) (e2 : L2 = S3) (e3 : L3 = S4) (e4 : L4 = S5)
    (f0 : R0 = S0) (f1 : R1 = S1) (f2 : R2 = T2) (f3 : R3 = T3) (f4 : R4 = S5)
    {p : L0 ⟶ L1} {a : L1 ⟶ L2} {b : L2 ⟶ L3} {c : L3 ⟶ L4}
    {a0 : R0 ⟶ R1} {th : R1 ⟶ R2} {d : R2 ⟶ R3} {e : R3 ⟶ R4}
    {f : S0 ⟶ S1} {q : S1 ⟶ S2} {a' : S2 ⟶ S3} {b' : S3 ⟶ S4} {c' : S4 ⟶ S5}
    {th' : S1 ⟶ T2} {m : T2 ⟶ S3} {d' : T2 ⟶ T3} {e' : T3 ⟶ S5}
    (hp : HEq p (f ≫ q)) (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (h0 : HEq a0 f)
    (hth : HEq th th') (hd : HEq d d') (he : HEq e e')
    (hn : q ≫ a' = th' ≫ m) (hm : m ≫ b' ≫ c' = d' ≫ e') :
    HEq (p ≫ a ≫ b ≫ c) (a0 ≫ th ≫ d ≫ e) := by
  subst e0 e1 e2 e3 e4 f0 f1 f2 f3 f4
  cases hp; cases ha; cases hb; cases hc; cases h0; cases hth; cases hd; cases he
  refine heq_of_eq ?_
  rw [Category.assoc, reassoc_of% hn, hm]

/-- Associativity pentagon, first projection, left part first quarter at concrete pullback
data: with `P` the first projection, `B_u` the `u`-scaled action on `W`, `M_u` the
`u`-scaled action on `Z`, `b` the pulled-back multiplication comparison and
`theta_u` the `mProj` comparison `P` after `B_u` to `M_u` after `P`, the stated
composite at `z` equals the composite obtained by first applying naturality of
`theta_r` (`hNatPr`) and then applying `M_r` to multiplication compatibility
(`hCF`) at `(s, t, z)`. -/
@[blueprint "pointed_contracting_a1_action_pullback_pentagon_fst_mid_l1"]
theorem pullbackAssocCoherencePentagonFstMidL1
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
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (hNatPr : ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
          atTest(first, T).map (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T r ⋙ atTest(aY, T))).map ((assocIso T s t).hom.app z)) ≫
              (mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T))).obj (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) =
            (mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(aY, T))).obj z) ≫
              (A.m T r).map (atTest(first, T).map ((assocIso T s t).hom.app z))),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(first, T).map ((assocIso T r (s * t)).hom.app z ≫
          ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T r ⋙ atTest(aY, T))).map ((assocIso T s t).hom.app z)) ≫
        ((mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T))).obj (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) ≫
        (A.m T r).map ((mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z)) ≫
        (A.m T r).map ((A.m T s).map ((mProj T t).hom.app z))) =
      atTest(first, T).map ((assocIso T r (s * t)).hom.app z) ≫
        (mProj T r).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(aY, T))).obj z) ≫
        (A.m T r).map ((mProj T (s * t)).hom.app z) ≫
        (A.m T r).map ((A.assocIso T s t).hom.app z.fst) := by
  refine fun mProj assocIso hCF hNatPr T r s t z => ?_
  -- Every object equality and arrow comparison is its own auxiliary lemma: checked all at
  -- once, the kernel unfolds the concrete scaled functors and runs out of time.
  refine eq_of_heq (pullbackAssocCoherencePentagonFstMidL1HEq
    (f := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g).app ⟨op T⟩).toFunctor.map
      ((assocIso T r (s * t)).hom.app z))
    ?e0 ?e1 ?e2 ?e3 ?e4 ?f0 ?f1 ?f2 ?f3 ?f4 ?hp ?ha ?hb ?hc ?h0 ?hth ?hd ?he
    (hNatPr T r s t z)
    (pullbackAssocCoherenceMapMerge (A.m T r) (hCF T s t z)))
  case hp => as_aux_lemma => exact heq_of_eq (Functor.map_comp _ _ _)
  case ha => as_aux_lemma => exact HEq.rfl
  case hb => as_aux_lemma => exact HEq.rfl
  case hc => as_aux_lemma => exact HEq.rfl
  case h0 => as_aux_lemma => exact HEq.rfl
  case hth => as_aux_lemma => exact HEq.rfl
  case hd => as_aux_lemma => exact HEq.rfl
  case he =>
    as_aux_lemma =>
      refine CategoryTheory.Functor.map_heq (A.m T r) ?_ ?_ ?_
      · as_aux_lemma => exact rfl
      · as_aux_lemma => exact rfl
      · as_aux_lemma => exact HEq.rfl
  all_goals as_aux_lemma => exact rfl

end HodgeAtoms.Cones
