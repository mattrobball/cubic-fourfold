module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_pullback
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.action_over
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.fibre_product_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Comparing charts of two actions related by an equivalence

If an action on `W` over `X` maps by an equivalence to an action on `E` over `M`, the base change
of the first to a chart of `X` compares, by an equivariant equivalence, with every base change of
the second to the corresponding chart of `M`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
/- The component over `T` of an isomorphism of strong transformations, as an isomorphism of
functors on the fibres. -/
local notation "fibreIso(" e ", " T ")" => Cat.Hom.toNatIso (Iso.mk ((e).hom.as.app T)
  ((e).inv.as.app T) (congrArg (fun k => k.as.app T) (e).hom_inv_id)
  (congrArg (fun k => k.as.app T) (e).inv_hom_id))

/-- An action on a 2-fibre product with comparisons of its zero section and scalars with those of
an action on the first factor, compatible with all structure, is a morphism of actions given by
the first projection. -/
theorem exists_actionMorphismOver_of_laws {S : Scheme.{u}} {X E V : StackInGroupoids.{u}}
    {p : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {u : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pV : V.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X E p pX)
    (C : PointedContractingA1Action V (twoFibreProductStack p u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u) pV)
    (hlaws :
      (let W := twoFibreProductStack p u
       let qU := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u
       let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u
       ∃ (eProj : C.zeroSection ≫ first ≅ u ≫ A.zeroSection)
         (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
           C.m T s ⋙ (first.app ⟨op T⟩).toFunctor ≅
             (first.app ⟨op T⟩).toFunctor ⋙ A.m T s),
         (∀ (T : Scheme.{u}) (y : V.toSchPseudofunctor.obj ⟨op T⟩),
           let e := (C.zeroSection.app ⟨op T⟩).toFunctor.obj y
           let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
           (p.app ⟨op T⟩).toFunctor.map η ≫
             (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
               ((u.app ⟨op T⟩).toFunctor.obj y) =
           e.iso.hom ≫
             (u.app ⟨op T⟩).toFunctor.map
               ((C.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y)) ∧
         (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
           (p.app ⟨op T⟩).toFunctor.map ((mProj T s).hom.app w) ≫
             HodgeAtoms.Cones.scalarOverAt (S := S) (X := X) (Z := E) p pX
               A.action A.action_over T s w.fst ≫ w.iso.hom =
           ((C.m T s).obj w).iso.hom ≫
             (u.app ⟨op T⟩).toFunctor.map
               (HodgeAtoms.Cones.scalarOverAt (S := S) (X := V) (Z := W) qU
                 pV
                 C.action C.action_over T s w)) ∧
         (∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
           (first.app ⟨op T⟩).toFunctor.map ((C.unitIso T).hom.app w) ≫
             (mProj T 1).hom.app w =
           (A.unitIso T).hom.app w.fst) ∧
         (∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
           (first.app ⟨op T⟩).toFunctor.map ((C.zeroIso T).hom.app w) ≫
             (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
           (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
             (A.zeroSection.app ⟨op T⟩).toFunctor.map w.iso.hom) ∧
         (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
           (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
           (first.app ⟨op T⟩).toFunctor.map ((C.assocIso T s t).hom.app w) ≫
             (mProj T s).hom.app ((C.m T t).obj w) ≫
             (A.m T s).map ((mProj T t).hom.app w)) ∧
         (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
             (w : W.toSchPseudofunctor.obj ⟨op T⟩),
           let w' := (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
           (HodgeAtoms.Cones.scalarActionPullbackAt (S := S) (X := V) (Z := W) qU
             pV C.action f s
             (C.restrictSection f s) w).fst ≫
             (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
           (mProj T' (f.appTop s)).hom.app w' ≫
             HodgeAtoms.Cones.scalarActionPullbackAt (S := S) (X := X) (Z := E) p pX
               A.action f s (A.restrictSection f s) w.fst))) :
    ∃ (R : ActionMorphismOver A u C)
      (hq : R.q = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u),
      ∀ (T : Scheme.{u}) (w : (twoFibreProductStack p u).toSchPseudofunctor.obj ⟨op T⟩),
        onTest(R.over, T) w = eqToHom (by rw [hq]; rfl) ≫ w.iso.hom := by
  obtain ⟨eProj, mProj, hOver, hmOver, hunit, hzero, hmul, hres⟩ := hlaws
  refine ⟨{ q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u
            over := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p u
            zeroMod := eProj
            actMod := mProj
            zeroMod_over := fun T y => hOver T y
            actMod_over := fun T s w => hmOver T s w
            respectUnit := fun T w => hunit T w
            respectZero := fun T w => hzero T w
            respectAssoc := fun T s t w => hmul T s t w
            actMod_natural := fun {T T'} f s w => by
              have hn : ∀ x : (twoFibreProductStack p u).toSchPseudofunctor.obj ⟨op T⟩,
                  ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u).naturality
                    f.op.toLoc).hom.toNatTrans.app x = 𝟙 _ := fun _ => rfl
              rw [hn, hn]
              erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
              exact hres f s w }, rfl, fun T w => (Category.id_comp _).symm⟩

/-- Let `G` be a morphism of actions from `W` over `X` to `E` over `M`, by a fibrewise equivalence
over a fibrewise equivalence `g : X ⟶ M`. Let `u'` be a chart of `X` and `u` a chart of `M`
isomorphic to `u'` followed by `g`. The base change of the action on `W` along `u'` maps, by an
equivariant fibrewise equivalence, to every action on the base change of `E` along `u` whose first
projection is a morphism of actions. -/
theorem exists_chart_comparison {S : Scheme.{u}} {X M W E V : StackInGroupoids.{u}}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pM : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pW : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {π : E.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {g : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {A : PointedContractingA1Action M E π pM} {B : PointedContractingA1Action X W pW pX}
    (G : ActionMorphismOver A g B)
    (hG : ∀ T, (G.q.app T).toFunctor.IsEquivalence) (hg : ∀ T, (g.app T).toFunctor.IsEquivalence)
    (u' : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pV : V.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (hu' : u' ≫ pX ≅ pV)
    {u : V.toSchPseudofunctor ⟶ M.toSchPseudofunctor} (θ : u ≅ u' ≫ g)
    (C : PointedContractingA1Action V (twoFibreProductStack π u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u) pV)
    (R : ActionMorphismOver A u C)
    (hq : R.q = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u)
    (hover : ∀ (T : Scheme.{u}) (w : (twoFibreProductStack π u).toSchPseudofunctor.obj ⟨op T⟩),
      onTest(R.over, T) w = eqToHom (by rw [hq]; rfl) ≫ w.iso.hom) :
    ∃ N : EquivariantMorphism (B.pullback u' pV hu') C,
      (∀ T, (N.φ.app T).toFunctor.IsEquivalence) ∧
      Nonempty (N.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pW u' ≫ G.q) ∧
      Nonempty (N.φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pW u') := by
  obtain ⟨P, hP, hPo⟩ := B.exists_actionMorphismOver_pullback u' pV hu'
  obtain ⟨Q, hQ, hQo⟩ := G.exists_comp P
  obtain ⟨N, hN, hNo⟩ := Q.exists_of_iso θ.symm
  obtain ⟨L, hL⟩ := N.exists_equivariantMorphism_lift C R hq hover
  obtain ⟨qP, oP, zP, aP, p₁, p₂, p₃, p₄, p₅, p₆⟩ := P
  obtain ⟨qQ, oQ, zQ, aQ, q₁, q₂, q₃, q₄, q₅, q₆⟩ := Q
  obtain ⟨qN, oN, zN, aN, n₁, n₂, n₃, n₄, n₅, n₆⟩ := N
  dsimp only at hP hQ hN hPo hQo hNo hL
  subst hN hQ hP
  have ho : ∀ (T : Scheme.{u}) (w : (twoFibreProductStack pW u').toSchPseudofunctor.obj ⟨op T⟩),
      onTest(oN, T) w = (onTest(G.over, T) w.fst ≫ atTest(g, T).map w.iso.hom) ≫
        onTest(θ.symm, T) w.snd := fun T w =>
    (hNo T w).trans ((Category.id_comp _).trans (congrArg (· ≫ _) ((hQo T w).trans
      ((Category.id_comp _).trans (congrArg (fun t => _ ≫ atTest(g, T).map t)
        ((hPo T w).trans (Category.id_comp _)))))))
  refine ⟨L, fun T => ?_, ?_, ?_⟩
  · rw [hL]
    have := hG T
    have := hg T
    exact isEquivalence_of_pullback_components
      (q := (G.q.app T).toFunctor) (g := (g.app T).toFunctor)
      fibreIso(G.over, T) fibreIso(θ, T) _ (Iso.refl _) (Iso.refl _)
      (fun a => by
        have h := ho T.as.unop a
        change onTest(oN, T.as.unop) a ≫ atTest(u, T.as.unop).map (𝟙 _) =
          atTest(π, T.as.unop).map (𝟙 _) ≫ onTest(G.over, T.as.unop) a.fst ≫
            atTest(g, T.as.unop).map a.iso.hom ≫ onTest(θ.symm, T.as.unop) a.snd
        refine (congrArg (onTest(oN, T.as.unop) a ≫ ·)
          (CategoryTheory.Functor.map_id atTest(u, T.as.unop) _)).trans ?_
        refine (Category.comp_id _).trans (h.trans ?_)
        refine Eq.trans ?_ ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id atTest(π, T.as.unop) _)).trans
          (Category.id_comp _)).symm
        exact Category.assoc _ _ _)
  · rw [hL]
    exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π u _ _ oN⟩
  · rw [hL]
    exact ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π u _ _ oN⟩

end HodgeAtoms.Cones
