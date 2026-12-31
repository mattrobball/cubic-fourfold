module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.restriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}
attribute [local instance] Q_locallySmall

private lemma restrict_tail {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (L : A ⥤ B) (F : C ⥤ B)
    {a₀ a₁ a₂ a₃ a₄ : A} {d e f : B} {c₀ c₁ : C}
    (i : d ⟶ L.obj a₀) (j₀ : a₀ ⟶ a₁) (j₁ : a₁ ⟶ a₂) (j₂ : a₂ ⟶ a₃) (k : a₃ ⟶ a₄)
    (q : L.obj a₄ ⟶ f) (r : L.obj a₃ ⟶ e) (s : e ⟶ f)
    (v₀ : d ⟶ F.obj c₀) (v₂ : F.obj c₁ ⟶ e) (v v' : c₀ ⟶ c₁)
    (h : i ≫ L.map (j₀ ≫ j₁ ≫ j₂) ≫ r = v₀ ≫ F.map v ≫ v₂)
    (h' : L.map k ≫ q = r ≫ s) (hv : v = v') :
    v₀ ≫ F.map v' ≫ v₂ ≫ s = i ≫ L.map (j₀ ≫ j₁ ≫ j₂ ≫ k) ≫ q := by
  subst v'
  simpa only [Category.assoc, Functor.map_comp, h'] using congrArg (· ≫ s) h.symm

private lemma comma_eq {C : Type*} [Category* C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,1}}
    (α : F ⟶ H) (β : G ⟶ H) {Y Z : Cᵒᵖ} (u : Y ⟶ Z)
    (a : F.obj ⟨Y⟩) (b : G.obj ⟨Y⟩)
    {A B : Type*} [Category* A] [Category* B]
    (M : A ⥤ H.obj ⟨Y⟩) (N : B ⥤ H.obj ⟨Z⟩)
    {x y : A} {x' y' : B} {e : H.obj ⟨Y⟩} {r : H.obj ⟨Z⟩}
    (i : (α.app ⟨Y⟩).toFunctor.obj a = M.obj x) (j : x ≅ y) (k : M.obj y = e)
    (l : (β.app ⟨Y⟩).toFunctor.obj b ≅ e)
    (i' : (α.app ⟨Z⟩).toFunctor.obj ((F.map u.toLoc).toFunctor.obj a) = N.obj x')
    (j' : x' ≅ y') (k' : N.obj y' = r)
    (l' : (β.app ⟨Z⟩).toFunctor.obj ((G.map u.toLoc).toFunctor.obj b) ≅ r)
    (delta : (H.map u.toLoc).toFunctor.obj e ⟶ r) (v : x' ⟶ y')
    (h : (α.naturality u.toLoc).hom.toNatTrans.app a ≫
      (H.map u.toLoc).toFunctor.map (eqToHom i ≫ M.map j.hom ≫ eqToHom k) ≫ delta =
      eqToHom i' ≫ N.map v ≫ eqToHom k')
    (h' : (H.map u.toLoc).toFunctor.map l.inv ≫
      (β.naturality u.toLoc).inv.toNatTrans.app b = delta ≫ l'.inv)
    (hv : v = j'.hom) :
    (⟨(F.map u.toLoc).toFunctor.obj a, (G.map u.toLoc).toFunctor.obj b,
      eqToIso i' ≪≫ N.mapIso j' ≪≫ eqToIso k' ≪≫ l'.symm⟩ : TauCeti.Stack.twoFiberProduct.Fiber α β Z) =
    (TauCeti.Stack.twoFiberProduct.map α β u).obj
      ⟨a, b, eqToIso i ≪≫ M.mapIso j ≪≫ eqToIso k ≪≫ l.symm⟩ := by
  refine congrArg (fun e => (⟨(F.map u.toLoc).toFunctor.obj a, (G.map u.toLoc).toFunctor.obj b,
    e⟩ : TauCeti.Stack.twoFiberProduct.Fiber α β Z)) (Iso.ext ?_)
  exact restrict_tail (H.map u.toLoc).toFunctor N
    ((α.naturality u.toLoc).hom.toNatTrans.app a) (eqToHom i) (M.map j.hom) (eqToHom k)
    l.inv ((β.naturality u.toLoc).inv.toNatTrans.app b) delta l'.inv
    (eqToHom i') (eqToHom k') v j'.hom h h' hv

/-- The point of the atlas pullback over a restricted torsor section is
the restriction of the original point. -/
lemma restricted_point_comp (S : ConeQuotientSetup X) {T : Over X}
    (t : (schemeStack T.left).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (x : S.Q.obj ⟨op T⟩)
    {U V : Over X} (f : U ⟶ T) (u : V ⟶ U) (c : U ⟶ S.H)
    (v : S.trivialQuotObj U c ≅ (S.Q.map f.op.toLoc).toFunctor.obj x)
    (v' : S.trivialQuotObj V (u ≫ c) ≅
        (S.Q.map (f.op.toLoc ≫ u.op.toLoc)).toFunctor.obj x)
    (hv : (S.trivialQuotObjPullIso u c).inv ≫ (S.Q.map u.op.toLoc).toFunctor.map v.hom ≫
      (S.Q.mapComp f.op.toLoc u.op.toLoc).inv.toNatTrans.app x = v'.hom)
    (s' : (S.atlasTrans.app ⟨op V.left⟩).toFunctor.obj
      (((schemeStack S.H.left).toSchPseudofunctor.map u.left.op.toLoc).toFunctor.obj ⟨⟨c.left⟩⟩) =
      (S.fibFunctor V).obj (S.trivialQuotObj V (u ≫ c)))
    (l : (t.app ⟨op U.left⟩).toFunctor.obj ⟨⟨f.left⟩⟩ ≅
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.fibFunctor T).obj x))
    (l' : (t.app ⟨op V.left⟩).toFunctor.obj
        (((schemeStack T.left).toSchPseudofunctor.map u.left.op.toLoc).toFunctor.obj ⟨⟨f.left⟩⟩) ≅
      (S.Z.X.toSchPseudofunctor.map (f.left.op.toLoc ≫ u.left.op.toLoc)).toFunctor.obj
        ((S.fibFunctor T).obj x))
    (hbase : (S.Z.X.toSchPseudofunctor.map u.left.op.toLoc).toFunctor.map l.inv ≫
        (t.naturality u.left.op.toLoc).inv.toNatTrans.app ⟨⟨f.left⟩⟩ =
      (S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc u.left.op.toLoc).inv.toNatTrans.app
        ((S.fibFunctor T).obj x) ≫ l'.inv)
    (r : (S.fibFunctor U).obj ((S.Q.map f.op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.fibFunctor T).obj x))
    (r' : (S.fibFunctor V).obj ((S.Q.map (f.op.toLoc ≫ u.op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (f.left.op.toLoc ≫ u.left.op.toLoc)).toFunctor.obj ((S.fibFunctor T).obj x)) :
    let o : CategoricalPullback (S.atlasTrans.app ⟨op U.left⟩).toFunctor
        (t.app ⟨op U.left⟩).toFunctor :=
      { fst := ⟨⟨c.left⟩⟩
        snd := ⟨⟨f.left⟩⟩
        iso := eqToIso (S.atlasTrans_objOver U c) ≪≫
          (S.fibFunctor U).mapIso v ≪≫
          eqToIso r ≪≫ l.symm }
    let o' : CategoricalPullback (S.atlasTrans.app ⟨op V.left⟩).toFunctor
        (t.app ⟨op V.left⟩).toFunctor :=
      { fst := ((schemeStack S.H.left).toSchPseudofunctor.map u.left.op.toLoc).toFunctor.obj ⟨⟨c.left⟩⟩
        snd := ((schemeStack T.left).toSchPseudofunctor.map u.left.op.toLoc).toFunctor.obj ⟨⟨f.left⟩⟩
        iso := eqToIso s' ≪≫
          (S.fibFunctor V).mapIso v' ≪≫
          eqToIso r' ≪≫ l'.symm }
    o' = (TauCeti.Stack.twoFiberProduct.map S.atlasTrans t u.left.op).obj o := by
  intro o o'
  have h := S.atlas_restriction_path f u x c v.hom s' r r'
  have hfinal := comma_eq S.atlasTrans t u.left.op ⟨⟨c.left⟩⟩ ⟨⟨f.left⟩⟩
    (S.fibFunctor U) (S.fibFunctor V) (S.atlasTrans_objOver U c) v r l s' v' r' l'
    ((S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc u.left.op.toLoc).inv.toNatTrans.app
      ((S.fibFunctor T).obj x))
    ((S.trivialQuotObjPullIso u c).inv ≫ (S.Q.map u.op.toLoc).toFunctor.map v.hom ≫
      (S.Q.mapComp f.op.toLoc u.op.toLoc).inv.toNatTrans.app x)
    h hbase hv
  with_reducible_and_instances exact hfinal

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
