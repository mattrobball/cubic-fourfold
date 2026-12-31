module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transitionUnique
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Recover the underlying scheme map from the transported chart map. -/
theorem sliceBase_of_chartMap {U V T : Scheme.{0}}
    {F : LocallyDiscrete (Over V)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {G : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h : V ⟶ U) (x : (totalProj F).Fiber T) (y : (totalProj G).Fiber T)
    (e : y.1.base.hom = eqToHom (y.2.trans x.2.symm) ≫ x.1.base.hom ≫ h) :
    SliceExtension.g y = SliceExtension.g x ≫ h := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change x.base.left = T at hx
  change y.base.left = T at hy
  subst T
  rcases x with ⟨X,xx⟩
  rcases y with ⟨Y,yy⟩
  rcases X with ⟨X,_,_⟩
  rcases Y with ⟨Y,_,_⟩
  change Y = X at hy
  subst Y
  erw [eqToHom_refl, Category.id_comp] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- The unit of a pushforward forces its morphism of stacks to lie over the chart map. -/
theorem conormalQuotientTransition_over {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (p : conormalQuotientTransitionModel d d' h a c g)
    : Nonempty (g ≫ (conormalTranslationQuotient d).toBase ≅
      (conormalTranslationQuotient d').toBase ≫ schemeStackMap h) := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  let α := g ≫ (conormalTranslationQuotient d).toBase
  let β : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    (conormalTranslationQuotient d').toBase ≫ schemeStackMap h
  let F := Pseudofunctor.CoGrothendieck.map α
  let G := Pseudofunctor.CoGrothendieck.map β
  have fib (x : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck) :
      (F.obj x).fiber = (G.obj x).fiber := by
    have he := sliceBase_of_chartMap h x.fiber ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber
      (p.overChart x)
    exact congrArg (fun f : x.base ⟶ U => ULift.up (Discrete.mk f)) he
  let e : F ≅ G := NatIso.ofComponents (fun x =>
    (Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor x.base).mapIso
      (eqToIso (fib x))) (by
        intro x y f
        apply schemeStack_arrow_ext
        exact (Category.comp_id f.base).trans (Category.id_comp _).symm)
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic (d₁ := α) (d₂ := β) e (fun _ => rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The chart square is determined by its first leg and the compatibility of that
leg over the source stack. The second leg is fixed by the chart projections. -/
theorem chartForwardSquare {X N Z Y : StackInGroupoids.{0}} {U V : Scheme.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : V ⟶ U) (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    {p : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor}
    (a : Z.toSchPseudofunctor ⟶ (twoFibreProductStack π u).toSchPseudofunctor)
    (b : Y.toSchPseudofunctor ⟶ (twoFibreProductStack π v).toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (ha : a ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ p)
    (hb : b ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅ q)
    (hg : g ≫ p ≅ q ≫ schemeStackMap h)
    (τ : (g ≫ a) ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π u ≅
      b ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π v) :
    let R := normalFibreRestriction (X := X) (N := N) π u v h cell.symm
    let r := TauCeti.Stack.twoFiberProduct.snd.{1,0} π u
    let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} π v
    let er : R ≫ r ≅ s ≫ schemeStackMap h := TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _
    let σ : (g ≫ a) ≫ r ≅ (b ≫ R) ≫ r :=
      α_ g a r ≪≫ whiskerLeftIso g ha ≪≫ hg ≪≫ whiskerRightIso hb.symm _ ≪≫
        α_ b s _ ≪≫ whiskerLeftIso b er.symm ≪≫ (α_ b R r).symm
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : Y.toSchPseudofunctor.obj T),
      let l := ((g ≫ a).app T).toFunctor.obj x
      let k := (b.app T).toFunctor.obj x
      (π.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app x) ≫
        k.iso.hom ≫ (cell.hom.as.app T).toNatTrans.app k.snd =
        l.iso.hom ≫ (u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x)) →
    Nonempty (g ≫ a ≅ b ≫ R) := by
  intro R r s er σ H
  let t := TauCeti.Stack.twoFiberProduct.fst.{1,0} π u
  let e : R ≫ t ≅ TauCeti.Stack.twoFiberProduct.fst.{1,0} π v :=
    TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _
  let θ := τ ≪≫ whiskerLeftIso b e.symm ≪≫ (α_ b R t).symm
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk π u θ σ ?_⟩
  ext T x
  let l := ((g ≫ a).app T).toFunctor.obj x
  let k := (b.app T).toFunctor.obj x
  change (π.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (k.iso.hom ≫ (cell.hom.as.app T).toNatTrans.app k.snd ≫ 𝟙 _) ≫ 𝟙 _ =
    𝟙 _ ≫ l.iso.hom ≫ 𝟙 _ ≫ (u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x)
  simpa only [Category.id_comp, Category.comp_id] using H T x

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to compare the first legs for the geometric pushforward chosen
from the differential square. All other transition models yield the same square. -/
theorem chartForwardSquare_of_push {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (w : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (hf : w.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f)
    (hk : w.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app H ≫ k)
    {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    (a : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶
      (twoFibreProductStack π u).toSchPseudofunctor)
    (b : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (twoFibreProductStack π v).toSchPseudofunctor)
    (ha : a ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ (conormalTranslationQuotient d).toBase)
    (hb : b ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅ (conormalTranslationQuotient d').toBase) :
    let push := exists_conormalChangePushforward d d' h hH hH' f k w hf hk
    let g := push.choose
    let hg := (conormalQuotientTransition_over d d' h _ _ g push.choose_spec.some).some
    ∀ (τ : (g ≫ a) ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π u ≅
      b ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π v),
    let R := normalFibreRestriction (X := X) (N := N) π u v h cell.symm
    let r := TauCeti.Stack.twoFiberProduct.snd.{1,0} π u
    let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} π v
    let er : R ≫ r ≅ s ≫ schemeStackMap h := TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _
    let σ : (g ≫ a) ≫ r ≅ (b ≫ R) ≫ r :=
      α_ g a r ≪≫ whiskerLeftIso g ha ≪≫ hg ≪≫ whiskerRightIso hb.symm _ ≪≫
        α_ b s _ ≪≫ whiskerLeftIso b er.symm ≪≫ (α_ b R r).symm
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (conormalTranslationQuotient d').X.toSchPseudofunctor.obj T),
      let l := ((g ≫ a).app T).toFunctor.obj x
      let k := (b.app T).toFunctor.obj x
      (π.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app x) ≫
        k.iso.hom ≫ (cell.hom.as.app T).toNatTrans.app k.snd =
        l.iso.hom ≫ (u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x)) →
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ a ≅ b ≫ R) := by
  intro push g hg τ R r s er σ hτ g' p'
  obtain ⟨i⟩ := conormalQuotientTransitionModel_unique d d' h _ _ g' g p' push.choose_spec.some
  obtain ⟨j⟩ := chartForwardSquare h cell a b g ha hb hg τ hτ
  exact ⟨whiskerRightIso i a ≪≫ j⟩

end HodgeAtoms.Stack.CotangentLocal
