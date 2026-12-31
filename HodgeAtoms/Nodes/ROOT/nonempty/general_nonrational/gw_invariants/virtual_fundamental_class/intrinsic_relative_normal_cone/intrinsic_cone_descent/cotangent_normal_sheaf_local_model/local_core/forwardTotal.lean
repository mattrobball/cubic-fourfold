module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOver
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

universe t s t' s'

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option backward.isDefEq.respectTransparency false in
/-- A comparison in a fully faithful presentation over the prescribed base arrow
suffices for every transition of the given conormal square. -/
theorem chartForwardSquare_of_total {U V : Scheme.{0}}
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
    (hb : b ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅ (conormalTranslationQuotient d').toBase)
    {D : Type t} [Category.{s} D] {B : Type t'} [Category.{s'} B]
    (m : N.toSchPseudofunctor.CoGrothendieck ⥤ D) [m.Full] [m.Faithful]
    (proj : D ⥤ B) (base : X.toSchPseudofunctor.CoGrothendieck ⥤ B) [base.Faithful]
    (hm : m ⋙ proj = map π ⋙ base) :
    let push := exists_conormalChangePushforward d d' h hH hH' f k w hf hk
    let g := push.choose
    let hg := (conormalQuotientTransition_over d d' h _ _ g push.choose_spec.some).some
    let R := normalFibreRestriction (X := X) (N := N) π u v h cell.symm
    let r := TauCeti.Stack.twoFiberProduct.snd.{1,0} π u
    let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} π v
    let er : R ≫ r ≅ s ≫ schemeStackMap h := TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _
    let σ : (g ≫ a) ≫ r ≅ (b ≫ R) ≫ r :=
      α_ g a r ≪≫ whiskerLeftIso g ha ≪≫ hg ≪≫ whiskerRightIso hb.symm _ ≪≫
        α_ b s _ ≪≫ whiskerLeftIso b er.symm ≪≫ (α_ b R r).symm
    let d₁ := (g ≫ a) ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π u
    let d₂ := b ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π v
    let δ := fun (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (conormalTranslationQuotient d').X.toSchPseudofunctor.obj T) =>
      let l := ((g ≫ a).app T).toFunctor.obj x
      let y := (b.app T).toFunctor.obj x
      l.iso.hom ≫ (u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x) ≫
        (cell.inv.as.app T).toNatTrans.app y.snd ≫ y.iso.inv
    ∀ (e : map d₁ ⋙ m ≅ map d₂ ⋙ m),
    (∀ x, proj.map (e.hom.app x) =
      eqToHom (Functor.congr_obj hm ((map d₁).obj x)) ≫
      base.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map (δ ⟨op x.base⟩ x.fiber)) ≫
      eqToHom (Functor.congr_obj hm ((map d₂).obj x)).symm) →
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ a ≅ b ≫ R) := by
  intro push g hg R r s er σ d₁ d₂ δ e he
  obtain ⟨τ,hτ⟩ := chartForwardIso_over π m proj base hm (d₁ := d₁) (d₂ := d₂) e δ he
  refine chartForwardSquare_of_push d d' h hH hH' f k w hf hk cell a b ha hb τ ?_
  intro T x l y
  have hcell : (cell.inv.as.app T).toNatTrans.app y.snd ≫
      (cell.hom.as.app T).toNatTrans.app y.snd = 𝟙 _ :=
    congrArg (fun z => (z.as.app T).toNatTrans.app y.snd) cell.inv_hom_id
  rw [hτ T x]
  change (l.iso.hom ≫ (u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x) ≫
    (cell.inv.as.app T).toNatTrans.app y.snd ≫ y.iso.inv) ≫ y.iso.hom ≫
      (cell.hom.as.app T).toNatTrans.app y.snd = _
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hcell]
  exact congrArg (l.iso.hom ≫ ·) (Category.comp_id ((u.app T).toFunctor.map ((σ.hom.as.app T).toNatTrans.app x)))

end HodgeAtoms.Stack.CotangentLocal
