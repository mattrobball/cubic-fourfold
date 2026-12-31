module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSlice

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map mapCompIso)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal


set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option backward.isDefEq.respectTransparency false in
/-- A comparison of two slice maps after the change of quotients and the
geometric transition give chart change for every model of the conormal push. -/
theorem chartForwardSquare_of_slices {U V : Scheme.{0}}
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
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0,1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
    (P : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2})
    (m : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [m.Full] [m.Faithful]
    (base : X.toSchPseudofunctor.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) [base.Faithful]
    (hm : m ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ base)
    {Q : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2}}
    {Q' : LocallyDiscrete (Over q')ᵒᵖ ⥤ᵖ Cat.{1,2}}
    (c : Q ⟶ (Over.forget q).op.toPseudofunctor.comp P)
    (c₂ : Q' ⟶ (Over.forget q').op.toPseudofunctor.comp P)
    (t : Q' ⟶ (Over.map j).op.toPseudofunctor.comp Q)
    (change : (Over.map j).op.toPseudofunctor.comp ((Over.forget q).op.toPseudofunctor.comp P) ⟶
      (Over.forget q').op.toPseudofunctor.comp P)
    (hs : ∀ Z : Over q', (change.app ⟨op Z⟩).toFunctor = 𝟭 _)
    (hn : ∀ {Z W : Over q'} (p : Z ⟶ W) (x : P.obj ⟨op W.left⟩),
      HEq ((change.naturality p.op.toLoc).hom.toNatTrans.app x)
        (𝟙 ((P.map p.left.op.toLoc).toFunctor.obj x)))
    (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
    (G₂ : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ⥤ Q'.CoGrothendieck) :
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
    let into := a ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π u
    let Δ := fun (x : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck) =>
      eqToHom (Functor.congr_obj hm ((map d₁).obj x)) ≫
      base.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map (δ ⟨op x.base⟩ x.fiber)) ≫
      eqToHom (Functor.congr_obj hm ((map d₂).obj x)).symm
    let S₀ := sliceTotalComparison P q ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    let S₂ := sliceTotalComparison P q' ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q'
    (t ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft c ≫ change) ≅ c₂) →
    ∀ (α : map into ⋙ m ≅ G ⋙ map c ⋙ S₀)
      (β : map d₂ ⋙ m ≅ G₂ ⋙ map c₂ ⋙ S₂)
      (geom : map g ⋙ G ≅ G₂ ⋙ map t ⋙ coGrothendieckPrecomp (Over.map j) Q),
    (∀ x, (α.hom.app ((map g).obj x)).base ≫ (G.obj ((map g).obj x)).base.hom =
      Δ x ≫ (β.hom.app x).base ≫ (G₂.obj x).base.hom ≫ j) →
    (∀ x, (AsSmall.down.map (α.hom.app ((map g).obj x)).base).base.left ≫
        (AsSmall.down.map (geom.hom.app x).base.left).base.left =
      (AsSmall.down.map (Δ x)).base.left ≫ (AsSmall.down.map (β.hom.app x).base).base.left) →
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ a ≅ b ≫ R) := by
  intro push g hg R r s er σ d₁ d₂ δ into Δ S₀ S₂ ι₀ α β geom hq hb'
  obtain ⟨ζ, hζ⟩ := chartForwardSliceIso j P c c₂ t change hs hn ι₀
  let e : map (g ≫ into) ⋙ m ≅ map d₂ ⋙ m :=
    Functor.isoWhiskerRight (mapCompIso g into) m ≪≫
      Functor.isoWhiskerLeft (map g) α ≪≫ Functor.isoWhiskerRight geom (map c ⋙ S₀) ≪≫
      Functor.isoWhiskerLeft G₂ ζ ≪≫ β.symm
  have he : ∀ x, (e.hom.app x).base = (α.hom.app ((map g).obj x)).base ≫
      (geom.hom.app x).base.left ≫ (β.inv.app x).base := by
    intro x
    simp only [e, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Iso.symm_hom, mapCompIso, NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl]
    have h1 : (m.map (𝟙 ((map (g ≫ into)).obj x))).base = 𝟙 _ :=
      congrArg (fun r => r.base) (m.map_id ((map (g ≫ into)).obj x))
    change (m.map (𝟙 ((map (g ≫ into)).obj x))).base ≫ (α.hom.app ((map g).obj x)).base ≫ (geom.hom.app x).base.left ≫
      (ζ.hom.app (G₂.obj x)).base ≫ (β.inv.app x).base = _
    erw [h1, hζ, Category.id_comp, Category.id_comp]
  let i := coGrothendieckMapIso (α_ g a (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u))
  refine chartForwardSquare_of_total d d' h hH hH' f k w hf hk cell a b ha hb m
    (Pseudofunctor.CoGrothendieck.forget P) base hm
    (Functor.isoWhiskerRight i m ≪≫ e) ?_
  intro x
  have hi : i.hom.app x = 𝟙 ((map d₁).obj x) := by
    unfold i
    rw [coGrothendieckMapIso_hom_app]
    exact (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor x.base).map_id _
  change (m.map (i.hom.app x) ≫ e.hom.app x).base = Δ x
  erw [hi, m.map_id, Category.id_comp]
  refine (he x).trans ?_
  exact chartForwardBase_eq F site j (G.obj ((map g).obj x)).base (G₂.obj x).base
    (geom.hom.app x).base (α.hom.app ((map g).obj x)).base
    ((Pseudofunctor.CoGrothendieck.forget P).mapIso (β.app x)) (Δ x) (hq x) (hb' x)

end HodgeAtoms.Stack.CotangentLocal
