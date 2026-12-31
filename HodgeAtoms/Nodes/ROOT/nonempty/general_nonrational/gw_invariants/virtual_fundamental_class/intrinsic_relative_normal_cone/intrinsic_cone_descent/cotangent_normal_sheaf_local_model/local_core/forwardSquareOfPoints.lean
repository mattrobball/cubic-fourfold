module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSquareOfSlices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardBasePair

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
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
/-- Two chart maps over comparable slice maps form the square of a change of charts. The
change of base arrows is read from the arrows to the chart points, and the comparison of
the geometric transition from the underlying schemes. -/
theorem chartForwardSquare_of_points {U V : Scheme.{0}}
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
    (π : StackInGroupoids.Hom N X)
    (u : StackInGroupoids.Hom (schemeStack U) X)
    (v : StackInGroupoids.Hom (schemeStack V) X)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor from v) ≅
      schemeStackMap h ≫ u)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u))
    (φ' : StackInGroupoids.Hom (conormalTranslationQuotient d').X (twoFibreProductStack π v))
    (hφ : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ (conormalTranslationQuotient d).toBase)
    (hφ' : φ' ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅ (conormalTranslationQuotient d').toBase)
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0,1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    (P : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2})
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (base C : X.toSchPseudofunctor.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    [base.Faithful] (j : base ≅ C)
    (hm : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ base)
    (θ : base ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F ≅
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let wu := (map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
    let wv := (map v).obj (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck)
    ∀ (r : C.obj wv ⟶ C.obj wu)
      (_ : r = C.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor V).map
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀))
      {Q : LocallyDiscrete (Over (C.obj wu))ᵒᵖ ⥤ᵖ Cat.{1,2}}
      {Q' : LocallyDiscrete (Over (C.obj wv))ᵒᵖ ⥤ᵖ Cat.{1,2}}
      (s : Q ⟶ (Over.forget (C.obj wu)).op.toPseudofunctor.comp P)
      (s' : Q' ⟶ (Over.forget (C.obj wv)).op.toPseudofunctor.comp P)
      (τ : Q' ⟶ (Over.map r).op.toPseudofunctor.comp Q)
      (change : (Over.map r).op.toPseudofunctor.comp
          ((Over.forget (C.obj wu)).op.toPseudofunctor.comp P) ⟶
        (Over.forget (C.obj wv)).op.toPseudofunctor.comp P)
      (_ : ∀ Z : Over (C.obj wv), (change.app ⟨op Z⟩).toFunctor = 𝟭 _)
      (_ : ∀ {Z W : Over (C.obj wv)} (p : Z ⟶ W) (x : P.obj ⟨op W.left⟩),
        HEq ((change.naturality p.op.toLoc).hom.toNatTrans.app x)
          (𝟙 ((P.map p.left.op.toLoc).toFunctor.obj x)))
      (_ : τ ≫ ((Over.map r).op.toPseudofunctor.whiskerLeft s ≫ change) ≅ s')
      (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
        Q.CoGrothendieck)
      (G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ⥤
        Q'.CoGrothendieck)
      (z : G ⋙ Pseudofunctor.CoGrothendieck.forget Q ⋙ Over.forget _ ⋙ B ≅
        Pseudofunctor.CoGrothendieck.forget (conormalTranslationQuotient d).X.toSchPseudofunctor)
      (z' : G' ⋙ Pseudofunctor.CoGrothendieck.forget Q' ⋙ Over.forget _ ⋙ B ≅
        Pseudofunctor.CoGrothendieck.forget (conormalTranslationQuotient d').X.toSchPseudofunctor)
      (_ : IsForwardOverSlice π u P n base B (eqToIso hm) θ G z s (j.app wu) φ)
      (_ : IsForwardOverSlice π v P n base B (eqToIso hm) θ G' z' s' (j.app wv) φ')
      (κ : map (exists_conormalChangePushforward d d' h hH hH' f k w hf hk).choose ⋙ G ≅
        G' ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map r) Q),
      (∀ x, (AsSmall.down.map (κ.hom.app x).base.left).base.left ≫ z'.hom.app x =
        z.hom.app ((map (exists_conormalChangePushforward d d' h hH hH' f k w hf
          hk).choose).obj x)) →
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ φ ≅ φ' ≫ normalFibreRestriction (X := X) (N := N) π u v h cell.symm) := by
  intro B wu wv r hr Q Q' s s' τ change hs hn ι₀ G G' z z' hα hβ κ hκ g' hg'
  subst hr
  obtain ⟨α, hα⟩ := hα.exists_iso
  obtain ⟨β, hβ⟩ := hβ.exists_iso
  let push := exists_conormalChangePushforward d d' h hH hH' f k w hf hk
  have hαb : ∀ x, ((Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)) n ≪≫ α).hom.app x) = α.hom.app x := by
    intro x
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Pseudofunctor.CoGrothendieck.mapCompIso,
      NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl]
    exact (congrArg (fun r => r ≫ _) (n.map_id _)).trans (Category.id_comp _)
  have hβb : ∀ x, ((Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ'
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} π v)) n ≪≫ β).hom.app x) = β.hom.app x := by
    intro x
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Pseudofunctor.CoGrothendieck.mapCompIso,
      NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl]
    exact (congrArg (fun r => r ≫ _) (n.map_id _)).trans (Category.id_comp _)
  refine chartForwardSquare_of_slices d d' h hH hH' f k w hf hk cell φ φ' hφ hφ' F site
    _ P n base hm s s' τ change hs hn G G' ι₀
    ((Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)) n) ≪≫ α)
    ((Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ'
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} π v)) n) ≪≫ β) κ ?_ ?_ g' hg'
  · intro x
    rw [hαb, hβb]
    exact (forwardPoint_change (W := x.base) π u v h cell n
      (Pseudofunctor.CoGrothendieck.forget P) base C j hm
      ((map φ).obj ((map push.choose).obj x)).fiber ((map φ').obj x).fiber _ b₀
      (hα ((map push.choose).obj x)).1 (hβ x).1).trans
        (congrArg (fun z => _ ≫ z) (Category.assoc _ _ _))
  · intro x
    rw [hαb, hβb]
    refine forwardBase_scheme θ _ (α.inv.app _).base ?_ _ (β.inv.app _).base ?_ _ _ _ _
      (forwardBase_transport hm _) _ (z'.hom.app x)
      (hα _).2 (hβ x).2 _ ((hκ x).trans (Category.comp_id _).symm)
    · exact congrArg (fun z => z.base) (α.hom_inv_id_app _)
    · exact congrArg (fun z => z.base) (β.hom_inv_id_app _)

end HodgeAtoms.Stack.CotangentLocal
