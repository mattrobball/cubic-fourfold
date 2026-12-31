module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u' v'

/-- The cancellation equivalence between the direct and iterated categorical pullbacks is
compatible with restriction along morphisms in the base category and preserves the
`K`-coordinate. -/
@[blueprint "dm_pullback_projection_fibre_equiv"]
theorem dmPullbackProjectionFiberEquiv
    {C : Type u} [Category.{v} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (f : F ⟶ G) (g : H ⟶ G) (v : K ⟶ H) :
    ∃ E : ∀ b : Cᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{u', v'} f g).app ⟨b⟩).toFunctor
          (v.app ⟨b⟩).toFunctor,
      (∀ {b b' : Cᵒᵖ} (w : b ⟶ b'),
        Nonempty (TauCeti.Stack.twoFiberProduct.map.{u', v'} f (v.vcomp g) w ⋙ (E b').functor ≅
          (E b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u', v'} (TauCeti.Stack.twoFiberProduct.snd.{u', v'} f g) v w)) ∧
      (∀ (b : Cᵒᵖ)
          (x : CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor),
        ((E b).functor.obj x).snd = x.snd) := by
  let E (b : Cᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{u', v'} f g).app ⟨b⟩).toFunctor
          (v.app ⟨b⟩).toFunctor :=
    { functor :=
        { obj x := ⟨⟨x.fst, (v.app ⟨b⟩).toFunctor.obj x.snd, x.iso⟩, x.snd, Iso.refl _⟩
          map φ :=
            { fst := ⟨φ.fst, (v.app ⟨b⟩).toFunctor.map φ.snd, φ.w⟩
              snd := φ.snd
              w := (Category.comp_id _).trans (Category.id_comp _).symm } }
      inverse :=
        { obj y := ⟨y.fst.fst, y.snd, y.fst.iso ≪≫ (g.app ⟨b⟩).toFunctor.mapIso y.iso⟩
          map {y₁ y₂} ψ :=
            { fst := ψ.fst.fst
              snd := ψ.snd
              w := by
                change (f.app ⟨b⟩).toFunctor.map ψ.fst.fst ≫
                    (y₂.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map y₂.iso.hom) =
                  (y₁.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map y₁.iso.hom) ≫
                    (g.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map ψ.snd)
                calc _ = ((f.app ⟨b⟩).toFunctor.map ψ.fst.fst ≫ y₂.fst.iso.hom) ≫
                        (g.app ⟨b⟩).toFunctor.map y₂.iso.hom := (Category.assoc _ _ _).symm
                  _ = (y₁.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map ψ.fst.snd) ≫
                        (g.app ⟨b⟩).toFunctor.map y₂.iso.hom := congrArg (· ≫ _) ψ.fst.w
                  _ = y₁.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map (ψ.fst.snd ≫ y₂.iso.hom) :=
                        (Category.assoc _ _ _).trans
                          (congrArg (_ ≫ ·) ((g.app ⟨b⟩).toFunctor.map_comp _ _).symm)
                  _ = y₁.fst.iso.hom ≫
                        (g.app ⟨b⟩).toFunctor.map (y₁.iso.hom ≫ (v.app ⟨b⟩).toFunctor.map ψ.snd) :=
                        congrArg (_ ≫ (g.app ⟨b⟩).toFunctor.map ·) ψ.w
                  _ = _ := (congrArg (_ ≫ ·) ((g.app ⟨b⟩).toFunctor.map_comp _ _)).trans
                        (Category.assoc _ _ _).symm } }
      unitIso := NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (x.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map (𝟙 _)) =
            x.iso.hom ≫ ((v.vcomp g).app ⟨b⟩).toFunctor.map (𝟙 _)
          exact ((congrArg (· ≫ _) ((f.app ⟨b⟩).toFunctor.map_id _)).trans
            (Category.id_comp _)).trans
            (((congrArg (_ ≫ ·) ((g.app ⟨b⟩).toFunctor.map_id _)).trans (Category.comp_id _)).trans
              (((congrArg (_ ≫ ·) (((v.vcomp g).app ⟨b⟩).toFunctor.map_id _)).trans
                (Category.comp_id _)).symm))))
        (fun φ => by
          apply CategoricalPullback.hom_ext
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm)
      counitIso := NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso
          (CategoricalPullback.mkIso (Iso.refl _) y.iso.symm (by
            change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ y.fst.iso.hom =
              (y.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map y.iso.hom) ≫
                (g.app ⟨b⟩).toFunctor.map y.iso.inv
            exact ((congrArg (· ≫ _) ((f.app ⟨b⟩).toFunctor.map_id _)).trans
              (Category.id_comp _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (((g.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                  ((congrArg (g.app ⟨b⟩).toFunctor.map y.iso.hom_inv_id).trans
                    ((g.app ⟨b⟩).toFunctor.map_id _)))).trans
                  (Category.comp_id _))).symm))
          (Iso.refl _)
          (by
            change y.iso.inv ≫ y.iso.hom = 𝟙 _ ≫ (v.app ⟨b⟩).toFunctor.map (𝟙 _)
            exact y.iso.inv_hom_id.trans
              ((congrArg (_ ≫ ·) ((v.app ⟨b⟩).toFunctor.map_id _)).trans (Category.id_comp _)).symm))
        (fun ψ => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 ψ.w.symm).trans (Category.assoc _ _ _).symm)
          · exact (Category.comp_id _).trans (Category.id_comp _).symm)
      functor_unitIso_comp x := by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact Category.id_comp _
          · exact (Category.comp_id _).trans ((v.app ⟨b⟩).toFunctor.map_id _)
        · exact Category.id_comp _ }
  refine ⟨E, ?_, fun _ _ => rfl⟩
  intro b b' u
  refine ⟨NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (CategoricalPullback.mkIso (Iso.refl _) ((Cat.Hom.toNatIso (v.naturality u.toLoc)).app x.snd)
      (by
        change (f.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
            ((f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map u.toLoc).toFunctor.map x.iso.hom ≫
              (g.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd)) =
          ((f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
            ((v.vcomp g).naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
            (g.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app x.snd)
        have hinv : ((v.vcomp g).naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            (g.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app x.snd) =
            (g.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd) := by
          have hhom : ((v.vcomp g).naturality u.toLoc).hom.toNatTrans.app x.snd =
              (g.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app v g u.toLoc x.snd
          have h1 : ((v.vcomp g).naturality u.toLoc).inv.toNatTrans.app x.snd ≫
              ((g.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd)) =
              𝟙 _ :=
            (congrArg (_ ≫ ·) hhom.symm).trans
              (Cat.Hom.inv_hom_id_toNatTrans_app ((v.vcomp g).naturality u.toLoc) x.snd)
          have h2 : (((v.vcomp g).naturality u.toLoc).inv.toNatTrans.app x.snd ≫
              (g.app ⟨b'⟩).toFunctor.map ((v.naturality u.toLoc).hom.toNatTrans.app x.snd)) ≫
              (g.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd) =
              (g.naturality u.toLoc).inv.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd) ≫
              (g.naturality u.toLoc).hom.toNatTrans.app ((v.app ⟨b⟩).toFunctor.obj x.snd) :=
            (Category.assoc _ _ _).trans
              (h1.trans (Cat.Hom.inv_hom_id_toNatTrans_app (g.naturality u.toLoc) _).symm)
          exact (cancel_mono (f := (Cat.Hom.toNatIso (g.naturality u.toLoc)).hom.app _)).1 h2
        exact ((congrArg (· ≫ _) ((f.app ⟨b'⟩).toFunctor.map_id _)).trans (Category.id_comp _)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
              (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hinv)))).symm))
    (Iso.refl _)
    (by
      change (v.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
          (𝟙 _ ≫ (H.map u.toLoc).toFunctor.map (𝟙 _) ≫
            (v.naturality u.toLoc).inv.toNatTrans.app x.snd) =
        𝟙 _ ≫ (v.app ⟨b'⟩).toFunctor.map (𝟙 _)
      exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans
        ((congrArg (· ≫ _) ((H.map u.toLoc).toFunctor.map_id _)).trans (Category.id_comp _)))).trans
        ((Cat.Hom.hom_inv_id_toNatTrans_app (v.naturality u.toLoc) x.snd).trans
          ((Category.id_comp _).trans ((v.app ⟨b'⟩).toFunctor.map_id _)).symm)))
    (fun φ => by
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (v.naturality u.toLoc).hom.toNatTrans.naturality φ.snd
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩

end HodgeAtoms.Stack
