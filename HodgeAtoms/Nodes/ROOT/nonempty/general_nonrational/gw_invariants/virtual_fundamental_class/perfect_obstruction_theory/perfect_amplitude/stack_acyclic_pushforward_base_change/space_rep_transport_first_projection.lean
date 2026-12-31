module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Transporting a representation of the second projection `(F ×_G H) ×_H h_V` along the
cancellation equivalence to a representation of `F` over `h_V ⟶ G` preserves the representing
space and its map to the base, and the first projection to `F` agrees up to a 2-isomorphism. -/
theorem exists_spaceRep_transport_first_projection
    {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ G) (g : H ⟶ G)
    {V : Scheme.{0}}
    (v : (schemeStack V).toSchPseudofunctor ⟶ H)
    (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v) :
    ∃ (R' : SpaceRep f (v.vcomp g)) (e : R'.space ≅ R.space),
      (⟨R'.space, R'.toBase⟩ : Σ F : SchemePresheaf.{0}, F ⟶ yoneda.obj V) =
        ⟨R.space, R.toBase⟩ ∧
      e.hom ≫ R.toBase = R'.toBase ∧
      Nonempty (R'.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (v.vcomp g) ≅
        HodgeAtoms.Stack.ofPresheafHom e.hom ≫
          R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g) := by
  classical
  let E (b : Scheme.{0}ᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).app ⟨b⟩).toFunctor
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
  have hSnd : ∀ (b : Scheme.{0}ᵒᵖ)
      (x : CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor),
      ((E b).functor.obj x).snd = x.snd := fun _ _ => rfl
  let hNatIso {b b' : Scheme.{0}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u ⋙ (E b').functor ≅
        (E b).functor ⋙
          TauCeti.Stack.twoFiberProduct.map.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v u :=
    NatIso.ofComponents (fun x => CategoricalPullback.mkIso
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
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let mate {b b' : Scheme.{0}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v u ⋙ (E b').inverse ≅
        (E b).inverse ⋙ TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u :=
    ((Functor.isoWhiskerLeft (E b).inverse
        ((Functor.rightUnitor (TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u)).symm ≪≫
          Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u)
            (E b').unitIso)) ≪≫
      (Functor.isoWhiskerLeft (E b).inverse
        (Functor.isoWhiskerRight (hNatIso u) (E b').inverse)) ≪≫
      (Functor.isoWhiskerRight (E b).counitIso
        (TauCeti.Stack.twoFiberProduct.map.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v u ⋙ (E b').inverse))).symm
  have hMateFst : ∀ {b b' : Scheme.{0}ᵒᵖ} (u : b ⟶ b')
      (y : CategoricalPullback
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      ((mate u).hom.app y).fst = 𝟙 _ := by
    intro b b' u y
    dsimp only [mate, E, hNatIso]
    simp only [Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      Iso.trans_inv, NatTrans.comp_app, Functor.comp_map, Functor.comp_obj,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
      NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      CategoricalPullback.comp_fst, CategoricalPullback.id_fst,
      CategoricalPullback.mkIso_hom_fst, CategoricalPullback.mkIso_inv_fst,
      TauCeti.Stack.twoFiberProduct.map_map_fst,
      TauCeti.Stack.twoFiberProduct.map_obj_fst,
      TauCeti.Stack.twoFiberProduct.map_map_fst',
      TauCeti.Stack.twoFiberProduct.map_obj_fst',
      Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
    simp
    change (𝟙 ((F.map u.toLoc).toFunctor.obj y.fst.fst) ≫
      𝟙 ((F.map u.toLoc).toFunctor.obj y.fst.fst)) =
      𝟙 ((F.map u.toLoc).toFunctor.obj y.fst.fst)
    simp only [Category.id_comp]
  let R' : SpaceRep f (v.vcomp g) :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).inverse
      isEquivalence := by
        intro b
        have := R.isEquivalence b
        have : ((E b).inverse).IsEquivalence :=
          Functor.IsEquivalence.mk' (E b).functor (E b).counitIso.symm (E b).unitIso.symm
        exact inferInstance
      naturality := by
        intro b b' u
        exact (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (mate u) ≪≫
          (Functor.associator _ _ _).symm }
  have hNatFst : ∀ {b b' : Scheme.{0}ᵒᵖ} (u : b ⟶ b')
      (x : ULift.{1, 0} (Discrete (R.space.obj b))),
      ((R'.naturality u).hom.app x).fst = ((R.naturality u).hom.app x).fst.fst := by
    intro b b' u x
    have hcod : ((TauCeti.Stack.twoFiberProduct.map.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v u).obj ((R.equiv b).obj x)).fst.fst =
        (F.map u.toLoc).toFunctor.obj ((R.equiv b).obj x).fst.fst := by
      simp only [TauCeti.Stack.twoFiberProduct.map_obj_fst,
        TauCeti.Stack.twoFiberProduct.map_obj_fst']
    dsimp only [R', hNatIso, mate, E]
    simp only [Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      Iso.trans_inv, NatTrans.comp_app, Functor.comp_map, Functor.comp_obj,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
      NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      CategoricalPullback.comp_fst, CategoricalPullback.id_fst,
      CategoricalPullback.mkIso_hom_fst, CategoricalPullback.mkIso_inv_fst,
      TauCeti.Stack.twoFiberProduct.map_map_fst,
      TauCeti.Stack.twoFiberProduct.map_obj_fst,
      TauCeti.Stack.twoFiberProduct.map_map_fst',
      TauCeti.Stack.twoFiberProduct.map_obj_fst',
      Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, hMateFst]
    simp
    have hinner : (𝟙 ((F.map u.toLoc).toFunctor.obj ((R.equiv b).obj x).fst.fst) ≫
        𝟙 ((TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u).obj
          { fst := ((R.equiv b).obj x).fst.fst, snd := ((R.equiv b).obj x).snd,
            iso := ((R.equiv b).obj x).fst.iso ≪≫
              (g.app ⟨b⟩).toFunctor.mapIso ((R.equiv b).obj x).iso }).fst) =
        𝟙 ((TauCeti.Stack.twoFiberProduct.map.{1, 0} f (v.vcomp g) u).obj
          { fst := ((R.equiv b).obj x).fst.fst, snd := ((R.equiv b).obj x).snd,
            iso := ((R.equiv b).obj x).fst.iso ≪≫
              (g.app ⟨b⟩).toFunctor.mapIso ((R.equiv b).obj x).iso }).fst :=
      Category.id_comp _
    rw [hinner]
    exact Category.comp_id _
  refine ⟨R', Iso.refl R.space, ?_, ?_, ?_⟩
  · change (⟨R.space, R'.toBase⟩ : Σ F : SchemePresheaf.{0}, F ⟶ yoneda.obj V) =
      ⟨R.space, R.toBase⟩
    rfl
  · change (𝟙 R.space) ≫ R.toBase = R'.toBase
    rfl
  · let Rest : Pseudofunctor.ofPresheaf.{1} R.space ⟶ F :=
      R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
    have hsimple : (R'.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (v.vcomp g)) ≅ Rest := by
      refine Pseudofunctor.StrongTrans.isoMk (fun b => ?_) (fun {a₀ b₀} f' => ?_)
      · dsimp only [R']
        obtain ⟨b⟩ := b
        refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {x y} k => ?_))
        · obtain rfl : x = y := ULift.ext (Discrete.ext (hom_eq _ k))
          have hk : k = 𝟙 _ := Discrete.hom_eq
          rw [hk]
          simp
      · obtain ⟨b⟩ := a₀
        obtain ⟨b'⟩ := b₀
        obtain ⟨w⟩ := f'
        ext ⟨⟨x0⟩⟩
        have hw : (⟨w⟩ : LocallyDiscrete.mk b ⟶ LocallyDiscrete.mk b') = w.toLoc := rfl
        rw [hw]
        have hnatFst_fg : ∀ (z : (TauCeti.Stack.twoFiberProduct.{1, 0} f g).obj ⟨b⟩),
            ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).naturality w.toLoc).hom.toNatTrans.app z =
              𝟙 _ := fun z => rfl
        have hnatFst_snd : ∀ (z : (TauCeti.Stack.twoFiberProduct.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v).obj ⟨b⟩),
            ((TauCeti.Stack.twoFiberProduct.fst.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v).naturality w.toLoc).hom.toNatTrans.app z =
              𝟙 _ := fun z => rfl
        have hnatFst_fv : ∀ (z : (TauCeti.Stack.twoFiberProduct.{1, 0} f (v.vcomp g)).obj ⟨b⟩),
            ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (v.vcomp g)).naturality w.toLoc).hom.toNatTrans.app z =
              𝟙 _ := fun z => rfl
        simp (config := { zetaDelta := false }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          CategoryTheory.Pseudofunctor.ofPresheaf_obj,
          CategoryTheory.Pseudofunctor.ofPresheaf_map_obj,
          SpaceRep.bicategoricalEquivalence_hom_naturality_hom_app,
          SpaceRep.bicategoricalEquivalence_hom_app_obj,
          eqToHom_map, Functor.map_comp, Functor.comp_map, Functor.comp_obj,
          CategoryTheory.Functor.map_id, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Category.assoc, Category.comp_id, Category.id_comp, id_eq,
          CategoryTheory.NatTrans.comp_app,
          CategoryTheory.NatTrans.id_app,
          CategoryTheory.Cat.Hom₂.id_app,
          CategoryTheory.Cat.whiskerLeft_toNatTrans,
          CategoryTheory.Cat.whiskerRight_toNatTrans,
          Cat.Hom.isoMk_hom, CategoryTheory.NatIso.ofComponents_hom_app,
          Iso.refl_hom, eqToIso.hom,
          CategoryTheory.Cat.Hom.isoMk_hom,
          CategoryTheory.NatTrans.toCatHom₂_toNatTrans,
          CategoryTheory.NatTrans.toCatHom₂_id,
          CategoryTheory.NatTrans.toCatHom₂_comp,
          CategoryTheory.Cat.Hom.toNatTrans_id,
          CategoryTheory.Cat.Hom.toNatTrans_comp,
          CategoryTheory.Cat.Hom.comp_toFunctor,
          CategoryTheory.Pseudofunctor.StrongTrans.toOplax,
          CategoryTheory.Oplax.StrongTrans.toOplax,
          CategoryTheory.Pseudofunctor.StrongTrans.toOplax_app,
          CategoryTheory.Oplax.StrongTrans.toOplax_app,
          CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
          CategoryTheory.Functor.id_obj,
          CategoryTheory.Cat.Hom.id_toFunctor,
          TauCeti.Stack.twoFiberProduct.fst_app_toFunctor, CategoricalPullback.π₁_map,
          Rest, hnatFst_fg, hnatFst_snd, hnatFst_fv, hNatFst]
        change 𝟙 (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).app ⟨b'⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.fst.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) v).app ⟨b'⟩).toFunctor.obj
              ((R.equiv b').obj
                (((CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space).map w.toLoc).toFunctor.obj
                  { down := { as := x0 } })))) ≫ _ = _
        rw [Category.id_comp]
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        change ((R.naturality w).hom.app { down := { as := x0 } }).fst.fst =
          ((R'.naturality w).hom.app { down := { as := x0 } }).fst
        exact (hNatFst w _).symm
    let prefIso : Rest ≅
        (HodgeAtoms.Stack.ofPresheafHom (Iso.refl R.space).hom ≫ Rest) :=
      (Bicategory.whiskerRightIso
          (CategoryTheory.Pseudofunctor.ofPresheafMapId R.space) Rest ≪≫
        Bicategory.leftUnitor Rest).symm
    exact ⟨hsimple ≪≫ prefIso⟩

end HodgeAtoms.Stack
