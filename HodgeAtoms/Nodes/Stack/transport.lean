module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.Stack.transport_public.transportMap
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_hom_inv_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_inv_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

/-- The field-level API equation for the sealed cospan transport. -/
@[blueprint "HodgeAtoms.Stack.transportCospan_def"]
lemma transportCospan_def {X Y B B' : Type*} [Category X] [Category Y] [Category B] [Category B']
    {P : X ⥤ B} {Q : Y ⥤ B} {K : B ⥤ B'} {P' : X ⥤ B'} {Q' : Y ⥤ B'}
    (ρ : P ⋙ K ≅ P') (σ : Q ⋙ K ≅ Q') :
    transportCospan ρ σ =
      { left := 𝟭 X
        right := 𝟭 Y
        base := K
        squareLeft := ⟨ρ ≪≫ (Functor.leftUnitor P').symm⟩
        squareRight := ⟨σ ≪≫ (Functor.leftUnitor Q').symm⟩ } := by
  rfl

/-- An auxiliary diagram chase in a category, used to compare the compatible squares of the
transport functors between fibres. -/
@[blueprint "HodgeAtoms.Stack.transport_square"]
lemma transport_square {D : Type*} [Category D] {a a' c' c d e' s' z z' w : D}
    (ρ' : a ⟶ a') (ρ'i : a' ⟶ a) (hρ : ρ'i ≫ ρ' = 𝟙 _)
    (fp : a' ⟶ c') (r : c ⟶ c') (ri : c' ⟶ c) (hr : r ≫ ri = 𝟙 c)
    (kfn : a ⟶ d) (kn1 : d ⟶ c) (m1 : ρ' ≫ fp = kfn ≫ kn1 ≫ r)
    (ke : c ⟶ e') (s : e' ⟶ s') (tp : z' ⟶ s') (tpi : s' ⟶ z') (htp : tp ≫ tpi = 𝟙 z')
    (σ' : z ⟶ z') (ktn : z ⟶ w) (ktni : w ⟶ z) (hktn : ktni ≫ ktn = 𝟙 w) (kn2 : w ⟶ e')
    (m2 : σ' ≫ tp = ktn ≫ kn2 ≫ s) (kGe : d ⟶ w) (kn : kGe ≫ kn2 = kn1 ≫ ke) :
    fp ≫ ri ≫ ke ≫ s ≫ tpi = ρ'i ≫ kfn ≫ kGe ≫ ktni ≫ σ' := by
  have hσ : ktni ≫ σ' = kn2 ≫ s ≫ tpi := by
    calc ktni ≫ σ' = ktni ≫ (σ' ≫ tp) ≫ tpi := by rw [Category.assoc, htp, Category.comp_id]
      _ = kn2 ≫ s ≫ tpi := by rw [m2]; simp [reassoc_of% hktn]
  calc fp ≫ ri ≫ ke ≫ s ≫ tpi = (ρ'i ≫ ρ' ≫ fp) ≫ ri ≫ ke ≫ s ≫ tpi := by
        rw [reassoc_of% hρ]
    _ = ρ'i ≫ kfn ≫ kGe ≫ kn2 ≫ s ≫ tpi := by
        rw [m1]; simp [reassoc_of% hr, reassoc_of% kn]
    _ = ρ'i ≫ kfn ≫ kGe ≫ ktni ≫ σ' := by rw [hσ]

/-- The transport functors between fibres commute with restriction along `u`. -/
@[blueprint "HodgeAtoms.Stack.transportFibreSquare"]
def transportFibreSquare {C : Type*} [Category C]
    {A G G' H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    {f : A ⟶ G} {t : H ⟶ G} {k : G ⟶ G'} {f' : A ⟶ G'} {t' : H ⟶ G'}
    (ρ : f ≫ k ≅ f') (σ : t ≫ k ≅ t') {b b' : Cᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{w, v} f t u ⋙
        transportMap (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b'⟩))
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b'⟩)) ≅
      transportMap (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩)) ⋙
        TauCeti.Stack.twoFiberProduct.map.{w, v} f' t' u :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    have h1 : ((TauCeti.Stack.twoFiberProduct.map.{w, v} f t u).obj x).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map u.toLoc).toFunctor.map x.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
      twoFibreProduct_map_obj_iso_hom.{v, w} f t u x
    have h2 := twoFibreProduct_map_obj_iso_hom.{v, w} f' t' u
      ((transportMap (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩))).obj x)
    have m1 := congrArg (fun η => η.toNatTrans.app x.fst) (ρ.hom.as.naturality u.toLoc)
    have m2 := congrArg (fun η => η.toNatTrans.app x.snd) (σ.hom.as.naturality u.toLoc)
    have kn := (k.naturality u.toLoc).hom.toNatTrans.naturality x.iso.hom
    dsimp at m1 m2 kn
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at m1 m2
    have key := transport_square
      ((ρ.hom.as.app ⟨b'⟩).toNatTrans.app ((A.map u.toLoc).toFunctor.obj x.fst))
      ((ρ.inv.as.app ⟨b'⟩).toNatTrans.app ((A.map u.toLoc).toFunctor.obj x.fst))
      (by simpa using Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp ρ ⟨b'⟩) _)
      ((f'.naturality u.toLoc).hom.toNatTrans.app x.fst)
      ((G'.map u.toLoc).toFunctor.map ((ρ.hom.as.app ⟨b⟩).toNatTrans.app x.fst))
      ((G'.map u.toLoc).toFunctor.map ((ρ.inv.as.app ⟨b⟩).toNatTrans.app x.fst))
      (by simpa using functor_map_hom_inv_app (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩) (G'.map u.toLoc).toFunctor x.fst)
      ((k.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x.fst))
      ((k.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst))
      (by simp only [Category.assoc] at m1; exact m1)
      ((G'.map u.toLoc).toFunctor.map ((k.app ⟨b⟩).toFunctor.map x.iso.hom))
      ((G'.map u.toLoc).toFunctor.map ((σ.hom.as.app ⟨b⟩).toNatTrans.app x.snd))
      ((t'.naturality u.toLoc).hom.toNatTrans.app x.snd)
      ((t'.naturality u.toLoc).inv.toNatTrans.app x.snd)
      (Cat.Hom.hom_inv_id_toNatTrans_app (t'.naturality u.toLoc) x.snd)
      ((σ.hom.as.app ⟨b'⟩).toNatTrans.app
        ((H.map u.toLoc).toFunctor.obj x.snd))
      ((k.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd))
      ((k.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd))
      (functor_map_inv_hom_app (t.naturality u.toLoc) (k.app ⟨b'⟩).toFunctor x.snd)
      ((k.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd))
      (by simp only [Category.assoc] at m2; exact m2)
      ((k.app ⟨b'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map x.iso.hom))
      kn
    have h₃ := transportMap_obj_iso_hom
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩)) x
    have h₄ := transportMap_obj_iso_hom
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b'⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b'⟩))
      ((TauCeti.Stack.twoFiberProduct.map.{w, v} f t u).obj x)
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id, h2, h₃, h₄]
    change (f'.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
        (G'.map u.toLoc).toFunctor.map ((Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩).inv.toNatTrans.app x.fst ≫
          (k.app ⟨b⟩).toFunctor.map x.iso.hom ≫ (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩).hom.toNatTrans.app x.snd) ≫
        (t'.naturality u.toLoc).inv.toNatTrans.app x.snd =
      (Pseudofunctor.StrongTrans.isoApp ρ ⟨b'⟩).inv.toNatTrans.app ((A.map u.toLoc).toFunctor.obj x.fst) ≫
        (k.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{w, v} f t u).obj x).iso.hom ≫
        (Pseudofunctor.StrongTrans.isoApp σ ⟨b'⟩).hom.toNatTrans.app
          ((H.map u.toLoc).toFunctor.obj x.snd)
    rw [h1]
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans <| key.trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm))) (by
    intro x y φ
    apply CategoricalPullback.hom_ext <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Transport of a representation of `A ×_G h_T` by an algebraic space to one of `A ×_{G'} h_T`
along `k : G ⟶ G'` with fibrewise fully faithful components, and isomorphisms `f ≫ k ≅ f'` and
`t ≫ k ≅ t'` identifying the projection and the base map. The representing space is
unchanged. -/
@[blueprint "HodgeAtoms.Stack.spaceRep_transport"]
def spaceRep_transport {A G G' : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : A ⟶ G} {t : (schemeStack T).toSchPseudofunctor ⟶ G} {k : G ⟶ G'}
    {f' : A ⟶ G'} {t' : (schemeStack T).toSchPseudofunctor ⟶ G'}
    (ρ : f ≫ k ≅ f') (σ : t ≫ k ≅ t')
    (hk : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.FullyFaithful)
    (R : SpaceRep f t) : SpaceRep f' t' where
  space := R.space
  isAlgebraicSpace := R.isAlgebraicSpace
  equiv b :=
    R.equiv b ⋙ transportMap
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩))
  isEquivalence b :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b)
      (transportMap_isEquivalence
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩)) (hk b))
  naturality {b _} u :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (R.naturality u) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (R.equiv b) (transportFibreSquare.{u, u + 1} ρ σ u) ≪≫
      (Functor.associator _ _ _).symm

/-- The transported representation has the same projection to `h_T` as the original one: the
representing space and the `h_T`-component of the comparison functors are unchanged. -/
@[blueprint "HodgeAtoms.Stack.spaceRep_transport_toBase"]
lemma spaceRep_transport_toBase {A G G' : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : A ⟶ G} {t : (schemeStack T).toSchPseudofunctor ⟶ G} {k : G ⟶ G'}
    {f' : A ⟶ G'} {t' : (schemeStack T).toSchPseudofunctor ⟶ G'}
    (ρ : f ≫ k ≅ f') (σ : t ≫ k ≅ t')
    (hk : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.FullyFaithful) (R : SpaceRep f t) :
    (spaceRep_transport ρ σ hk R).toBase = R.toBase :=
  rfl

/-- The transported representation has the same projection to the source scheme. -/
@[blueprint "HodgeAtoms.Stack.spaceRep_transport_toSource"]
lemma spaceRep_transport_toSource {U : Scheme.{u}} {G G' : SchPseudofunctor.{u}}
    {T : Scheme.{u}}
    {f : (schemeStack U).toSchPseudofunctor ⟶ G}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} {k : G ⟶ G'}
    {f' : (schemeStack U).toSchPseudofunctor ⟶ G'}
    {t' : (schemeStack T).toSchPseudofunctor ⟶ G'}
    (ρ : f ≫ k ≅ f') (σ : t ≫ k ≅ t')
    (hk : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.FullyFaithful) (R : SpaceRep f t) :
    (spaceRep_transport ρ σ hk R).toSource = R.toSource :=
  rfl

end HodgeAtoms.Stack
