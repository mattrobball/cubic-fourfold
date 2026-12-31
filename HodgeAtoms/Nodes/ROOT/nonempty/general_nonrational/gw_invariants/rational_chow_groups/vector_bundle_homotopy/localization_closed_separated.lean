module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_artin_property
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representation of two maps into an object-property full subcategory remains a representation
after composing with its inclusion, with the same isomorphism map on the representing space. -/
@[blueprint "localization_closed_separated_rep_transport"]
private theorem spaceRep_proper_of_fullSubcategory
    {G : SchPseudofunctor.{u}} (P : G.ObjectProperty)
    [P.IsClosedUnderMapObj]
    {T : Scheme.{u}}
    (a b : (schemeStack T).toSchPseudofunctor ⟶ P.fullsubcategory)
    (R : SpaceRep a b) :
    ∃ R' : SpaceRep (a ≫ P.ι) (b ≫ P.ι),
      IsProperHom R'.isomToBase → IsProperHom R.isomToBase := by
  let ι : P.fullsubcategory ⟶ G := P.ι
  have hff : ∀ c : Scheme.{u}ᵒᵖ, (ι.app ⟨c⟩).toFunctor.FullyFaithful := fun c =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨c⟩)
  let mapPullback {U V : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      (g : (schemeStack V).toSchPseudofunctor ⟶ P.fullsubcategory)
      (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨c⟩).toFunctor (g.app ⟨c⟩).toFunctor ⥤
        CategoricalPullback ((f ≫ ι).app ⟨c⟩).toFunctor ((g ≫ ι).app ⟨c⟩).toFunctor :=
    { obj := fun z => ⟨z.fst, z.snd, (ι.app ⟨c⟩).toFunctor.mapIso z.iso⟩
      map := fun k => ⟨k.fst, k.snd,
        (CategoryTheory.Functor.map_comp (ι.app ⟨c⟩).toFunctor _ _).symm.trans
          ((congrArg (ι.app ⟨c⟩).toFunctor.map k.w).trans
            (CategoryTheory.Functor.map_comp (ι.app ⟨c⟩).toFunctor _ _))⟩ }
  let invPullback {U V : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      (g : (schemeStack V).toSchPseudofunctor ⟶ P.fullsubcategory)
      (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback ((f ≫ ι).app ⟨c⟩).toFunctor ((g ≫ ι).app ⟨c⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨c⟩).toFunctor (g.app ⟨c⟩).toFunctor :=
    { obj := fun z => ⟨z.fst, z.snd, (hff c).preimageIso z.iso⟩
      map := fun k => ⟨k.fst, k.snd, (hff c).map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simpa [CategoryTheory.Functor.FullyFaithful.preimageIso] using k.w)⟩ }
  have subScheme : ∀ {V : Scheme.{u}} {c : Scheme.{u}ᵒᵖ}
      {M N : (schemeStack V).toSchPseudofunctor.obj ⟨c⟩} (p q : M ⟶ N), p = q := by
    intro V c M N p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  let pbEquiv {U V : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      (g : (schemeStack V).toSchPseudofunctor ⟶ P.fullsubcategory)
      (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨c⟩).toFunctor (g.app ⟨c⟩).toFunctor ≌
        CategoricalPullback ((f ≫ ι).app ⟨c⟩).toFunctor ((g ≫ ι).app ⟨c⟩).toFunctor :=
    { functor := mapPullback f g c
      inverse := invPullback f g c
      unitIso := NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (f.app ⟨c⟩).toFunctor.map (𝟙 _) ≫ ((hff c).preimageIso ((ι.app ⟨c⟩).toFunctor.mapIso z.iso)).hom =
          z.iso.hom ≫ (g.app ⟨c⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact (hff c).preimage_map z.iso.hom)) (by
        intro z₁ z₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
      counitIso := NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change ((f ≫ ι).app ⟨c⟩).toFunctor.map (𝟙 _) ≫ z.iso.hom =
          ((ι.app ⟨c⟩).toFunctor.mapIso ((hff c).preimageIso z.iso)).hom ≫
            ((g ≫ ι).app ⟨c⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
        exact ((hff c).map_preimage z.iso.hom).symm.trans (Category.comp_id _).symm)) (by
        intro z₁ z₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
  have hcomp_nat_hom : ∀ {U : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c') (x : (schemeStack U).toSchPseudofunctor.obj ⟨c⟩),
      ((f ≫ ι).naturality v.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨c'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app x) := by
    intro U f c c' v x
    have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app f ι v.toLoc x
    refine h.trans ?_
    exact Category.comp_id _
  have hcomp_nat_inv : ∀ {U : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c') (x : (schemeStack U).toSchPseudofunctor.obj ⟨c⟩),
      ((f ≫ ι).naturality v.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨c'⟩).toFunctor.map ((f.naturality v.toLoc).inv.toNatTrans.app x) := by
    intro U f c c' v x
    have h2' : (f.naturality v.toLoc).hom.toNatTrans.app x ≫
        (f.naturality v.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (f.naturality v.toLoc).hom_inv_id
    let e := (Cat.Hom.toNatIso ((f ≫ ι).naturality v.toLoc)).app x
    have hcomp : e.hom ≫ (ι.app ⟨c'⟩).toFunctor.map
        ((f.naturality v.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((f ≫ ι).naturality v.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨c'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨c'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨c'⟩).toFunctor _))
    exact (Category.comp_id e.inv).symm.trans
      ((congrArg (e.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e.inv e.hom _).symm.trans
          ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _))))
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c')
      (z : CategoricalPullback (f.app ⟨c⟩).toFunctor (g.app ⟨c⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj z).iso.hom =
        (f.naturality v.toLoc).hom.toNatTrans.app z.fst ≫
          (G.map v.toLoc).toFunctor.map z.iso.hom ≫
          (g.naturality v.toLoc).inv.toNatTrans.app z.snd := by
    intro F G H f g c c' v z
    rfl
  have hMapNat {U V : Scheme.{u}}
      (f : (schemeStack U).toSchPseudofunctor ⟶ P.fullsubcategory)
      (g : (schemeStack V).toSchPseudofunctor ⟶ P.fullsubcategory)
      {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v ⋙ mapPullback f g c' ≅
        mapPullback f g c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ ι) (g ≫ ι) v := by
    refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · change ((f ≫ ι).app ⟨c'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ ι) (g ≫ ι) v).obj ((mapPullback f g c).obj z)).iso.hom =
        (ι.app ⟨c'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj z).iso.hom) ≫
          ((g ≫ ι).app ⟨c'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      rw [h2fp (f ≫ ι) (g ≫ ι) v ((mapPullback f g c).obj z), h2fp f g v z,
        hcomp_nat_hom, hcomp_nat_inv]
      exact ((CategoryTheory.Functor.map_comp (ι.app ⟨c'⟩).toFunctor _ _).trans
        (congrArg _ (CategoryTheory.Functor.map_comp (ι.app ⟨c'⟩).toFunctor _ _))).symm
    · intro z₁ z₂ k
      apply CategoricalPullback.hom_ext <;> exact subScheme _ _
  let R' : SpaceRep (a ≫ ι) (b ≫ ι) :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun c => R.equiv c ⋙ mapPullback a b c
      isEquivalence := fun c =>
        haveI := R.isEquivalence c
        ((R.equiv c).asEquivalence.trans (pbEquiv a b c)).isEquivalence_functor
      naturality := fun v =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality v) (mapPullback a b _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hMapNat a b v) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  refine ⟨R', ?_⟩
  intro h
  exact h

/-- A closed substack of a separated stack over a scheme is separated over that
scheme. -/
@[blueprint "localization_closed_separated"]
theorem chowLocalizationClosedSeparated
    {B : Scheme.{u}} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X)
    (hX : dmFiniteTypeProperStacks.IsSeparatedStack X) :
    dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) := by
  rcases hX with ⟨hXalg, hSepX⟩
  have hZ₀ : IsAlgebraicStack Z₀.toStack :=
    (HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_artin_property
      hXalg Z₀).1
  let P : X.X.toSchPseudofunctor.ObjectProperty := Z₀.objects
  let _ : P.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
  let ι : Z₀.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := P.ι
  refine ⟨hZ₀, ?_⟩
  intro T a b hstr R
  let a' : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := a ≫ ι
  let b' : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := b ≫ ι
  have hstr' : X.str ((a'.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      X.str ((b'.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := hstr
  rcases spaceRep_proper_of_fullSubcategory P a b R with ⟨R', htransfer⟩
  exact htransfer (hSepX T a' b' hstr' R')

end HodgeAtoms.Stack
