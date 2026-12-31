module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a stack `X` over `B` and an integral closed substack `W` of `X`, the stack
`W.W.toStackOver X` is separated over `B`. -/
@[blueprint "closed_substack_is_separated"]
theorem closedSubstack_is_separated {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) :
    dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := W.W.objects
  let _ : P.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  let ι : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := P.ι
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  let mapPullback {U T : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (t : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd,
        (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
          ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩ }
  let invPullback {U T : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (t : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (hff b).preimageIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd, (hff b).map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simpa [CategoryTheory.Functor.FullyFaithful.preimageIso] using k.w)⟩ }
  have subScheme : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p q : M ⟶ N), p = q := by
    intro V b M N p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  let pbEquiv {U T : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (t : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
    { functor := mapPullback a t b
      inverse := invPullback a t b
      unitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (a.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ ((hff b).preimageIso ((ι.app ⟨b⟩).toFunctor.mapIso c.iso)).hom =
          c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact (hff b).preimage_map c.iso.hom)) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
      counitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change ((a ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
          ((ι.app ⟨b⟩).toFunctor.mapIso ((hff b).preimageIso c.iso)).hom ≫
            ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
        exact ((hff b).map_preimage c.iso.hom).symm.trans (Category.comp_id _).symm)) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
  have hcomp_nat_hom : ∀ {U : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U a b b' u x
    have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app a ι u.toLoc x
    refine h.trans ?_
    exact Category.comp_id _
  have hcomp_nat_inv : ∀ {U : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U a b b' u x
    have h2' : (a.naturality u.toLoc).hom.toNatTrans.app x ≫
        (a.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (a.naturality u.toLoc).hom_inv_id
    let e := (Cat.Hom.toNatIso ((a ≫ ι).naturality u.toLoc)).app x
    have hcomp : e.hom ≫ (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e.inv).symm.trans
      ((congrArg (e.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e.inv e.hom _).symm.trans
          ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _))))
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hMapNat {U T : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (t : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u ⋙ mapPullback a t b' ≅
        mapPullback a t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u := by
    refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · change ((a ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u).obj ((mapPullback a t b).obj c)).iso.hom =
        (ι.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj c).iso.hom) ≫
          ((t ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      rw [h2fp (a ≫ ι) (t ≫ ι) u ((mapPullback a t b).obj c), h2fp a t u c,
        hcomp_nat_hom, hcomp_nat_inv]
      exact ((CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).trans
        (congrArg _ (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _))).symm
    · intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact subScheme _ _
  have hInvNat {U T : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (t : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u ⋙ invPullback a t b' ≅
        invPullback a t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u :=
    (CategoryTheory.Functor.leftUnitor _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (pbEquiv a t b).counitIso.symm _ ≪≫
      CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft (invPullback a t b)
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (hMapNat a t u).symm (invPullback a t b') ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u) (pbEquiv a t b').unitIso.symm ≪≫
          CategoryTheory.Functor.rightUnitor _)
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := W.etaleAtlas_exists
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro U a
      obtain ⟨hgrpU, _, hrep⟩ := W.isSeparated.1.diagonal U (a ≫ ι)
      refine ⟨hgrpU, hEt₀.2.1, fun T t => ?_⟩
      obtain ⟨R, _⟩ := hrep T (t ≫ ι)
      refine ⟨{
        space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ invPullback a t b
        isEquivalence := fun b =>
          haveI := R.isEquivalence b
          ((R.equiv b).asEquivalence.trans (pbEquiv a t b).symm).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (invPullback a t _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hInvNat a t u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }, trivial⟩
    · refine ⟨{
        U := U₀
        map := p₀
        isSmooth := ⟨hEt₀.1, hEt₀.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hEt₀.2.2 T t
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
        isSurjective := hSurj₀ }⟩
  · intro T a b hstr R
    let a0 : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor := a
    let b0 : (schemeStack T).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor := b
    let R' : SpaceRep (a0 ≫ ι) (b0 ≫ ι) :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun c => R.equiv c ⋙ mapPullback a0 b0 c
        isEquivalence := fun c =>
          haveI := R.isEquivalence c
          ((R.equiv c).asEquivalence.trans (pbEquiv a0 b0 c)).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (mapPullback a0 b0 _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hMapNat a0 b0 u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hstr' : X.str (((a0 ≫ ι).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        X.str (((b0 ≫ ι).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := hstr
    exact W.isSeparated.2 T (a0 ≫ ι) (b0 ≫ ι) hstr' R'

end HodgeAtoms.Stack
