module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `ι : 𝒰 ⟶ 𝒳` is a morphism of stacks over `B` that is fully faithful on every fibre,
then separatedness of `𝒳` over `B` implies separatedness of `𝒰` over `B`: a representation
of the fibre product of two objects of `𝒰` transfers along `ι` to a representation of their
images in `𝒳`, with the same representing space and the same relative isomorphism morphism. -/
@[blueprint "separated_stack_of_fibrewise_fully_faithful"]
theorem isSeparatedStack_of_fibrewiseFullyFaithful {B : Scheme.{u}} {𝒰 𝒳 : StackOver B}
    (ι : 𝒰.X.toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor)
    (hff : ∀ b : Scheme.{u}ᵒᵖ, ((ι).app ⟨b⟩).toFunctor.FullyFaithful)
    (h𝒳 : dmFiniteTypeProperStacks.IsSeparatedStack 𝒳)
    (h𝒰alg : IsAlgebraicStack 𝒰.X)
    (hιstr : ∀ (T : Scheme.{u}) (x : 𝒰.X.toSchPseudofunctor.obj ⟨op T⟩),
      𝒳.str ((ι.app ⟨op T⟩).toFunctor.obj x) = 𝒰.str x) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒰 := by
  have subScheme : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {X' Y' : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p q : X' ⟶ Y'), p = q := by
    intro V b X' Y' p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  let mapPullback {Uq Tq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (t : (schemeStack Tq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd,
        (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
          ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩ }
  let invPullback {Uq Tq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (t : (schemeStack Tq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (hff b).preimageIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd, (hff b).map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simpa [CategoryTheory.Functor.FullyFaithful.preimageIso] using k.w)⟩ }
  let pbEquiv {Uq Tq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (t : (schemeStack Tq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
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
  have hcomp_nat_hom : ∀ {Uq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack Uq).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x) ≫
          (ι.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj x) := by
    intro Uq a b b' u x
    exact Pseudofunctor.StrongTrans.comp_naturality_hom_app a ι u.toLoc x
  have hcomp_nat_inv : ∀ {F G H : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
      (η : F ⟶ G) (θ : G ⟶ H) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : F.obj ⟨b⟩),
      ((η ≫ θ).naturality u.toLoc).inv.toNatTrans.app x =
        (θ.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫
          (θ.app ⟨b'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro F G H η θ b b' u x
    let T : F.obj ⟨b⟩ ⟶ F.obj ⟨b'⟩ := F.map u.toLoc
    let Uu : G.obj ⟨b⟩ ⟶ G.obj ⟨b'⟩ := G.map u.toLoc
    let V : H.obj ⟨b⟩ ⟶ H.obj ⟨b'⟩ := H.map u.toLoc
    let ηa : F.obj ⟨b⟩ ⟶ G.obj ⟨b⟩ := η.app ⟨b⟩
    let ηb : F.obj ⟨b'⟩ ⟶ G.obj ⟨b'⟩ := η.app ⟨b'⟩
    let θa : G.obj ⟨b⟩ ⟶ H.obj ⟨b⟩ := θ.app ⟨b⟩
    let θb : G.obj ⟨b'⟩ ⟶ H.obj ⟨b'⟩ := θ.app ⟨b'⟩
    let m : ηa ≫ Uu ⟶ T ≫ ηb := (η.naturality u.toLoc).inv
    let n : θa ≫ V ⟶ Uu ≫ θb := (θ.naturality u.toLoc).inv
    have h : ((α_ ηa θa V).hom ≫ ηa ◁ n ≫ (α_ ηa Uu θb).inv ≫ m ▷ θb ≫
        (α_ T ηb θb).hom).toNatTrans.app x =
        n.toNatTrans.app (ηa.toFunctor.obj x) ≫ θb.toFunctor.map (m.toNatTrans.app x) := by
      simp
    exact (congrArg (fun k => k.toNatTrans.app x)
      (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv η θ u.toLoc)).trans h
  have h2fp : ∀ {F G H : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hMapNat {Uq Tq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (t : (schemeStack Tq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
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
      have hιnat : ∀ {x y : 𝒰.X.toSchPseudofunctor.obj ⟨b⟩} (ψ : x ⟶ y),
          (ι.naturality u.toLoc).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((ι.app ⟨b⟩).toFunctor.map ψ) =
          (ι.app ⟨b'⟩).toFunctor.map ((𝒰.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ψ) ≫
            (ι.naturality u.toLoc).hom.toNatTrans.app y :=
        fun ψ => ((ι.naturality u.toLoc).hom.toNatTrans.naturality ψ).symm
      have hιinv : ∀ (y : 𝒰.X.toSchPseudofunctor.obj ⟨b⟩),
          (ι.naturality u.toLoc).hom.toNatTrans.app y ≫
            (ι.naturality u.toLoc).inv.toNatTrans.app y = 𝟙 _ :=
        fun y => congrArg (fun η => η.toNatTrans.app y) (ι.naturality u.toLoc).hom_inv_id
      show ((ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          (ι.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj c.fst)) ≫
          (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((ι.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
          ((ι.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd)) =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (𝒰.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
          (t.naturality u.toLoc).inv.toNatTrans.app c.snd)
      rw [Category.assoc ((ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app c.fst))
          ((ι.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj c.fst))
          ((𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((ι.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
            ((ι.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
              (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd))),
        ← Category.assoc ((ι.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj c.fst))
          ((𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((ι.app ⟨b⟩).toFunctor.map c.iso.hom))
          ((ι.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd)),
        hιnat,
        Category.assoc ((ι.app ⟨b'⟩).toFunctor.map ((𝒰.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom))
          ((ι.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd))
          ((ι.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd)),
        ← Category.assoc ((ι.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd))
          ((ι.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd))
          ((ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd)),
        hιinv, Category.id_comp,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    · intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact subScheme _ _
  have hInvNat {Uq Tq : Scheme.{u}}
      (a : (schemeStack Uq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
      (t : (schemeStack Tq).toSchPseudofunctor ⟶ 𝒰.X.toSchPseudofunctor)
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
  refine (dmFiniteTypeProperStacks_isSeparated_iff 𝒰).mpr ⟨h𝒰alg, ?_⟩
  intro T a b hstr R
  let R' : SpaceRep (a ≫ ι) (b ≫ ι) :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun c => R.equiv c ⋙ mapPullback a b c
      isEquivalence := fun c =>
        haveI := R.isEquivalence c
        ((R.equiv c).asEquivalence.trans (pbEquiv a b c)).isEquivalence_functor
      naturality := fun u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (mapPullback a b _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hMapNat a b u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  have hstr' : 𝒳.str (((a ≫ ι).app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      𝒳.str (((b ≫ ι).app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    have e1 : ((a ≫ ι).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
        (ι.app ⟨op T⟩).toFunctor.obj
          ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := rfl
    have e2 : ((b ≫ ι).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
        (ι.app ⟨op T⟩).toFunctor.obj
          ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := rfl
    rw [e1, e2, hιstr, hιstr]
    exact hstr
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    exact (SpaceRep.toBase_app R' b x).trans (SpaceRep.toBase_app R b x).symm
  have htoSource : R'.toSource = R.toSource := by
    ext b x
    exact (SpaceRep.toSource_app R' b x).trans (SpaceRep.toSource_app R b x).symm
  have hbase : R'.isomToBase = R.isomToBase := by
    rw [SpaceRep.isomToBase_eq, SpaceRep.isomToBase_eq]
    congr 1
  convert ((dmFiniteTypeProperStacks_isSeparated_iff 𝒳).mp h𝒳).2 T (a ≫ ι) (b ≫ ι) hstr' R' using 1
  · unfold SpaceRep.isomSpace
    congr 1
  · exact HEq.symm (heq_of_eq hbase)

end HodgeAtoms.Stack
