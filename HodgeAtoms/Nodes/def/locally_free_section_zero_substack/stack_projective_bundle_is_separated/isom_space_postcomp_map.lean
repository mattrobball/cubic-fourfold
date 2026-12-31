module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Postcomposing two objects `a`, `b` of a stack with a morphism `π` induces a map between the
representing algebraic spaces of their 2-fibre products, compatible with both projections and
sending a point to the point represented by the image of its isomorphism under `π`. -/
theorem exists_spaceRep_isom_postcomp_map {G H : SchPseudofunctor.{u}}
    (π : G.StrongTrans H) {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a b) (RH : SpaceRep (a.vcomp π) (b.vcomp π)) :
    ∃ q : R.space ⟶ RH.space,
      q ≫ RH.toBase = R.toBase ∧ q ≫ RH.toSource = R.toSource ∧
      ∀ (b' : Scheme.{u}ᵒᵖ) (x : R.space.obj b'),
        q.app b' x = RH.pointOf
          ⟨(R.objOf x).fst,
            (R.objOf x).snd,
            (π.app ⟨b'⟩).toFunctor.mapIso (R.objOf x).iso⟩ := by
  classical
  -- The fibre functor induced by `π`: it fixes both components and applies `π` to the iso.
  let Φ : ∀ (s : Scheme.{u}ᵒᵖ),
      CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor ⥤
        CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor ((b.vcomp π).app ⟨s⟩).toFunctor :=
    fun s =>
      { obj := fun c => ⟨c.fst, c.snd, (π.app ⟨s⟩).toFunctor.mapIso c.iso⟩
        map := fun k => ⟨k.fst, k.snd, by
                have hk := congrArg (π.app ⟨s⟩).toFunctor.map k.w
                rw [(π.app ⟨s⟩).toFunctor.map_comp, (π.app ⟨s⟩).toFunctor.map_comp] at hk
                exact hk⟩
        map_id := fun c => by
                apply CategoricalPullback.hom_ext <;> simp
        map_comp := fun k l => by
                apply CategoricalPullback.hom_ext <;> simp }
  have hR {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s') (x : R.space.obj s) :
      Nonempty (R.objOf (R.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
    apply (R.pointOf_eq_iff).1
    calc
      R.pointOf (R.objOf (R.space.map v x)) = R.space.map v x := R.pointOf_objOf _
      _ = R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj (R.objOf x)) := by
        rw [R.pointOf_restrict, R.pointOf_objOf]
  have hΦrestrict {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
      (c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor) :
      Nonempty ((Φ s').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
          ((Φ s).obj c)) := by
    change Nonempty ((⟨((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).fst,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).snd,
        (π.app ⟨s'⟩).toFunctor.mapIso
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).iso⟩ :
        CategoricalPullback ((a.vcomp π).app ⟨s'⟩).toFunctor
          ((b.vcomp π).app ⟨s'⟩).toFunctor) ≅
      (⟨((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).fst,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).snd,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
          ((Φ s).obj c)).iso⟩ :
        CategoricalPullback ((a.vcomp π).app ⟨s'⟩).toFunctor
          ((b.vcomp π).app ⟨s'⟩).toFunctor))
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp only [CategoryTheory.Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
    have h₁ : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
        ((Φ s).obj c)).iso.hom = _ :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} (a.vcomp π) (b.vcomp π) v ((Φ s).obj c)
    have h₂ : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).iso.hom = _ :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} a b v c
    have h₃ : ((a.vcomp π).naturality v.toLoc).hom.toNatTrans.app ((Φ s).obj c).fst =
        (π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
          (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (F := (schemeStack T).toSchPseudofunctor) (G := G) (H := H) a π v.toLoc c.fst
    have hinv : ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd =
        (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
          (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd) := by
      let T₁ : (schemeStack T).toSchPseudofunctor.obj ⟨s⟩ ⟶
          (schemeStack T).toSchPseudofunctor.obj ⟨s'⟩ :=
        (schemeStack T).toSchPseudofunctor.map v.toLoc
      let U₁ : G.obj ⟨s⟩ ⟶ G.obj ⟨s'⟩ := G.map v.toLoc
      let V₁ : H.obj ⟨s⟩ ⟶ H.obj ⟨s'⟩ := H.map v.toLoc
      let ηa : (schemeStack T).toSchPseudofunctor.obj ⟨s⟩ ⟶ G.obj ⟨s⟩ := b.app ⟨s⟩
      let ηb : (schemeStack T).toSchPseudofunctor.obj ⟨s'⟩ ⟶ G.obj ⟨s'⟩ := b.app ⟨s'⟩
      let θa : G.obj ⟨s⟩ ⟶ H.obj ⟨s⟩ := π.app ⟨s⟩
      let θb : G.obj ⟨s'⟩ ⟶ H.obj ⟨s'⟩ := π.app ⟨s'⟩
      let m : ηa ≫ U₁ ⟶ T₁ ≫ ηb := (b.naturality v.toLoc).inv
      let n : θa ≫ V₁ ⟶ U₁ ≫ θb := (π.naturality v.toLoc).inv
      have h : ((CategoryTheory.Bicategory.associator ηa θa V₁).hom ≫
            CategoryTheory.Bicategory.whiskerLeft ηa n ≫
            (CategoryTheory.Bicategory.associator ηa U₁ θb).inv ≫
            CategoryTheory.Bicategory.whiskerRight m θb ≫
            (CategoryTheory.Bicategory.associator T₁ ηb θb).hom).toNatTrans.app c.snd =
          n.toNatTrans.app (ηa.toFunctor.obj c.snd) ≫
            θb.toFunctor.map (m.toNatTrans.app c.snd) := by
        simp
      exact (congrArg (fun k => k.toNatTrans.app c.snd)
        (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv b π v.toLoc)).trans h
    have hmid : (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) ≫
        (H.map v.toLoc).toFunctor.map ((π.app ⟨s⟩).toFunctor.map c.iso.hom) ≫
          (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) =
        (π.app ⟨s'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) := by
      have hnat : (π.app ⟨s'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
          (π.naturality v.toLoc).hom.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) =
        (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) ≫
          (H.map v.toLoc).toFunctor.map ((π.app ⟨s⟩).toFunctor.map c.iso.hom) :=
        (π.naturality v.toLoc).hom.toNatTrans.naturality c.iso.hom
      calc (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) ≫
            (H.map v.toLoc).toFunctor.map ((π.app ⟨s⟩).toFunctor.map c.iso.hom) ≫
              (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd)
          = ((π.app ⟨s'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
              (π.naturality v.toLoc).hom.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd)) ≫
              (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) := by
            rw [← Category.assoc, ← hnat]
        _ = (π.app ⟨s'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) := by
            simp
    rw [h₁, hinv, h₃]
    rw [show ((Φ s).obj c).iso.hom = (π.app ⟨s⟩).toFunctor.map c.iso.hom from rfl]
    change _ = (π.app ⟨s'⟩).toFunctor.map
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj c).iso.hom)
    rw [h₂]
    calc ((π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
          (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst)) ≫
        (H.map v.toLoc).toFunctor.map ((π.app ⟨s⟩).toFunctor.map c.iso.hom) ≫
          (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
          (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd)
        = (π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
          ((π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) ≫
            (H.map v.toLoc).toFunctor.map ((π.app ⟨s⟩).toFunctor.map c.iso.hom) ≫
            (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd)) ≫
          (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd) := by
          simp only [Category.assoc]
      _ = (π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
          (π.app ⟨s'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
          (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd) := by
          rw [hmid]
      _ = (π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map v.toLoc).toFunctor.map c.iso.hom ≫
          (b.naturality v.toLoc).inv.toNatTrans.app c.snd) := by
          simp only [CategoryTheory.Functor.map_comp]
  let q : R.space ⟶ RH.space :=
    { app := (fun s => TypeCat.ofHom fun x => RH.pointOf ((Φ s).obj (R.objOf x))),
      naturality := (fun {s s'} v => by
        apply ConcreteCategory.hom_ext
        intro x
        change RH.pointOf ((Φ s').obj (R.objOf (R.space.map v x))) =
          RH.space.map v (RH.pointOf ((Φ s).obj (R.objOf x)))
        rw [← RH.pointOf_restrict]
        apply (RH.pointOf_eq_iff).2
        obtain ⟨e⟩ := hR v x
        obtain ⟨e₂⟩ := hΦrestrict v (R.objOf x)
        exact ⟨(Φ s').mapIso e ≪≫ e₂⟩) }
  have hpoint_snd : ∀ (s : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor ((b.vcomp π).app ⟨s⟩).toFunctor),
      RH.toBase.app s (RH.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) s c.snd := by
    intro s c
    rw [RH.toBase_app]
    obtain ⟨e⟩ : Nonempty (RH.objOf (RH.pointOf c) ≅ c) :=
      (RH.pointOf_eq_iff).1 (RH.pointOf_objOf _)
    exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
  have hpoint_fst : ∀ (s : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor ((b.vcomp π).app ⟨s⟩).toFunctor),
      RH.toSource.app s (RH.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) s c.fst := by
    intro s c
    rw [RH.toSource_app]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) s
      (RH.objOf (RH.pointOf c)).fst = _
    obtain ⟨e⟩ : Nonempty (RH.objOf (RH.pointOf c) ≅ c) :=
      (RH.pointOf_eq_iff).1 (RH.pointOf_objOf _)
    exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
  refine ⟨q, ?_, ?_, ?_⟩
  · ext s x
    change RH.toBase.app s (RH.pointOf ((Φ s).obj (R.objOf x))) = R.toBase.app s x
    rw [hpoint_snd, R.toBase_app]
  · ext s x
    change RH.toSource.app s (RH.pointOf ((Φ s).obj (R.objOf x))) = R.toSource.app s x
    rw [hpoint_fst, R.toSource_app]
    rfl
  · intro s' x
    rfl

end HodgeAtoms.Stack
