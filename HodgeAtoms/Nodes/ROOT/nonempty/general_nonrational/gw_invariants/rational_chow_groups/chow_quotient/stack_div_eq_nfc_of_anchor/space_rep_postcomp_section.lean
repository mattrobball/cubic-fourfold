module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The object `t` and the identity of its image define a section of the represented
base change of `g` by that image. -/
@[blueprint "space_rep_postcomp_section"]
theorem spaceRep_postcomp_section {G H : SchPseudofunctor.{u}}
    (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (S : SpaceRep g (t.vcomp g)) :
    ∃ k : yoneda.obj T ⟶ S.space, k ≫ S.toBase = 𝟙 _ ∧
      ∀ (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ T),
        k.app b y = S.pointOf ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩ := by
  let c (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ T) :
      CategoricalPullback (g.app ⟨b⟩).toFunctor ((t.vcomp g).app ⟨b⟩).toFunctor :=
    ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩
  let k : yoneda.obj T ⟶ S.space :=
    { app := fun b => TypeCat.ofHom fun y => S.pointOf (c b y)
      naturality := fun {b b'} v => by
        ext y
        change S.pointOf (c b' (v.unop ≫ y)) = S.space.map v (S.pointOf (c b y))
        rw [← S.pointOf_restrict]
        apply S.pointOf_eq_iff.mpr
        let x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨y⟩⟩
        refine ⟨CategoricalPullback.mkIso
          ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app x) (Iso.refl _) ?_⟩
        have hs := twoFibreProduct_map_obj_iso_hom.{u, u + 1} g (t.vcomp g) v (c b y)
        change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g (t.vcomp g) v).obj
          (c b y)).iso.hom = _ at hs
        rw [hs]
        change (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app x) ≫
            (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x) ≫
            (H.map v.toLoc).toFunctor.map (𝟙 _) ≫
            ((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app x =
          𝟙 _ ≫ ((t.vcomp g).app ⟨b'⟩).toFunctor.map (𝟙 _)
        erw [(H.map v.toLoc).toFunctor.map_id _, Category.id_comp]
        have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app t g v.toLoc x
        have he := congrArg (fun z => z ≫
          ((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app x) hc.symm
        exact (Category.assoc
          ((g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app x))
          ((g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x))
          (((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app x)).symm.trans
          (he.trans ((Cat.Hom.hom_inv_id_toNatTrans_app ((t.vcomp g).naturality v.toLoc) x).trans
            ((((t.vcomp g).app ⟨b'⟩).toFunctor.map_id
              (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj x)).symm.trans
              (Category.id_comp _).symm))) }
  refine ⟨k, ?_, fun _ _ => rfl⟩
  ext b y
  change S.toBase.app b (S.pointOf (c b y)) = y
  rw [S.toBase_app]
  obtain ⟨e⟩ := S.pointOf_eq_iff.mp (S.pointOf_objOf (S.pointOf (c b y)))
  exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd

end HodgeAtoms.Stack
