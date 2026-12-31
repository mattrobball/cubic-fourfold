module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section
open CategoryTheory Opposite AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Equality of represented points gives an isomorphism preserving the two base cells. -/
theorem forgettingAtlasTransport
    {K Y M : SchPseudofunctor.{0}} {T : Scheme.{0}} (t : Y ⟶ M)
    (b : (schemeStack T).toSchPseudofunctor ⟶ M) (R : SpaceRep t b)
    (F G : K ⟶ Y) (q : K ⟶ (schemeStack T).toSchPseudofunctor)
    (α : F ≫ t ≅ q ≫ b) (β : G ≫ t ≅ q ≫ b)
    (h : ∀ u (x : K.obj u),
      R.pointOf (((lift t b F q α).app u).toFunctor.obj x) =
      R.pointOf (((lift t b G q β).app u).toFunctor.obj x)) :
    ∃ c : F ≅ G, ∀ u (x : K.obj u),
      (α.hom.as.app u).toNatTrans.app x =
        (t.app u).toFunctor.map ((c.hom.as.app u).toNatTrans.app x) ≫
          (β.hom.as.app u).toNatTrans.app x := by
  let A := lift t b F q α
  let B := lift t b G q β
  have uniq (u) {x y : (TauCeti.Stack.twoFiberProduct t b).obj u} (f g : x ⟶ y) : f = g :=
    (R.subsingleton_hom u.as x y).elim f g
  let j (u) (x : K.obj u) : (A.app u).toFunctor.obj x ≅ (B.app u).toFunctor.obj x :=
    Classical.choice (R.pointOf_eq_iff.mp (h u x))
  let e (u) : A.app u ≅ B.app u :=
    Cat.Hom.isoMk (NatIso.ofComponents (F := (A.app u).toFunctor) (G := (B.app u).toFunctor)
      (j u) (fun _ => uniq u _ _))
  have he : ∃ a : A ≅ B, ∀ u, a.hom.as.app u = (e u).hom := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk e ?_, fun _ => rfl⟩
    intro u v f
    apply Cat.Hom₂.ext
    ext x
    exact uniq v _ _
  obtain ⟨a, ha⟩ := he
  refine ⟨(liftCompFst t b F q α).symm ≪≫ whiskerRightIso a (fst t b) ≪≫
    liftCompFst t b G q β, ?_⟩
  intro u x
  let l := (a.hom.as.app u).toNatTrans.app x
  have hs : l.snd = 𝟙 ((q.app u).toFunctor.obj x) := HodgeAtoms.schemeStack_hom_subsingleton u _ _
  have hw : (t.app u).toFunctor.map l.fst ≫ (β.hom.as.app u).toNatTrans.app x =
      (α.hom.as.app u).toNatTrans.app x ≫ (b.app u).toFunctor.map l.snd := l.w
  change _ = (t.app u).toFunctor.map (𝟙 _ ≫ l.fst ≫ 𝟙 _) ≫ _
  erw [Category.id_comp, Category.comp_id, hw, hs, (b.app u).toFunctor.map_id, Category.comp_id]

end HodgeAtoms.Stack
