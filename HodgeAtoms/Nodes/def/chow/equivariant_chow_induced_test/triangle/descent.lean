module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.local_bijective
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- An equivalence after pullback gives bijectivity on arrows whose source
lies over an object lifted by the base map. -/
theorem pullback_snd_local_bijective {B C D : Type*} [Category* B] [Category* C]
    [Category* D] [IsGroupoid D] (F : B ⥤ D) (G : C ⥤ D)
    [(CategoricalPullback.π₂ F G).IsEquivalence]
    (x y : B) (c : C) (e : F.obj x ≅ G.obj c) :
    Function.Bijective (fun f : x ⟶ y => F.map f) := by
  let p := CategoricalPullback.π₂ F G
  let X : CategoricalPullback F G := ⟨x, c, e⟩
  let Y (a : F.obj x ⟶ F.obj y) : CategoricalPullback F G := ⟨y, c, (asIso a).symm ≪≫ e⟩
  have lift (f : x ⟶ y) (a : F.obj x ⟶ F.obj y) (h : F.map f = a) :
      ∃ l : X ⟶ Y a, l.fst = f ∧ l.snd = 𝟙 c := by
    refine ⟨⟨f, 𝟙 c, ?_⟩, rfl, rfl⟩
    change F.map f ≫ (asIso a).inv ≫ e.hom = e.hom ≫ G.map (𝟙 c)
    rw [h, G.map_id, Category.comp_id]
    exact (asIso a).hom_inv_id_assoc _
  constructor
  · intro f g h
    obtain ⟨l, hl, il⟩ := lift f (F.map g) h
    obtain ⟨m, hm, im⟩ := lift g (F.map g) rfl
    have eq : l = m := p.map_injective (il.trans im.symm)
    exact hl.symm.trans ((congrArg CategoricalPullback.Hom.fst eq).trans hm)
  · intro a
    obtain ⟨l, hl⟩ := p.map_surjective (X := X) (Y := Y a) (𝟙 c)
    refine ⟨l.fst, ?_⟩
    change l.snd = 𝟙 c at hl
    have hh := l.w
    change F.map l.fst ≫ (asIso a).inv ≫ e.hom = e.hom ≫ G.map l.snd at hh
    rw [hl, G.map_id, Category.comp_id] at hh
    exact (cancel_mono ((asIso a).inv ≫ e.hom)).mp (hh.trans ((asIso a).hom_inv_id_assoc _).symm)

/-- A fibrewise equivalence descends along a map locally essentially surjective
on objects in the fppf topology. -/
theorem isFiberwiseEquiv_of_locallyLiftable_square
    {A B C D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A B} {j : StackInGroupoids.Hom A C}
    {f : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian k j f t) (ht : t.IsLocallyEssSurj Scheme.fppfTopology)
    (hj : j.IsFiberwiseEquiv) : f.IsFiberwiseEquiv := by
  have := B.isStack
  have := D.isStack
  have := D.isGroupoid
  obtain ⟨cell, hc⟩ := hsq.exists_lift_isEquivalence
  have proj (T : Scheme.{u}) : (CategoricalPullback.π₂ (f.app ⟨op T⟩).toFunctor
      (t.app ⟨op T⟩).toFunctor).IsEquivalence := by
    let l := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t k j cell).app ⟨op T⟩).toFunctor
    let p := CategoricalPullback.π₂ (f.app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor
    have : l.IsEquivalence := hc (op T)
    have : (l ⋙ p).IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hj T
    exact Functor.isEquivalence_of_comp_left l p
  have hsurj : f.IsLocallyEssSurj Scheme.fppfTopology := by
    constructor
    intro U y
    obtain ⟨R, hR, h⟩ := ht.exists_covering_lift y
    refine ⟨R, hR, ?_⟩
    intro V g hg
    obtain ⟨z, ⟨i⟩⟩ := h g hg
    let p := CategoricalPullback.π₂ (f.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor
    have : p.IsEquivalence := proj V
    let x := p.objPreimage z
    exact ⟨x.fst, ⟨x.iso ≪≫ (t.app ⟨op V⟩).toFunctor.mapIso (p.objObjPreimageIso z) ≪≫ i⟩⟩
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  apply isEquivalence_of_local_hom_bijective Scheme.fppfTopology f hsurj
  intro U x y
  obtain ⟨R, hR, h⟩ := ht.exists_covering_lift ((f.app ⟨op U⟩).toFunctor.obj x)
  refine ⟨R, hR, ?_⟩
  intro V g hg
  obtain ⟨z, ⟨i⟩⟩ := h g hg
  have := proj V
  exact pullback_snd_local_bijective _ (t.app ⟨op V⟩).toFunctor _ _ z
    (f.naturalityObjIso g.op.toLoc x ≪≫ i.symm)

end HodgeAtoms.Stack
