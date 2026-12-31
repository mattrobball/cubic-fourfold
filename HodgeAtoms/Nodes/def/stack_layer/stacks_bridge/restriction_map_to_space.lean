module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategory
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The functor from the total category of the restriction to `B` of an algebraic space
`M` over `S` (read as a stack over `S`) to the category fibred in groupoids of the
restriction of `M` to `B`: it sends a point to the pair of its base and its underlying
section of `M`. This is the functor used in `exists_restrictionMap_to_space`, extracted
so that its being an equivalence can be stated and used separately. -/
noncomputable def toSpaceRestrictionFunctor {S : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS : B.Contains S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)) :
    ToBigFppfObj B S hS (StackOver.ofAlgSpace M) ⥤
      (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.obj :=
  { obj := fun a => ⟨a.base, Discrete.mk
      ⟨pt M.left.obj a.fiber,
        (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op a.base) _).2 a.str_eq⟩⟩
    map {a b} m :=
      { base := m.base
        fiber := Discrete.eqToHom (by
          apply Subtype.ext
          exact (hom_eq M.left.obj m.fiber).trans
            (pt_map (F := M.left.obj) (g := m.base.left.hom) (M := b.fiber))) }
    map_id a := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · rfl
      · apply Discrete.hom_eq
    map_comp m n := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · rfl
      · apply Discrete.hom_eq }

/-- A morphism into an algebraic space restricts to a morphism into the category of elements of
the restricted space. On objects the morphism sends a point to its image section. -/
@[blueprint "def.stack_layer.stacks_bridge.restriction_map_to_space"]
theorem exists_restrictionMap_to_space {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (p : StackOver.Hom X (StackOver.ofAlgSpace M)) :
    ∃ f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor,
      ∀ a : ToBigFppfObj B S hS X,
        ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
          x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
          f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩ := by
  let F := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
  let sectionOf (a : ToBigFppfObj B S hS (StackOver.ofAlgSpace M)) : F.obj (op a.base) :=
    ⟨pt M.left.obj a.fiber,
      (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op a.base) _).2 a.str_eq⟩
  let E := toSpaceRestrictionFunctor B hS M
  have hE : E ⋙ (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p =
      toBigFppfProj B S hS (StackOver.ofAlgSpace M) := by
    refine CategoryTheory.Functor.ext
      (F := E ⋙ (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p)
      (G := toBigFppfProj B S hS (StackOver.ofAlgSpace M))
      (fun a => (toBigFppfProj_obj B S hS _ a).symm) ?_
    intro a b m
    let ea := toBigFppfProj_obj B S hS (StackOver.ofAlgSpace M) a
    let eb := toBigFppfProj_obj B S hS (StackOver.ofAlgSpace M) b
    change m.base = eqToHom ea.symm ≫
      (toBigFppfProj B S hS (StackOver.ofAlgSpace M)).map m ≫ eqToHom eb
    rw [toBigFppfProj_map]
    change m.base = eqToHom ea.symm ≫
      (eqToHom ea ≫ m.base ≫ eqToHom eb.symm) ≫ eqToHom eb
    calc
      m.base = (eqToHom ea.symm ≫ eqToHom ea) ≫ m.base ≫
          (eqToHom eb.symm ≫ eqToHom eb) := by
        rw [eqToHom_trans ea.symm ea, eqToHom_trans eb.symm eb]
        simp
      _ = _ := by simp only [Category.assoc]
  let f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F :=
    Bicategory.InducedBicategory.mkHom
      { toFunctor := toCatFiberedInGroupoidsToObj B S hS X ⋙ toBigFppfFunctor B S hS p ⋙ E
        w := by
          rw [Functor.assoc, Functor.assoc, hE, toBigFppfFunctor_comp_proj,
            toCatFiberedInGroupoidsToObj_comp_proj] }
  refine ⟨f, fun a => ?_⟩
  let b : ToBigFppfObj B S hS (StackOver.ofAlgSpace M) :=
    ⟨⟨a.base, (p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber⟩,
      (p.str_app a.base.left.obj a.fiber).trans a.str_eq⟩
  refine ⟨sectionOf b, rfl, ?_⟩
  change E.obj ((toBigFppfFunctor B S hS p).obj
    ((toCatFiberedInGroupoidsToObj B S hS X).obj (toCatFiberedInGroupoidsObj B S hS a))) = _
  rw [toCatFiberedInGroupoidsToObj_obj, toBigFppfFunctor_obj]
  rfl

/-- The functor `toSpaceRestrictionFunctor` is an equivalence of categories, over the
big fppf site: it commutes with the projections to the site, and on objects it sends a
point to the pair of its base and its underlying section of `M`. Essential surjectivity
sends a section of the restricted space to the point of `M` it names over the same base;
fullness and faithfulness hold because arrows over a fixed base morphism in both
categories are equalities of pulled-back sections. -/
theorem toSpaceRestrictionFunctor_isEquivalence {S : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS : B.Contains S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)) :
    (toSpaceRestrictionFunctor B hS M).IsEquivalence ∧
      toSpaceRestrictionFunctor B hS M ⋙
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p =
        toBigFppfProj B S hS (StackOver.ofAlgSpace M) ∧
      ∀ a : ToBigFppfObj B S hS (StackOver.ofAlgSpace M),
        ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
          x.1 = pt M.left.obj a.fiber ∧
            (toSpaceRestrictionFunctor B hS M).obj a = ⟨a.base, Discrete.mk x⟩ := by
  refine ⟨?_, ?_, fun a => ⟨⟨pt M.left.obj a.fiber,
    (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op a.base) _).2 a.str_eq⟩,
    rfl, rfl⟩⟩
  · have hFaithful : (toSpaceRestrictionFunctor B hS M).Faithful := by
      constructor
      intro X Y f g h
      obtain ⟨fb, ff⟩ := f
      obtain ⟨gb, gg⟩ := g
      have hb : fb = gb := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      subst hb
      obtain ⟨ff'⟩ := ff
      obtain ⟨gg'⟩ := gg
      rfl
    have hFull : (toSpaceRestrictionFunctor B hS M).Full := by
      constructor
      intro X Y φ
      change (⟨X.base, Discrete.mk ⟨pt M.left.obj X.fiber,
          (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op X.base) _).2
            X.str_eq⟩⟩ :
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.obj) ⟶
        ⟨Y.base, Discrete.mk ⟨pt M.left.obj Y.fiber,
          (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op Y.base) _).2
            Y.str_eq⟩⟩ at φ
      have hφ := Discrete.eq_of_hom
        (α := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op X.base)) φ.fiber
      have h1 := congrArg Subtype.val hφ
      refine ⟨⟨φ.base, Pseudofunctor.ofPresheaf.homMk ?_⟩, ?_⟩
      · exact h1.trans
          (pt_map (F := M.left.obj) (g := φ.base.left.hom) (M := Y.fiber)).symm
      · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        exact Discrete.hom_eq
    have hEssSurj : (toSpaceRestrictionFunctor B hS M).EssSurj := by
      constructor
      intro y
      refine ⟨{ base := y.base
                fiber := (Pseudofunctor.ofPresheaf.objEquiv
                    (Opposite.op y.base.left.obj)).symm y.fiber.as.1
                str_eq := ?_ }, ⟨eqToIso rfl⟩⟩
      exact (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op y.base) _).1
        y.fiber.as.2
    exact ⟨hFaithful, hFull, hEssSurj⟩
  · refine CategoryTheory.Functor.ext
      (F := toSpaceRestrictionFunctor B hS M ⋙
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p)
      (G := toBigFppfProj B S hS (StackOver.ofAlgSpace M))
      (fun a => (toBigFppfProj_obj B S hS _ a).symm) ?_
    intro a b m
    let ea := toBigFppfProj_obj B S hS (StackOver.ofAlgSpace M) a
    let eb := toBigFppfProj_obj B S hS (StackOver.ofAlgSpace M) b
    change m.base = eqToHom ea.symm ≫
      (toBigFppfProj B S hS (StackOver.ofAlgSpace M)).map m ≫ eqToHom eb
    rw [toBigFppfProj_map]
    change m.base = eqToHom ea.symm ≫
      (eqToHom ea ≫ m.base ≫ eqToHom eb.symm) ≫ eqToHom eb
    calc
      m.base = (eqToHom ea.symm ≫ eqToHom ea) ≫ m.base ≫
          (eqToHom eb.symm ≫ eqToHom eb) := by
        rw [eqToHom_trans ea.symm ea, eqToHom_trans eb.symm eb]
        simp
      _ = _ := by simp only [Category.assoc]

end HodgeAtoms.Stack.StacksBridge
