module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_maps

/-!
# Derived maps act on classes of quotient objects through a functor

For a derived Picard assignment, let a functor on the target category restrict along the
localization to the cokernel of the truncated arrows. Then the map assigned to a morphism of the
target category acts on classes of objects by the functor.
-/

public section

set_option autoImplicit false

universe u v w ux vx ud vd

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
  {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {L : X ⥤ D}
  {h : ∀ K, (PicardStackDiagram.ofArrow J (trunc.obj K)).Transition}
  {maps : PicardStackDiagram.LocalizedMaps
    (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h L.obj}
  {chain : ∀ {K K'}, (K ⟶ K') →
    (PicardStackDiagram.ofArrow J (trunc.obj K)).Hom
      (PicardStackDiagram.ofArrow J (trunc.obj K')) (h K) (h K')}

/-- Let `H` be a functor on the target of the localization whose values are targets of maps `γ`
from the cokernels of the truncated arrows, natural for maps of complexes. Then the map assigned to
a morphism `φ` which becomes a map of complexes after an invertible map of complexes acts on
classes by `H φ`. -/
theorem quotientObjectClass_derivedMap_of_functor
    (hAssign : IsDerivedPicardAssignment J trunc L
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h (@maps) (@chain))
    (H : D ⥤ Sheaf J AddCommGrpCat.{w})
    (γ : ∀ K, cokernel (trunc.obj K).hom ⟶ H.obj (L.obj K))
    (hγ : ∀ {K K' : X} (f : K ⟶ K'),
      cokernel.map (trunc.obj K).hom (trunc.obj K').hom (trunc.map f).left (trunc.map f).right
        (trunc.map f).w ≫ γ K' = γ K ≫ H.map (L.map f))
    {K K' : X} (φ : L.obj K ⟶ L.obj K')
    (hφ : ∃ (M : X) (g : K ⟶ M) (s : K' ⟶ M), IsIso (L.map s) ∧ φ ≫ L.map s = L.map g) (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    (γ K').hom.app (op U)
        (quotientObjectClass U (((maps φ).toStrongTrans.app ⟨op U⟩).toFunctor.obj x)) =
      (H.map φ).hom.app (op U) ((γ K).hom.app (op U) (quotientObjectClass U x)) := by
  obtain ⟨M, g, s, hs, e⟩ := hφ
  have hc {K K' : X} (f : K ⟶ K') (c : (cokernel (trunc.obj K).hom).obj.obj (op U)) :
      (γ K').hom.app (op U) ((cokernel.map (trunc.obj K).hom (trunc.obj K').hom (trunc.map f).left
        (trunc.map f).right (trunc.map f).w).hom.app (op U) c) =
      (H.map (L.map f)).hom.app (op U) ((γ K).hom.app (op U) c) :=
    ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op U)) (hγ f)) c
  have hinj : Function.Injective ((H.map (L.map s)).hom.app (op U)) := by
    intro a b hab
    have hi (c : (H.obj (L.obj K')).obj.obj (op U)) :
        (inv (H.map (L.map s))).hom.app (op U) ((H.map (L.map s)).hom.app (op U) c) = c :=
      ConcreteCategory.congr_hom
        (congrArg (fun t => t.hom.app (op U)) (IsIso.hom_inv_id (H.map (L.map s)))) c
    rw [← hi a, hab, hi b]
  apply hinj
  have h₁ := (quotientObjectClass_derivedMap_of_chain hAssign g U x).symm.trans
    ((quotientObjectClass_derivedMap_congr e U x).symm.trans
      ((quotientObjectClass_derivedMap_comp hAssign φ (L.map s) U x).trans
        (quotientObjectClass_derivedMap_of_chain hAssign s U
          (((maps φ).toStrongTrans.app ⟨op U⟩).toFunctor.obj x))))
  have h₂ := congrArg ((γ M).hom.app (op U)) h₁
  rw [hc, hc] at h₂
  refine h₂.symm.trans ?_
  rw [← e, H.map_comp]
  rfl

end HodgeAtoms.Stack
