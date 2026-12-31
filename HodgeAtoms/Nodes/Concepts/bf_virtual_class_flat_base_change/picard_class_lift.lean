module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.derived
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.diagram_value
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_examples_public.trivialQuotientObject_exists
import Mathlib.CategoryTheory.Sites.EpiMono

public section

universe w v u t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The map from the cokernel of the truncated arrow of a complex to the first homology of an object represented by the
complex is an isomorphism. -/
theorem isIso_truncationCokernelMap {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]
    [HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    (K : @CochainComplex A _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (Abelian.toPreadditive (C := A))) ℤ _ _)
    {P : DerivedCategory A} (m : DerivedCategory.Q.obj K ≅ P) : IsIso (truncationCokernelMap K m) := by
  rw [truncationCokernelMap_eq]
  infer_instance

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Every section of a sheaf isomorphic to the cokernel of an arrow is locally the value of an object of the
quotient stack of the arrow. -/
theorem exists_local_diagramValue {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (hP : Pic = (PicardStackDiagram.ofArrow J a).diagram)
    {F : Sheaf J AddCommGrpCat.{w}} (γ : cokernel a.hom ⟶ F) [IsIso γ] (U : C) (s : F.obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), S g → ∃ x : Pic.obj ⟨op V⟩, diagramValue hP γ V x = F.obj.map g.op s := by
  subst hP
  let s' := (inv γ).hom.app (op U) s
  have hs : γ.hom.app (op U) s' = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f => f.hom) (IsIso.inv_hom_id γ)) (op U)) s
  have : Sheaf.IsLocallySurjective (cokernel.π a.hom) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := cokernel.π a.hom)).mpr inferInstance
  refine ⟨_, Presheaf.imageSieve_mem J (cokernel.π a.hom).hom s', fun V g hg => ?_⟩
  obtain ⟨b, hb⟩ := hg
  obtain ⟨x, e, he⟩ := trivialQuotientObject_exists J a.left a.right a.hom V b
  refine ⟨x, ((diagramValue_rfl γ V x).trans (quotientObjectValue_eq γ V x)).trans ?_⟩
  rw [quotientObjectClass_of_trivialization V x b ⟨e, he⟩]
  refine (congrArg (γ.hom.app (op V)) hb).trans ?_
  refine (ConcreteCategory.congr_hom (γ.hom.naturality g.op) s').trans ?_
  exact congrArg (F.obj.map g.op) hs

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]

/-- Every section of the first homology of an object of the derived category is locally the class of a point of
its Picard stack. -/
theorem exists_local_picardPointClass (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf P Pic) (U : C)
    (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), S g → ∃ x : Pic.obj ⟨op V⟩,
      picardPointClass P h ⟨V, x⟩ =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map g.op s := by
  have hP := (isPicardStackOf_iff P Pic).1 h
  have hγ := isIso_truncationCokernelMap (A := Sheaf J AddCommGrpCat.{w}) (DerivedCategory.Q.objPreimage P)
    (DerivedCategory.Q.objObjPreimageIso P)
  have H : ∃ S ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), S g → ∃ x : Pic.obj ⟨op V⟩, derivedPicardStackClass P hP V x =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map g.op s := by
    simp only [derivedPicardStackClass_eq]
    with_reducible_and_instances exact exists_local_diagramValue hP _ U s
  refine H.imp fun S hS => ⟨hS.1, fun V g hg => (hS.2 g hg).imp fun x hx => ?_⟩
  exact (picardPointClass_eq P h ⟨V, x⟩).trans hx

end HodgeAtoms.Stack
