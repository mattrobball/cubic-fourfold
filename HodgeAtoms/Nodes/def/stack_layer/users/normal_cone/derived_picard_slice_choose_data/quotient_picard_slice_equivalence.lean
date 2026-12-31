module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- The quasi-inverse of a braided monoidal equivalence is braided monoidal,
with the monoidal structure induced by `Equivalence.inverseMonoidal`. -/
@[instance_reducible]
private noncomputable def braidedInvOfBraided {C' : Type*} [Category* C']
    [MonoidalCategory C'] [BraidedCategory C'] {D' : Type*} [Category* D']
    [MonoidalCategory D'] [BraidedCategory D'] {F' : C' ⥤ D'} [F'.IsEquivalence]
    [F'.Braided] : F'.inv.Braided := by
  haveI : F'.asEquivalence.functor.Braided := by
    rw [Functor.asEquivalence_functor]; infer_instance
  letI := F'.asEquivalence.inverseMonoidal
  haveI : F'.asEquivalence.IsMonoidal := inferInstance
  have hμ : ∀ A B : D', F'.asEquivalence.functor.map
        (Functor.LaxMonoidal.μ F'.asEquivalence.inverse A B) ≫
      F'.asEquivalence.counitIso.hom.app (A ⊗ B) =
    Functor.OplaxMonoidal.δ F'.asEquivalence.functor
        (F'.asEquivalence.inverse.obj A) (F'.asEquivalence.inverse.obj B) ≫
      (F'.asEquivalence.counitIso.hom.app A ⊗ₘ F'.asEquivalence.counitIso.hom.app B) :=
    fun A B => F'.asEquivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor A B
  have hbraid : ∀ A B : C', Functor.OplaxMonoidal.δ F'.asEquivalence.functor A B ≫
        ((β_ (F'.asEquivalence.functor.obj A) (F'.asEquivalence.functor.obj B)).hom) =
      F'.asEquivalence.functor.map (β_ A B).hom ≫
        Functor.OplaxMonoidal.δ F'.asEquivalence.functor B A := by
    intro A B
    have h := F'.asEquivalence.functor.map_braiding A B
    have hμδ : Functor.LaxMonoidal.μ F'.asEquivalence.functor B A ≫
        Functor.OplaxMonoidal.δ F'.asEquivalence.functor B A =
      𝟙 (F'.asEquivalence.functor.obj B ⊗ F'.asEquivalence.functor.obj A) :=
      Functor.Monoidal.μ_δ _ _ _
    calc Functor.OplaxMonoidal.δ F'.asEquivalence.functor A B ≫
            ((β_ (F'.asEquivalence.functor.obj A) (F'.asEquivalence.functor.obj B)).hom) =
          ((Functor.OplaxMonoidal.δ F'.asEquivalence.functor A B ≫
            (β_ (F'.asEquivalence.functor.obj A) (F'.asEquivalence.functor.obj B)).hom) ≫
              Functor.LaxMonoidal.μ F'.asEquivalence.functor B A) ≫
            Functor.OplaxMonoidal.δ F'.asEquivalence.functor B A := by
          rw [Category.assoc, hμδ, Category.comp_id]
        _ = F'.asEquivalence.functor.map (β_ A B).hom ≫
            Functor.OplaxMonoidal.δ F'.asEquivalence.functor B A := by
          have h' : (Functor.OplaxMonoidal.δ F'.asEquivalence.functor A B ≫
                (β_ (F'.asEquivalence.functor.obj A) (F'.asEquivalence.functor.obj B)).hom) ≫
              Functor.LaxMonoidal.μ F'.asEquivalence.functor B A =
            F'.asEquivalence.functor.map (β_ A B).hom := by
            rw [Category.assoc]; exact h.symm
          exact congrArg (· ≫ Functor.OplaxMonoidal.δ F'.asEquivalence.functor B A) h'
  refine { toMonoidal := F'.asEquivalence.inverseMonoidal, braided := fun X Y => ?_ }
  apply F'.asEquivalence.functor.map_injective
  apply (cancel_mono (F'.asEquivalence.counitIso.hom.app (Y ⊗ X))).mp
  simp only [Functor.map_comp, Functor.asEquivalence_functor]
  have hnat := F'.asEquivalence.counitIso.hom.naturality ((β_ X Y).hom)
  simp only [Functor.comp_map, Functor.asEquivalence_functor, Functor.asEquivalence_inverse,
    Functor.id_map] at hnat
  rw [Category.assoc, Category.assoc, hnat]
  simp only [Functor.asEquivalence_functor, Functor.asEquivalence_inverse] at hμ
  rw [← Category.assoc, hμ X Y, Category.assoc]
  have hb := BraidedCategory.braiding_naturality_assoc
    (F'.asEquivalence.counitIso.hom.app X) (F'.asEquivalence.counitIso.hom.app Y) (𝟙 _)
  simp only [Functor.id_obj, Category.comp_id, Functor.comp_obj,
    Functor.asEquivalence_functor, Functor.asEquivalence_inverse] at hb
  simp only [Functor.asEquivalence_functor] at *
  rw [hb, ← Category.assoc, hbraid, Category.assoc, ← hμ Y X]

/-- Each additive slice restriction morphism of quotient Picard diagrams is an
equivalence: its inverse is the backward transport along the iterated slice
equivalence, and the two composites are invertible modifications of the
identity. -/
@[blueprint "quotient_picard_slice_equivalence"]
theorem quotientPicard_sliceEquivalence
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)))
    (hη : ∀ d, (η d).toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U) :
    ∀ d, PicardStackDiagram.IsEquivalence (η d) := by
  intro d
  refine PicardStackDiagram.isEquivalence_of_app_isEquivalence (η d) (fun X => ?_)
  rw [hη d]
  exact abelianQuotientStackSliceRestriction_app_isEquivalence J d.left d.right d.hom U
    X.as.unop

end HodgeAtoms.Stack
