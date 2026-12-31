module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_pure_comparison
public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification

/-!
# Restriction squares over a slice

The two ways of restricting along pure restrictions over a slice of the site are the same
functor, so a restriction square over a slice is an isomorphism of two composites.
-/

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

universe u v w u' v'

private theorem comp_eq_id_of_units {K : Type*} [Category* K] {a : K} {f g : a ⟶ a}
    (hf : f = 𝟙 a) (hg : g = 𝟙 a) : f ≫ g = 𝟙 a := by
  rw [hf, hg, Category.comp_id]

private theorem comp_eq_comp_of_units {K : Type*} [Category* K] {a : K} {f g f' g' : a ⟶ a}
    (hf : f = 𝟙 a) (hg : g = 𝟙 a) (hf' : f' = 𝟙 a) (hg' : g' = 𝟙 a) : f ≫ g = f' ≫ g' := by
  rw [hf, hg, hf', hg']

/-- Restricting along the composite and then comparing the two iterated restrictions is, up to an
identity modification, restricting along the same composite written the other way. -/
@[blueprint "slice_pure_comparison_composite"]
theorem reindexCompComparison_comp_slicePure {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{w}) (U : C)
    (P : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids O.obj)))
    (hP : P.Transition) :
    PicardStackMorphism.IsIsomorphic
      ((reindexCompComparison (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
          (P := P) (hP := hP)).comp (slicePureComparison O U P hP))
      (reindexCompComparison (multiplicativeScalarRestrictionSection O.obj).toFunctor
        (Over.forget U).op (P := P) (hP := hP)) := by
  refine ⟨{ app := fun X => (Bicategory.leftUnitor (𝟙 _)).hom, naturality := fun {X Y} f => ?_ },
    fun X => ?_, fun X => ?_⟩
  · apply Cat.Hom₂.ext
    ext z
    refine comp_eq_comp_of_units ?_ ?_ ((Pseudofunctor.StrongTrans.comp_naturality_hom_app (reindexCompComparison
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
          (P := P) (hP := hP)).toStrongTrans (slicePureTransformation O U P) f z).trans
        (comp_eq_id_of_units ?_ ?_)) ?_
    · rfl
    · exact Category.comp_id (𝟙 _)
    · exact Category.comp_id (𝟙 _)
    · exact Category.comp_id (𝟙 _)
    · exact CategoryTheory.Functor.map_id ((P.reindex ((Over.forget U).op ⋙
        (multiplicativeScalarRestrictionSection O.obj).toFunctor)).diagram.map f).toFunctor _
  · exact Iso.isIso_hom (Bicategory.leftUnitor (𝟙 ((P.reindex ((Over.forget U).op ⋙
      (multiplicativeScalarRestrictionSection O.obj).toFunctor)).diagram.obj X)))
  · letI := (P.reindex ((Over.forget U).op ⋙
      (multiplicativeScalarRestrictionSection O.obj).toFunctor)).monoidal X
    letI := (P.reindex ((Over.forget U).op ⋙
      (multiplicativeScalarRestrictionSection O.obj).toFunctor)).symmetric X
    exact (inferInstance : NatTrans.IsMonoidal
      (𝟭 ((P.reindex ((Over.forget U).op ⋙
        (multiplicativeScalarRestrictionSection O.obj).toFunctor)).diagram.obj X)).leftUnitor.hom)

/-- A square of comparisons over a slice is a restriction square when its two composites are
isomorphic. -/
@[blueprint "slice_restriction_square"]
theorem isRestrictionSquare_slice {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Sheaf J RingCat.{w}} {U : C}
    {P : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids O.obj))}
    {P' : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids (O.over U).obj))}
    {Q : PicardStackDiagram.{_, _, u', v'} Cᵒᵖ}
    {R T : PicardStackDiagram.{_, _, u', v'} (Over U)ᵒᵖ}
    {hP : P.Transition} {hP' : P'.Transition} {hQ : Q.Transition} {hR : R.Transition}
    {hT : T.Transition}
    (a : (P.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom P'
      (reindexTransition (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) hP) hP')
    (b : (P'.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom T
      (reindexTransition (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor hP') hT)
    (c : (P.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom Q
      (reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor hP) hQ)
    (d : (Q.reindex (Over.forget U).op).Hom R (reindexTransition (Over.forget U).op hQ) hR)
    (e : R.Hom T hR hT)
    (h : PicardStackMorphism.IsIsomorphic
      ((a.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp b)
      ((slicePureComparison O U P hP).comp (((c.reindex (Over.forget U).op).comp d).comp e))) :
    IsRestrictionSquare (Over.forget U).op
      (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)
      (multiplicativeScalarRestrictionSection O.obj).toFunctor
      (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor P P' Q R T a b c d e := by
  let κ := reindexCompComparison (multiplicativeScalarRestrictionSection O.obj).toFunctor
    (Over.forget U).op (P := P) (hP := hP)
  let κ' := reindexCompComparison (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)
    (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor (P := P) (hP := hP)
  refine ⟨rfl, ((κ.comp (c.reindex (Over.forget U).op)).comp d).comp e, ?_,
    PicardStackMorphism.IsIsomorphic.refl _⟩
  have h₁ := (PicardStackMorphism.IsIsomorphic.refl κ').comp h
  have h₂ := (PicardStackMorphism.comp_assoc_isIsomorphic κ'
    (a.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor) b).trans h₁
  have h₃ := (PicardStackMorphism.comp_assoc_isIsomorphic κ'
    (slicePureComparison O U P hP) (((c.reindex (Over.forget U).op).comp d).comp e)).symm
  have h₄ := (reindexCompComparison_comp_slicePure O U P hP).comp
    (PicardStackMorphism.IsIsomorphic.refl (((c.reindex (Over.forget U).op).comp d).comp e))
  have h₅ := (PicardStackMorphism.comp_assoc_isIsomorphic κ
    ((c.reindex (Over.forget U).op).comp d) e).symm.trans
      ((PicardStackMorphism.comp_assoc_isIsomorphic κ (c.reindex (Over.forget U).op) d).symm.comp
        (PicardStackMorphism.IsIsomorphic.refl e))
  exact (PicardStackMorphism.comp_id_isIsomorphic _).trans
    (h₂.trans (h₃.trans (h₄.trans h₅)))

end HodgeAtoms.Stack.PicardStackDiagram
