module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_forget
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
set_option quotPrecheck false
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Evaluation along the identity retains the original labelled map on the slice. -/
theorem bigJFixed_survivor_restrict {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (Y : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let D := (Over.forget S).op.toPseudofunctor
    ∀ (h : (∀ U : (Over S)ᵒᵖ, IsGroupoid ((D.comp Z).obj ⟨U⟩)) ∧
          (D.comp Z).IsStack (Scheme.fppfTopology.over S))
      (c : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) (D.comp Z)).action),
    let R := B.restrictGroup (yonedaGrp.map (𝟙 T))
    let P := stackActionQuotientSlicePresentation T Y R
    ∀ (d : P.1 ⟶ D.comp Z) (_ : IsTorsorQuotientCoconeEvaluation (𝟙 T) Y ⟨_,h⟩ B c d),
    ∃ l : Y.val ⟶ D.comp Z,
      l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft c ∧
      Nonempty ((stackActionQuotient_unit_marked_exists T Y R).choose ≫ d ≅ l) := by
  intro D h c R P d hd
  have aux (C : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val) (hC : C = B)
      (f : (stackActionQuotientSlicePresentation T Y C).1 ⟶ D.comp Z) (hf : d ≍ f) :
      ∃ l : Y.val ⟶ D.comp Z,
        l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft c ∧
        Nonempty ((stackActionQuotient_unit_marked_exists T Y C).choose ≫ f ≅ l) := by
    subst C
    exact bigJFixed_survivor_slice T ⟨_,h⟩ c f
      ((IsTorsorQuotientCoconeEvaluationId.iff_evaluation T hf).mpr hd)
  exact aux R (B.restrictGroup_yonedaGrp_id T) d HEq.rfl

/-- The atlas on the underlying stacks is the extension of the unit section. -/
theorem bigJFixed_survivor_extension {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (Y : FppfSliceStack S) (R : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val) :
    let P := stackActionQuotientSlicePresentation T Y R
    let f := (stackActionQuotient_unit_marked_exists T Y R).choose
    let a : sliceExtension Y.val ⟶ sliceExtension P.1 := (stackActionQuotientAtlasMap T Y R).left
    Nonempty (a ≅ sliceExtensionMap f) := by
  intro P f a
  have hP := stackActionQuotient_isStack T Y R _ _ P.2.property
  obtain ⟨ha⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists Y.property.1 hP.1 Y.property.2 hP.2 f
  exact ⟨ha.symm ≪≫ eqToIso (StackOver.ofSliceMap_left Y.property.1 hP.1 Y.property.2 hP.2 f)⟩

/-- The atlas comparison identifies the composite of the atlas and
the absolute classifier with the given restriction on the slice. -/
theorem bigJFixed_survivor_unit {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}} :
    let D := (Over.forget S).op.toPseudofunctor
    ∀ {j : F ⟶ D.comp (sliceExtension F)} (_ : IsSliceInclusion.{1,0,0,1} F j)
      {k : G ⟶ D.comp (sliceExtension G)} (_ : IsSliceInclusion.{1,0,0,1} G k)
      (f : F ⟶ G) (a : sliceExtension F ⟶ sliceExtension G)
      (_ : a ≅ sliceExtensionMap f) (b : sliceExtension G ⟶ Z)
      (d : G ⟶ D.comp Z) (_ : k ≫ D.whiskerLeft b ≅ d)
      (l : F ⟶ D.comp Z) (_ : f ≫ d ≅ l),
      Nonempty (j ≫ D.whiskerLeft (a ≫ b) ≅ l) := by
  intro D j hj k hk f a i b d e l il
  obtain ⟨ib⟩ := bigJFixed_label_slice hj hk f b d e
  let post {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}} {q r : U ⟶ Z}
      (t : q ≅ r) : D.whiskerLeft q ≅ D.whiskerLeft r :=
    { hom := Pseudofunctor.whiskerLeft₂ D t.hom
      inv := Pseudofunctor.whiskerLeft₂ D t.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, t.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, t.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  exact ⟨Bicategory.whiskerLeftIso j (post (Bicategory.whiskerRightIso i b)) ≪≫ ib ≪≫ il⟩

/-- The ordinary pullback of a descended marked line is represented by
a classifier extending the original labelled map at the identity. -/
theorem bigJFixed_survivor_classifier {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (n : ℕ) (i : Fin n)
    (c : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)).action) :
    let R := B.restrictGroup (yonedaGrp.map (𝟙 T))
    let Q := stackActionQuotient T Y R
    ∀ (L : StackFiniteLocallyFreeModule Q.X),
    (∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
        (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
        (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨U⟩)) ∧
          (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
        (d : (stackActionQuotientSlicePresentation T Y R).1 ⟶ prestableCurveStack n S)
        (j : (stackActionQuotientSlicePresentation T Y R).1 ⟶
          (Over.forget S).op.toPseudofunctor.comp Q.X.toSchPseudofunctor)
        (b : Q.X.toSchPseudofunctor ⟶ markedCurveStack n)
        (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
        IsTorsorQuotientCoconeEvaluation (𝟙 T) Y ⟨_,hB⟩ B c d ∧
        IsSliceInclusion.{1,0,0,1} (stackActionQuotientSlicePresentation T Y R).1 j ∧
        Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) ∧
        IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q.X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) b N).carrier)) →
    let U := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let a := (stackActionQuotientAtlasMap T Y R).left
    let D := (Over.forget S).op.toPseudofunctor
    ∀ {j : Y.val ⟶ D.comp (sliceExtension Y.val)} (_ : IsSliceInclusion.{1,0,0,1} Y.val j),
    ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids))
      (g : sliceExtension Y.val ⟶ markedCurveStack n)
      (l : Y.val ⟶ prestableCurveStack n S),
      IsPrestableMarkedCotangentRepresentation i hG hS N ∧
      Nonempty ((stackFiniteLocallyFree_pullback a L).carrier ≅
        (stackFiniteLocallyFree_pullback (Z := U.X) (Y := ⟨markedCurveStack n,hG,hS⟩) g N).carrier) ∧
      l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft c ∧
      Nonempty (j ≫ D.whiskerLeft g ≅ l) := by
  intro R Q L hL U a D j hj
  refine hL.elim fun hG h => h.elim fun hS h => h.elim fun hB h => h.elim fun d h =>
    h.elim fun k h => h.elim fun b h => h.elim fun N h => ?_
  let Z : StackInGroupoids := ⟨markedCurveStack n,hG,hS⟩
  let P := stackActionQuotientSlicePresentation T Y R
  let a' : sliceExtension Y.val ⟶ sliceExtension P.1 := a
  let b' : sliceExtension P.1 ⟶ markedCurveStack n := b
  obtain ⟨l,hl,⟨il⟩⟩ := bigJFixed_survivor_restrict T Y B (markedCurveStack n) hB c d h.1
  refine ⟨hG,hS,N,a' ≫ b',l,h.2.2.2.1,?_,hl,?_⟩
  · let pb := stackFiniteLocallyFree_pullbackCarrierIso (W := U.X) (Z := Q.X) a h.2.2.2.2.some
    exact ⟨pb ≪≫ stackFiniteLocallyFree_pullbackCompIso (W := U.X) (Z := Q.X) (Y := Z) a b N⟩
  · have aux (f : Y.val ⟶ P.1) (hf : f ≫ d ≅ l) (hi : Nonempty (a' ≅ sliceExtensionMap f)) :
        Nonempty (j ≫ D.whiskerLeft (a' ≫ b') ≅ l) :=
      @bigJFixed_survivor_unit S Y.val P.1 (markedCurveStack n) j hj k h.2.1
        f a' hi.some b' d h.2.2.1.some l hf
    exact aux _ il (bigJFixed_survivor_extension T Y (B.restrictGroup (yonedaGrp.map (𝟙 T))))

end HodgeAtoms.Stack
