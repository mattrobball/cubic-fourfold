module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_section_stack_map
public import HodgeAtoms.Nodes.Concepts.coherent_action_unit_labelled_diagram
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_functor
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map

public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_unit
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation actionQuotientUnderlyingTestMarking
  pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

/-- An isomorphism after a fully faithful comparison of total categories
already identifies the two maps of stacks on schemes. -/
theorem strongTransIso_of_faithful_total
    {C D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1}}
    {E : Type*} [Category* E] (U : D.CoGrothendieck ⥤ E) [U.Full] [U.Faithful]
    (l r : C ⟶ D) (k : map l ⋙ U ≅ map r ⋙ U) : Nonempty (l ≅ r) := by
  let ff := (Functor.FullyFaithful.ofFullyFaithful U).whiskeringRight C.CoGrothendieck
  let τ : map l ≅ map r := ff.preimageIso k
  have hτ : ∀ x, (τ.hom.app x).base = 𝟙 x.base :=
    forget_auto_trivial C (Functor.isoWhiskerRight τ (Pseudofunctor.CoGrothendieck.forget D))
  exact ⟨(exists_strongTransIso_of_total l r τ hτ).choose⟩

/-- To identify the composite with the actual quotient atlas it suffices
to identify the corresponding diagram under the marked quotient unit. -/
theorem stackActionQuotientAtlasIso_of_diagram {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1}}
    (p : C ⟶ (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    {N : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1}}
    (f : C ⟶ N) (r : N ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor)
    (d : C.CoGrothendieck ⥤ X.val.CoGrothendieck)
    (j : map p ⋙ sliceExtensionTotalComparison X.val ≅ d) :
    let P := stackActionQuotientSlicePresentation G X A
    let J := (stackActionQuotient_unit_marked_exists G X A).choose
    Nonempty (d ⋙ map J ⋙ P.2.val.functor ≅
      map f ⋙ map r ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor) →
    Nonempty (p ≫ (stackActionQuotientAtlasMap G X A).left ≅ f ≫ r) := by
  intro P J ⟨k⟩
  have hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  let i := (stackActionQuotientAtlasMap G X A).left
  let L := sliceExtensionTotalComparison P.1
  have hi : map i ⋙ L ≅ sliceExtensionTotalComparison X.val ⋙ map J :=
    (StackOver.ofSlice_map_exists X.property.1 hP.1 X.property.2 hP.2 J).choose_spec.choose
  have hL := sliceExtensionTotalComparison_isEquivalence P.1
  have hU := Functor.isEquivalence_trans L P.2.val.functor
  apply strongTransIso_of_faithful_total (L ⋙ P.2.val.functor)
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Pseudofunctor.CoGrothendieck.map_comp_eq]
  exact (Functor.associator (map p) (map i) (L ⋙ P.2.val.functor)) ≪≫
    Functor.isoWhiskerLeft (map p) ((Functor.associator (map i) L P.2.val.functor).symm ≪≫
      Functor.isoWhiskerRight hi P.2.val.functor ≪≫
      Functor.associator (sliceExtensionTotalComparison X.val) (map J) P.2.val.functor) ≪≫
    (Functor.associator (map p) (sliceExtensionTotalComparison X.val)
      (map J ⋙ P.2.val.functor)).symm ≪≫
    Functor.isoWhiskerRight j (map J ⋙ P.2.val.functor) ≪≫ k ≪≫
    (Functor.associator (map f) (map r) (L ⋙ P.2.val.functor)).symm

/-- The map obtained by evaluating the universal equivariant map at
a section lifts the original quotient point through the actual atlas. -/
theorem goodPairPrincipalSectionAtlasIso {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let c := map (a.toQuotient q).left
    let f : StackInGroupoids.Hom (a.principalCover q).X (a.mixed q).X := (a.principalProjection q).left
    let z := map f
    let W : _ ⥤ StackActionQuotientTotal G A := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let F := Pseudofunctor.CoGrothendieck.forget _
    let R := W ⋙ F
    let B := Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G X A).val
    let Y := z ⋙ W
    let T := (z ⋙ R) ⋙ B
    ∀ s : T ⟶ (z ⋙ R) ⋙ E,
      let e := pointedQuotientEvaluationFunctor G A X.property.1 Y s
      let d := coherentActionUnitLabelledDiagram A X.property.1 T e.val e.property.1
      let M := StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ p : StackInGroupoids.Hom (a.principalCover q).X M.X,
      (map p ⋙ sliceExtensionTotalComparison X.val ≅ d.val) →
      s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
        Nonempty ((p ≫ (stackActionQuotientAtlasMap G X A).left :
          (a.principalCover q).X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor) ≅
          f ≫ (a.toQuotient q).left) := by
  intro S G P H q c f z W F R B E χ Y T s e d M p j hs
  exact stackActionQuotientAtlasIso_of_diagram G X A p f (a.toQuotient q).left d.val j
    (pointedQuotientSectionUnitIso a X A s hs)

end HodgeAtoms.Stack
