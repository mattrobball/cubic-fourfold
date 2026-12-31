module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_loop
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
variable {S : Scheme.{0}} (H : Grp (Over S)) [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (X : FppfSliceStack S)
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "P" => stackActionQuotientSlicePresentation H X A
local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- Express the fixed quotient projection as the absolute extension of
an identity-cocone descent on the unrestricted presentation. -/
theorem bigJFixed_label_projection {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc) :
    ∃ d : (P).1 ⟶ X.val, IsTorsorQuotientCoconeEvaluationId H X X A (𝟙 _) d ∧
      (trivialActionQuotientProjection H X desc hd).left = sliceExtensionMap d := by
  let B := (A).restrictGroup (yonedaGrp.map (𝟙 H))
  let R := stackActionQuotientSlicePresentation H X B
  let h := stackActionQuotient_isStack H X B R.1 R.2.val R.2.property
  have aux (C : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val) (hc : B = C) :
      let T := fun C => StackOver.Hom (stackActionQuotient H X C)
        (StackOver.ofSlice X.val X.property.1 X.property.2)
      ∃ d : (stackActionQuotientSlicePresentation H X C).1 ⟶ X.val, HEq desc d ∧
        ((congrArg T hc).mp (StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 desc)).left =
          sliceExtensionMap d := by
    subst C
    exact ⟨desc,HEq.rfl,StackOver.ofSliceMap_left _ _ _ _ desc⟩
  obtain ⟨d,he,hp⟩ := aux A (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 H)) X.val)
  exact ⟨d,(IsTorsorQuotientCoconeEvaluationId.iff_evaluation H (X := X) (Z := X)
    («A» := A) (c := 𝟙 _) he).mpr hd,hp⟩

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- Move an isomorphism of descended maps through a labelled cocone. -/
theorem bigJFixed_label_descend {Y Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (r : (A).action ⟶ (π).comp Y) {p q : Y ⟶ Z} (e : p ≅ q) :
    Nonempty (r ≫ (π).whiskerLeft p ≅ r ≫ (π).whiskerLeft q) := by
  refine ⟨Bicategory.whiskerLeftIso r (Pseudofunctor.StrongTrans.isoMk
    (fun a => Pseudofunctor.StrongTrans.isoApp e ((π).obj a)) ?_)⟩
  intro a b f
  simp only [Pseudofunctor.StrongTrans.isoApp_hom,Pseudofunctor.whiskerLeft_naturality]
  exact e.hom.as.naturality ((π).map f)

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- A map whose composite cocone forgets labels up to isomorphism
kills the associated loops. -/
theorem bigJFixed_label_identity {Y Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (p : (A).action ⟶ (π).comp ((D).comp Y)) (b : Y ⟶ Z)
    (j : X.val ⟶ (D).comp Z)
    (w : p ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ (π).whiskerLeft j)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) :
    (M b).map (bigJFixed_label_loop U x g p) = 𝟙 _ := by
  obtain ⟨m,_,hm⟩ := bigJFixed_label_iso U x w
  rw [bigJFixed_label_map]
  apply (cancel_mono m.hom).mp
  rw [hm g,bigJFixed_label_forget,Category.comp_id]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical cocone of the fixed quotient, every torus label
projects to the identity of the underlying fixed object. -/
theorem bigJFixed_label_vertical {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc)
    (r : (A).action ⟶ (π).comp (P).1)
    (hr : IsTorsorQuotientCoconeEvaluationId H X
      ⟨(P).1,stackActionQuotient_isStack H X A _ _ (P).2.property⟩ A r (𝟙 _))
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j) (U : Over S) (x : X.val.obj ⟨op U⟩)
    (g : U ⟶ H.X) :
    (M (trivialActionQuotientProjection H X desc hd).left).map
      (bigJFixed_label_loop U x g (r ≫ (π).whiskerLeft j)) = 𝟙 _ := by
  obtain ⟨d,hd',hp⟩ := bigJFixed_label_projection H X hd
  obtain ⟨i,hi⟩ := exists_isSliceInclusion X.val
  obtain ⟨e⟩ := sliceInclusion_mapIso d hj hi
  obtain ⟨l⟩ := bigJFixed_label_descend H X r e
  obtain ⟨t⟩ := quotientEvaluation_coconeIso H r hr X (𝟙 _) d hd'
  let b := (D).whiskerLeft (sliceExtensionMap d)
  let w := (α_ r ((π).whiskerLeft j) ((π).whiskerLeft b)) ≪≫
    Bicategory.whiskerLeftIso r ((π).whiskerLeftComp j b).symm ≪≫ l ≪≫
    Bicategory.whiskerLeftIso r ((π).whiskerLeftComp d i) ≪≫
    (α_ r ((π).whiskerLeft d) ((π).whiskerLeft i)).symm ≪≫
    Bicategory.whiskerRightIso t ((π).whiskerLeft i) ≪≫ λ_ _
  rw [hp]
  exact bigJFixed_label_identity H X _ (sliceExtensionMap d) i w U x g

set_option backward.isDefEq.respectTransparency false in
/-- Triviality for loops in the kernel of the projection implies triviality
for every label on any isomorphic presentation of the composite cocone. -/
theorem bigJFixed_label_zero {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc)
    (r : (A).action ⟶ (π).comp (P).1)
    (hr : IsTorsorQuotientCoconeEvaluationId H X
      ⟨(P).1,stackActionQuotient_isStack H X A _ _ (P).2.property⟩ A r (𝟙 _))
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j)
    {Y : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule Y)
    (b : (stackActionQuotient H X A).X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (q : (A).action ⟶ (π).comp ((D).comp Y.toSchPseudofunctor))
    (w : (r ≫ (π).whiskerLeft j) ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ q)
    (h : ∀ (z : (stackActionQuotient H X A).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z), a.base = 𝟙 z.base →
        (M (trivialActionQuotientProjection H X desc hd).left).map a = 𝟙 _ →
          ∀ s, L.carrier.val.map ((M b).map a).op s = s)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) :
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g q).op s = s := by
  obtain ⟨m,_,hm⟩ := bigJFixed_label_iso U x w
  have ht := h _ (bigJFixed_label_loop U x g (r ≫ (π).whiskerLeft j)) (bigJFixed_label_base U x g (r ≫ (π).whiskerLeft j)) (bigJFixed_label_vertical H X hd r hr hj U x g)
  rw [bigJFixed_label_map] at ht
  exact bigJFixed_label_transport L m _ _ (hm g) ht

end HodgeAtoms
