module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.of_slice_map_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.proper

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open Limits

/-- Two space representations of the same 2-fibre product have isomorphic projections. -/
private theorem spaceRep_iso_toBase {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R R' : SpaceRep f t) : ∃ e : R.space ≅ R'.space, e.hom ≫ R'.toBase = R.toBase := by
  let φ : R.space ⟶ R'.space :=
    { app b := TypeCat.ofHom fun x => R'.pointOf (R.objOf x)
      naturality b b' v := by
        ext x
        change R'.pointOf (R.objOf (R.space.map v x)) = R'.space.map v (R'.pointOf (R.objOf x))
        rw [← R'.pointOf_restrict]
        exact (R'.pointOf_eq_iff).2
          ⟨((R.naturality v).app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩))⟩ }
  let ψ : R'.space ⟶ R.space :=
    { app b := TypeCat.ofHom fun x => R.pointOf (R'.objOf x)
      naturality b b' v := by
        ext x
        change R.pointOf (R'.objOf (R'.space.map v x)) = R.space.map v (R.pointOf (R'.objOf x))
        rw [← R.pointOf_restrict]
        exact (R.pointOf_eq_iff).2
          ⟨((R'.naturality v).app (show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨x⟩⟩))⟩ }
  have key : ∀ (R₁ R₂ : SpaceRep f t) (b : Scheme.{u}ᵒᵖ) (x : R₁.space.obj b),
      Nonempty (R₂.objOf (R₂.pointOf (R₁.objOf x)) ≅ R₁.objOf x) :=
    fun R₁ R₂ b x => R₂.objOf_pointOf_iso (R₁.objOf x)
  refine ⟨{ hom := φ, inv := ψ, hom_inv_id := ?_, inv_hom_id := ?_ }, ?_⟩
  · ext b x
    change R.pointOf (R'.objOf (R'.pointOf (R.objOf x))) = x
    obtain ⟨e⟩ := key R R' b x
    rw [(R.pointOf_eq_iff).2 ⟨e⟩, R.pointOf_objOf]
  · ext b x
    change R'.pointOf (R.objOf (R.pointOf (R'.objOf x))) = x
    obtain ⟨e⟩ := key R' R b x
    rw [(R'.pointOf_eq_iff).2 ⟨e⟩, R'.pointOf_objOf]
  · ext b x
    change R'.toBase.app b (R'.pointOf (R.objOf x)) = R.toBase.app b x
    rw [R'.toBase_app, R.toBase_app]
    obtain ⟨e⟩ := key R R' b x
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd



/-- Representability with two presheaf properties gives representability with both. -/
private theorem isRepresentableWith_presheaf_and {P Q : MorphismProperty Scheme.{u}}
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    (hP : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf P q) f)
    (hQ : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf Q q) f) :
    IsRepresentableWith (fun _ _ q =>
      MorphismProperty.presheaf (fun _ _ g => P g ∧ Q g) q) f := by
  refine ⟨hP.1, hP.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hP.2.2 T t
  obtain ⟨R', hR'⟩ := hQ.2.2 T t
  obtain ⟨e, he⟩ := spaceRep_iso_toBase R' R
  have hQR : MorphismProperty.presheaf Q R.toBase := by
    have : R.toBase = e.inv ≫ R'.toBase := by rw [← he, Iso.inv_hom_id_assoc]
    rw [this]
    exact (MorphismProperty.RespectsIso.precomp _ e.inv R'.toBase) hR'
  exact ⟨R, hR.1, fun a b g fst snd h => ⟨hR.2 g fst snd h, hQR.2 g fst snd h⟩⟩

private theorem spaceRep_toBase_injective {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    (hfull : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.Full) (b : Scheme.{u}ᵒᵖ) :
    Function.Injective (R.toBase.app b) := by
  have hom : ∀ x y : R.space.obj b, R.toBase.app b x = R.toBase.app b y →
      Nonempty (R.objOf x ⟶ R.objOf y) := by
    intro x y hxy
    rw [R.toBase_app, R.toBase_app] at hxy
    have hs : (R.objOf x).snd = (R.objOf y).snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective hxy
    let s : (R.objOf x).snd ⟶ (R.objOf y).snd := eqToHom hs
    let φ := (f.app ⟨b⟩).toFunctor.preimage
      ((R.objOf x).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map s ≫ (R.objOf y).iso.inv)
    exact ⟨⟨φ, s, by simp [φ]⟩⟩
  intro x y hxy
  obtain ⟨p⟩ := hom x y hxy
  obtain ⟨q⟩ := hom y x hxy.symm
  have := R.subsingleton_hom b
  have e : R.objOf x ≅ R.objOf y :=
    ⟨p, q, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [← R.pointOf_objOf x, ← R.pointOf_objOf y]
  exact (R.pointOf_eq_iff).2 ⟨e⟩


/-- Full fibre functors, flat finitely presented projections and proper projections give
projections which are open and closed immersions. -/
private theorem isRepresentableWith_openClosed_of_full {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} (hfull : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.Full)
    (hFP : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => Flat g ∧ LocallyOfFinitePresentation g) q) f)
    (hPr : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsProper q) f) :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => IsOpenImmersion g ∧ IsClosedImmersion g) q) f := by
  have hA := isRepresentableWith_presheaf_and hFP hPr
  refine ⟨hA.1, hA.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hA.2.2 T t
  have hmono : Mono R.toBase := by
    have : ∀ b, Mono (R.toBase.app b) := fun b =>
      (mono_iff_injective _).2 (spaceRep_toBase_injective R hfull b)
    exact NatTrans.mono_of_mono_app _
  refine ⟨R, hR.1, fun a b g fst snd h => ?_⟩
  obtain ⟨⟨hfl, hlfp⟩, hpr⟩ := hR.2 g fst snd h
  have : Mono (yoneda.map snd) := h.mono_snd_of_mono
  have : Mono snd := yoneda.mono_of_mono_map this
  exact ⟨IsOpenImmersion.of_flat_of_mono snd,
    (IsClosedImmersion.iff_isProper_and_mono snd).2 ⟨hpr, inferInstance⟩⟩

/-- Full fibre functors and flat finitely presented projections give projections which are
open immersions. -/
theorem isRepresentableWith_openImmersion_of_full {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} (hfull : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.Full)
    (hFP : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => Flat g ∧ LocallyOfFinitePresentation g) q) f) :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => IsOpenImmersion g) q) f := by
  refine ⟨hFP.1, hFP.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hFP.2.2 T t
  have hmono : Mono R.toBase := by
    have : ∀ b, Mono (R.toBase.app b) := fun b =>
      (mono_iff_injective _).2 (spaceRep_toBase_injective R hfull b)
    exact NatTrans.mono_of_mono_app _
  refine ⟨R, hR.1, fun a b g fst snd h => ?_⟩
  obtain ⟨hfl, hlfp⟩ := hR.2 g fst snd h
  have : Mono (yoneda.map snd) := h.mono_snd_of_mono
  have : Mono snd := yoneda.mono_of_mono_map this
  exact IsOpenImmersion.of_flat_of_mono snd

end HodgeAtoms.Stack

namespace HodgeAtoms

/-- Refining a split torus reparametrization gives an open and closed immersion of stages. -/
@[blueprint "torus_fixed_refinement_open_closed"]
theorem torusFixedRefinement_openClosed
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    let F := D.diagram.obj ⟨i⟩
    let G := D.diagram.obj ⟨j⟩
    let r := Classical.choose (Stack.StackOver.ofSlice_map_exists
      F.property.1 G.property.1 F.property.2 G.property.2
      (D.diagram.map ⟨a⟩).hom)
    Stack.IsRepresentableWith (fun _ _ q =>
      MorphismProperty.presheaf (fun _ _ f =>
        AlgebraicGeometry.IsOpenImmersion f ∧ AlgebraicGeometry.IsClosedImmersion f) q) r.left := by
  intro F G r
  obtain ⟨e, he⟩ := Classical.choose_spec (Stack.StackOver.ofSlice_map_exists
    F.property.1 G.property.1 F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom)
  exact Stack.isRepresentableWith_openClosed_of_full
    (fun b => Stack.StackOver.ofSlice_map_full _ _ _ _ _
      (torusFixedRefinement_sliceFull X A D a) r e he b)
    (torusFixedRefinement_flatFp X A hDM hQS hLfp D a)
    (torusFixedRefinement_proper X A hDM hQS hSep hLfp D a)

end HodgeAtoms
