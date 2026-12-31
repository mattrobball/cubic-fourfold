module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists
public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_colimit.equivalence

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The reparametrization diagram, its pointwise bicolimit and stackification, and
the morphism induced by the forgetful cocone. -/
@[blueprint "Concepts.5acaf1165906981cb1c4d238"]
structure ReparametrizedHomotopyFixedData [IsFiltered (TorusReparametrizations T)]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) where
  stages : TorusFixedDiagram X A
  colimit : PointwiseStackBicolimit (Scheme.fppfTopology.over S) stages.diagram
  toOriginal : colimit.stackification.stack ⟶ X
  compatible : ∃ e : ∀ i, colimit.cocone.leg i ≫ toOriginal ≅ stages.forget.leg i,
    ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
      (colimit.cocone.compare a).hom ▷ toOriginal ≫ (e i).hom =
        (α_ (stages.diagram.map ⟨a⟩) (colimit.cocone.leg j) toOriginal).hom ≫
          stages.diagram.map ⟨a⟩ ◁ (e j).hom ≫ (stages.forget.compare a).hom

/-- The homotopy fixed stack at a reparametrization, viewed as a stack over the base. -/
def TorusFixedDiagram.stageOver {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T) : Stack.StackOver S :=
  let Y := D.diagram.obj ⟨i⟩
  Stack.StackOver.ofSlice Y.val Y.property.1 Y.property.2

/-- The bicolimit stack on the slice site, viewed as a stack over the base scheme. -/
def ReparametrizedHomotopyFixedData.stackOver [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) : Stack.StackOver S :=
  let L := R.colimit.stackification.stack
  Stack.StackOver.ofSlice L.val L.property.1 L.property.2

/-- The refinement diagram of homotopy fixed stacks and its forgetful cocone are strictly
unique. -/
theorem torusFixedDiagram_unique {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D₁ D₂ : TorusFixedDiagram X A) : D₁ = D₂ := by
  have hModEq :
      ∀ {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        {α β : F ⟶ G} (m₁ m₂ : α ⟶ β),
        (∀ U : Over S, m₁.as.app ⟨op U⟩ = m₂.as.app ⟨op U⟩) → m₁ = m₂ := by
    intro F G α β m₁ m₂ happ
    ext ⟨U⟩ x
    exact congrArg (fun t => t.toNatTrans.app x) (happ U.unop)
  rcases D₁ with
    ⟨diagram₁, fiber_eq₁, restrict₁, restrict_id₁, restrict_comp₁, refine₁, refine_naturality₁,
      refine_id₁, refine_comp₁, forget₁, forget_compare₁, evaluate₁, evaluate_naturality₁⟩
  rcases D₂ with
    ⟨diagram₂, fiber_eq₂, restrict₂, restrict_id₂, restrict_comp₂, refine₂, refine_naturality₂,
      refine_id₂, refine_comp₂, forget₂, forget_compare₂, evaluate₂, evaluate_naturality₂⟩
  have hdiag : diagram₁ = diagram₂ := by
    rcases diagram₁ with
      ⟨⟨⟨⟨dobj₁, dmap₁⟩, dmap₂₁⟩, dmap₂_id₁, _⟩, dmapId₁, dmapComp₁, _, _, _, _, _⟩
    rcases diagram₂ with
      ⟨⟨⟨⟨dobj₂, dmap₂⟩, dmap₂₂⟩, dmap₂_id₂, _⟩, dmapId₂, dmapComp₂, _, _, _, _, _⟩
    dsimp at fiber_eq₁ restrict₁ restrict_id₁ restrict_comp₁ refine₁ refine_naturality₁ refine_id₁ refine_comp₁
    dsimp at fiber_eq₂ restrict₂ restrict_id₂ restrict_comp₂ refine₂ refine_naturality₂ refine_id₂ refine_comp₂
    have hobj : dobj₁ = dobj₂ := by
      funext ⟨i⟩
      have hval : (dobj₁ ⟨i⟩).val = (dobj₂ ⟨i⟩).val := by
        generalize h1 : (dobj₁ ⟨i⟩).val = F₁
        generalize h2 : (dobj₂ ⟨i⟩).val = F₂
        have hf1 := fun U => h1 ▸ fiber_eq₁ i U
        have hf2 := fun U => h2 ▸ fiber_eq₂ i U
        have hr1 := fun {V U} (f : V ⟶ U) => h1 ▸ restrict₁ i f
        have hr2 := fun {V U} (f : V ⟶ U) => h2 ▸ restrict₂ i f
        have hri1 := fun U => h1 ▸ restrict_id₁ i U
        have hri2 := fun U => h2 ▸ restrict_id₂ i U
        have hrc1 := fun {W V U} (f : V ⟶ U) (g : W ⟶ V) => h1 ▸ restrict_comp₁ i f g
        have hrc2 := fun {W V U} (f : V ⟶ U) (g : W ⟶ V) => h2 ▸ restrict_comp₂ i f g
        rcases F₁ with
          ⟨⟨⟨⟨fobj₁, fmap₁⟩, fmap₂₁⟩, fmap₂_id₁, _⟩, fmapId₁, fmapComp₁, _, _, _, _, _⟩
        rcases F₂ with
          ⟨⟨⟨⟨fobj₂, fmap₂⟩, fmap₂₂⟩, fmap₂_id₂, _⟩, fmapId₂, fmapComp₂, _, _, _, _, _⟩
        dsimp at hf1 hf2 hr1 hr2 hri1 hri2 hrc1 hrc2
        have hfo : fobj₁ = fobj₂ := by
          funext ⟨U⟩
          cases U with | op U =>
          exact (hf1 U).trans (hf2 U).symm
        subst hfo
        have hfm : @fmap₁ = @fmap₂ := by
          funext ⟨U⟩ ⟨V⟩ ⟨f⟩
          cases U with | op U =>
          cases V with | op V =>
          cases f with | op f =>
          exact eq_of_heq ((hr1 f).trans (hr2 f).symm)
        subst hfm
        have hfm2 : @fmap₂₁ = @fmap₂₂ := by
          funext x y f g η
          rcases f with ⟨f⟩
          rcases g with ⟨g⟩
          rcases η with ⟨⟨rfl⟩⟩
          exact (fmap₂_id₁ ⟨f⟩).trans (fmap₂_id₂ ⟨f⟩).symm
        subst hfm2
        have hfmi : fmapId₁ = fmapId₂ := by
          funext ⟨U⟩
          cases U with | op U =>
          obtain ⟨e₁, he₁⟩ := hri1 U
          obtain ⟨e₂, he₂⟩ := hri2 U
          exact Iso.ext (he₁.trans he₂.symm)
        subst hfmi
        have hfmc : @fmapComp₁ = @fmapComp₂ := by
          funext ⟨U⟩ ⟨V⟩ ⟨W⟩ ⟨f⟩ ⟨g⟩
          cases U with | op U =>
          cases V with | op V =>
          cases W with | op W =>
          cases f with | op f =>
          cases g with | op g =>
          obtain ⟨e₁, he₁⟩ := hrc1 f g
          obtain ⟨e₂, he₂⟩ := hrc2 f g
          exact Iso.ext (he₁.trans he₂.symm)
        subst hfmc
        rfl
      exact Subtype.ext hval
    subst hobj
    have hmap : @dmap₁ = @dmap₂ := by
      funext ⟨i⟩ ⟨j⟩ ⟨a⟩
      apply Bicategory.InducedBicategory.Hom.ext
      generalize hm1 : (dmap₁ ⟨a⟩).hom = α₁
      generalize hm2 : (dmap₂ ⟨a⟩).hom = α₂
      have href1 := fun U => hm1 ▸ refine₁ a U
      have href2 := fun U => hm2 ▸ refine₂ a U
      have hnat1 := fun {V U} (f : V ⟶ U) => hm1 ▸ refine_naturality₁ a f
      have hnat2 := fun {V U} (f : V ⟶ U) => hm2 ▸ refine_naturality₂ a f
      rcases α₁ with ⟨app₁, nat₁, _, _, _⟩
      rcases α₂ with ⟨app₂, nat₂, _, _, _⟩
      dsimp at href1 href2 hnat1 hnat2
      have happ : app₁ = app₂ := by
        funext ⟨U⟩
        cases U with | op U =>
        exact eq_of_heq ((href1 U).trans (href2 U).symm)
      subst happ
      have hnat : @nat₁ = @nat₂ := by
        funext ⟨U⟩ ⟨V⟩ ⟨f⟩
        cases U with | op U =>
        cases V with | op V =>
        cases f with | op f =>
        obtain ⟨e₁, he₁⟩ := hnat1 f
        obtain ⟨e₂, he₂⟩ := hnat2 f
        exact Iso.ext (he₁.trans he₂.symm)
      subst hnat
      rfl
    subst hmap
    have hmap2 : @dmap₂₁ = @dmap₂₂ := by
      funext x y f g η
      rcases f with ⟨f⟩
      rcases g with ⟨g⟩
      rcases η with ⟨⟨rfl⟩⟩
      exact (dmap₂_id₁ ⟨f⟩).trans (dmap₂_id₂ ⟨f⟩).symm
    subst hmap2
    have hmapId : dmapId₁ = dmapId₂ := by
      funext ⟨i⟩
      apply Iso.ext
      apply Bicategory.InducedBicategory.Hom₂.ext
      apply hModEq
      intro U
      obtain ⟨e₁, he₁⟩ := refine_id₁ i U
      obtain ⟨e₂, he₂⟩ := refine_id₂ i U
      exact he₁.trans he₂.symm
    subst hmapId
    have hmapComp : @dmapComp₁ = @dmapComp₂ := by
      funext ⟨i⟩ ⟨j⟩ ⟨k⟩ ⟨a⟩ ⟨b⟩
      apply Iso.ext
      apply Bicategory.InducedBicategory.Hom₂.ext
      apply hModEq
      intro U
      obtain ⟨e₁, he₁⟩ := refine_comp₁ a b U
      obtain ⟨e₂, he₂⟩ := refine_comp₂ a b U
      exact he₁.trans he₂.symm
    subst hmapComp
    rfl
  subst hdiag
  have hforget : forget₁ = forget₂ := by
    rcases forget₁ with ⟨leg₁, compare₁, _, _⟩
    rcases forget₂ with ⟨leg₂, compare₂, _, _⟩
    dsimp at forget_compare₁ forget_compare₂ evaluate₁ evaluate_naturality₁ evaluate₂ evaluate_naturality₂
    have hleg : leg₁ = leg₂ := by
      funext i
      apply Bicategory.InducedBicategory.Hom.ext
      generalize hl1 : (leg₁ i).hom = β₁
      generalize hl2 : (leg₂ i).hom = β₂
      have hev1 := fun U => hl1 ▸ evaluate₁ i U
      have hev2 := fun U => hl2 ▸ evaluate₂ i U
      have hevn1 := fun {V U} (f : V ⟶ U) x => hl1 ▸ evaluate_naturality₁ i f x
      have hevn2 := fun {V U} (f : V ⟶ U) x => hl2 ▸ evaluate_naturality₂ i f x
      rcases β₁ with ⟨app₁, nat₁, _, _, _⟩
      rcases β₂ with ⟨app₂, nat₂, _, _, _⟩
      dsimp at hev1 hev2 hevn1 hevn2
      have happ : app₁ = app₂ := by
        funext ⟨U⟩
        cases U with | op U =>
        have hcomp :
            ((eqToHom (fiber_eq₁ i U).symm).toFunctor ⋙ (app₁ ⟨op U⟩).toFunctor) ⋙
              actionFiberInclusion A U =
            ((eqToHom (fiber_eq₂ i U).symm).toFunctor ⋙ (app₂ ⟨op U⟩).toFunctor) ⋙
              actionFiberInclusion A U := by
          simpa only [Functor.assoc] using (hev1 U).trans (hev2 U).symm
        have hcancel := actionFiberInclusion_cancel A U hcomp
        have hfun : (app₁ ⟨op U⟩).toFunctor = (app₂ ⟨op U⟩).toFunctor := by
          have hpre := congrArg ((eqToHom (fiber_eq₁ i U)).toFunctor ⋙ ·) hcancel
          simpa only [← Functor.assoc, ← Cat.Hom.comp_toFunctor, ← Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.id_comp] using hpre
        exact Cat.Hom.ext hfun
      subst happ
      have hnat : @nat₁ = @nat₂ := by
        funext ⟨U⟩ ⟨V⟩ ⟨f⟩
        cases U with | op U =>
        cases V with | op V =>
        cases f with | op f =>
        have hinv : (nat₁ ⟨f.op⟩).inv = (nat₂ ⟨f.op⟩).inv := by
          apply Cat.Hom₂.ext
          ext x
          exact eq_of_heq ((hevn1 f x).trans (hevn2 f x).symm)
        exact congrArg Iso.symm
          (Iso.ext (α := (nat₁ ⟨f.op⟩).symm) (β := (nat₂ ⟨f.op⟩).symm) hinv)
      subst hnat
      rfl
    subst hleg
    have hcomp : @compare₁ = @compare₂ := by
      funext i j a
      apply Iso.ext
      apply Bicategory.InducedBicategory.Hom₂.ext
      apply hModEq
      intro U
      obtain ⟨e₁, he₁⟩ := forget_compare₁ a U
      obtain ⟨e₂, he₂⟩ := forget_compare₂ a U
      exact he₁.trans he₂.symm
    subst hcomp
    rfl
  subst hforget
  rfl

/-- Any two compatible forgetful 1-morphisms from the same pointwise stack bicolimit of a
torus-fixed diagram to `X` are related by a unique cocone-compatible 2-isomorphism. -/
theorem reparametrizedHomotopyFixedData_toOriginal_unique
    [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (stages : TorusFixedDiagram X A)
    (colimit : PointwiseStackBicolimit (Scheme.fppfTopology.over S) stages.diagram)
    {f g : colimit.stackification.stack ⟶ X}
    (ef : ∀ i, colimit.cocone.leg i ≫ f ≅ stages.forget.leg i)
    (hef : ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
      (colimit.cocone.compare a).hom ▷ f ≫ (ef i).hom =
        (α_ (stages.diagram.map ⟨a⟩) (colimit.cocone.leg j) f).hom ≫
          stages.diagram.map ⟨a⟩ ◁ (ef j).hom ≫ (stages.forget.compare a).hom)
    (eg : ∀ i, colimit.cocone.leg i ≫ g ≅ stages.forget.leg i)
    (heg : ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
      (colimit.cocone.compare a).hom ▷ g ≫ (eg i).hom =
        (α_ (stages.diagram.map ⟨a⟩) (colimit.cocone.leg j) g).hom ≫
          stages.diagram.map ⟨a⟩ ◁ (eg j).hom ≫ (stages.forget.compare a).hom) :
    ∃! θ : f ≅ g, ∀ i, colimit.cocone.leg i ◁ θ.hom = (ef i).hom ≫ (eg i).inv :=
  bicolimit_iso_unique colimit.isBicolimit.2 stages.forget ef hef eg heg

/-- Any two pointwise stack bicolimit presentations of a torus-fixed diagram have canonically
equivalent bicolimit stacks (unique up to unique cocone-compatible 2-isomorphism) and
equivalent pointwise groupoids on every test scheme. -/
theorem pointwiseStackBicolimit_uniqueUpToEquivalence
    [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (stages : TorusFixedDiagram X A)
    (C₁ C₂ : PointwiseStackBicolimit (Scheme.fppfTopology.over S) stages.diagram) :
    (∃ (E : Bicategory.Equivalence C₁.stackification.stack C₂.stackification.stack)
        (e : ∀ i, C₁.cocone.leg i ≫ E.hom ≅ C₂.cocone.leg i),
      ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
        (C₁.cocone.compare a).hom ▷ E.hom ≫ (e i).hom =
          (α_ (stages.diagram.map ⟨a⟩) (C₁.cocone.leg j) E.hom).hom ≫
            stages.diagram.map ⟨a⟩ ◁ (e j).hom ≫ (C₂.cocone.compare a).hom) ∧
    (∀ (φ ψ : C₁.stackification.stack ⟶ C₂.stackification.stack)
        (eφ : ∀ i, C₁.cocone.leg i ≫ φ ≅ C₂.cocone.leg i)
        (_heφ : ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
          (C₁.cocone.compare a).hom ▷ φ ≫ (eφ i).hom =
            (α_ (stages.diagram.map ⟨a⟩) (C₁.cocone.leg j) φ).hom ≫
              stages.diagram.map ⟨a⟩ ◁ (eφ j).hom ≫ (C₂.cocone.compare a).hom)
        (eψ : ∀ i, C₁.cocone.leg i ≫ ψ ≅ C₂.cocone.leg i)
        (_heψ : ∀ (i j : TorusReparametrizations T) (a : i ⟶ j),
          (C₁.cocone.compare a).hom ▷ ψ ≫ (eψ i).hom =
            (α_ (stages.diagram.map ⟨a⟩) (C₁.cocone.leg j) ψ).hom ≫
              stages.diagram.map ⟨a⟩ ◁ (eψ j).hom ≫ (C₂.cocone.compare a).hom),
      ∃! θ : φ ≅ ψ, ∀ i, C₁.cocone.leg i ◁ θ.hom = (eφ i).hom ≫ (eψ i).inv) ∧
    (∀ U : (Over S)ᵒᵖ,
      Nonempty (Bicategory.Equivalence (C₁.pointwise.obj ⟨U⟩) (C₂.pointwise.obj ⟨U⟩))) := by
  refine ⟨bicolimit_equiv_of_isBicolimit C₁.isBicolimit.2 C₂.isBicolimit.2, ?_, ?_⟩
  · intro φ ψ eφ heφ eψ heψ
    exact bicolimit_iso_unique C₁.isBicolimit.2 C₂.cocone eφ heφ eψ heψ
  · intro U
    obtain ⟨p₁, _, _, hp₁⟩ := C₁.eval_isBicolimit U
    obtain ⟨p₂, _, _, hp₂⟩ := C₂.eval_isBicolimit U
    obtain ⟨E, _, _⟩ := bicolimit_equiv_of_isBicolimit hp₁ hp₂
    exact ⟨E⟩

/-- Choice independence of reparametrized homotopy fixed data: any two choices have equal
reparametrization diagrams and forgetful cocones, equivalent bicolimit stacks intertwining the
forgetful morphisms to `X`, and equivalent pointwise groupoids on every test scheme. -/
theorem reparametrizedHomotopyFixedData_choiceIndependent
    [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R₁ R₂ : ReparametrizedHomotopyFixedData X A) :
    R₁.stages = R₂.stages ∧
    (∃ E : Bicategory.Equivalence R₁.colimit.stackification.stack R₂.colimit.stackification.stack,
      Nonempty (E.hom ≫ R₂.toOriginal ≅ R₁.toOriginal)) ∧
    (∀ U : (Over S)ᵒᵖ,
      Nonempty (Bicategory.Equivalence
        (R₁.colimit.pointwise.obj ⟨U⟩) (R₂.colimit.pointwise.obj ⟨U⟩))) := by
  rcases R₁ with ⟨stages₁, colimit₁, toOriginal₁, compatible₁⟩
  rcases R₂ with ⟨stages₂, colimit₂, toOriginal₂, compatible₂⟩
  obtain rfl : stages₁ = stages₂ := torusFixedDiagram_unique stages₁ stages₂
  obtain ⟨⟨E, eE, heE⟩, _, hpw⟩ :=
    pointwiseStackBicolimit_uniqueUpToEquivalence stages₁ colimit₁ colimit₂
  obtain ⟨e₁, he₁⟩ := compatible₁
  obtain ⟨e₂, he₂⟩ := compatible₂
  obtain ⟨τ, _, _⟩ := bicolimit_iso_unique colimit₁.isBicolimit.2 stages₁.forget
    (fun i => (α_ (colimit₁.cocone.leg i) E.hom toOriginal₂).symm ≪≫
      Bicategory.whiskerRightIso (eE i) toOriginal₂ ≪≫ e₂ i)
    (bicolimit_comp_compat colimit₁.cocone colimit₂.cocone stages₁.forget eE heE e₂ he₂)
    e₁ he₁
  exact ⟨rfl, ⟨E, ⟨τ⟩⟩, hpw⟩

/-- Every coherent split-torus action on an fppf stack in groupoids admits reparametrized
homotopy fixed data, independent of the cofinal scalar-power functor and uniquely determined
as in `torusFixedDiagram_unique`, `pointwiseStackBicolimit_uniqueUpToEquivalence`,
`reparametrizedHomotopyFixedData_toOriginal_unique`, and
`reparametrizedHomotopyFixedData_choiceIndependent`. -/
theorem reparametrizedHomotopyFixedData_nonempty (hT : IsSplitTorusOver T)
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    letI := (torusReparametrizations_isFiltered hT).1
    Nonempty (ReparametrizedHomotopyFixedData X A) := by
  let _ := (torusReparametrizations_isFiltered hT).1
  obtain ⟨stages⟩ := torusFixedDiagram_exists X A
  obtain ⟨powers, _, hcof, _⟩ := (torusReparametrizations_isFiltered hT).2
  obtain ⟨colimit⟩ := pointwiseStackBicolimit_exists stages.diagram powers hcof
  obtain ⟨toOriginal, compatible⟩ := colimit.isBicolimit.2.1 X stages.forget
  exact ⟨⟨stages, colimit, toOriginal, compatible⟩⟩

end HodgeAtoms
