module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_atlas_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_cocone
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_label_bijective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_square_cells_action
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.witness_label
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.restrict_label

/-!
# The labelled cells of the quotient atlases of an equivariant map
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Drop(" G ")" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor

/-- Transport of the source and target does not change a transformation. -/
private theorem transport_heq {S : Scheme.{u}} {C C' D D' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hC : C = C') (hD : D = D') (k : C ⟶ D) : HEq (hC ▸ hD ▸ k : C' ⟶ D') k := by
  subst hC hD
  rfl

/-- The quotient transformation of a labelled cell witness satisfies the evaluation identity. -/
private theorem quotient_evaluation {S : Scheme.{u}} {G : Grp (Over S)} [IsAffineHom G.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] {F : FppfSliceStack S} {T : Grp (Over S)}
    {ε : T ≅ G} {p a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X}
    {hp : p = groupSchemeActionProjectionPseudofunctor T.X (OnBase F)}
    {ha : a = (trivialDmStackGroupAction T F).smul}
    (w : StackActionQuotientLabelledCellWitness G F T ε p a hp ha) :
    IsTorsorQuotientCoconeEvaluationId G F ⟨(stackActionQuotientSlicePresentation G F Triv[G, F]).1,
      stackActionQuotient_isStack G F Triv[G, F] _ _
        (stackActionQuotientSlicePresentation G F Triv[G, F]).2.property⟩ Triv[G, F] w.quotient (𝟙 _) :=
  (IsTorsorQuotientCoconeEvaluationId.iff_evaluation (G := G)
    (eqRec_heq (φ := fun A' => (stackActionQuotientSlicePresentation G F A').1 ⟶
      (stackActionQuotientSlicePresentation G F Triv[G, F]).1)
      (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val).symm (𝟙 _))).mpr w.quotient_canonical

/-- Let `α` be an equivariant map from a stack `F` with the trivial action of `G` to a stack `X` with an
action of `G`, with underlying map `i`, and let `T` be a group isomorphic to `G`. The square of the
quotient atlases of `F` and `X` and the square of the projection and the action of `T` on `X` over the
atlas of `[X/G]` are 2-Cartesian for cells which agree with a given labelled cell of the atlas of
`[F/G]`. -/
theorem StackActionQuotientLabelledCellWitness.exists_equivariant_cells {S : Scheme.{u}}
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F X : FppfSliceStack S) (T : Grp (Over S)) (ε : T ≅ G)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (α : (Triv[G, F]).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : i = coherentActionUnderlyingMap G F Triv[G, F] X A α) :
    let A' := A.restrictGroup (yonedaGrp.map ε.hom)
    let α' := restrictTrivialEquivariant ε.hom F X A α
    let t : StackInGroupoids.Hom (OnBase F).X
        (stackActionQuotient G F Triv[G, F]).X :=
      (stackActionQuotientAtlasMap G F Triv[G, F]).left
    let tX : StackInGroupoids.Hom (OnBase X).X
        (stackActionQuotient G X A).X :=
      (stackActionQuotientAtlasMap G X A).left
    let f : StackInGroupoids.Hom (stackActionQuotient G F Triv[G, F]).X
        (stackActionQuotient G X A).X :=
      (stackActionQuotientMap G F X Triv[G, F] A α).left
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
        (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
        (groupSchemeActionProduct T.X (OnBase X)).X :=
      (groupSchemeActionProductMap T.X i).left
    let g₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X
        (OnBase X).X :=
      groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let g₂ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X
        (OnBase X).X :=
      (coherentActionMorphism A').left
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[T, F]).restrict ▸ A'.restrict ▸
            (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
      (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
      (w : StackActionQuotientLabelledCellWitness G F T ε p p rfl
        (trivialDmStackGroupAction_smul_eq_proj T F).symm),
      let c₁ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
          p.vcomp i.left, j.vcomp g₁) :=
        eqToIso (groupSchemeActionProductMap_projections T.X i).2.symm
      let c₂ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
          p.vcomp i.left, j.vcomp g₂) :=
        Bicategory.whiskerRightIso (trivialCoherentActionUnitCell T F) i.left ≪≫
          coherentActionMorphismCell Triv[T, F] A' α' i e vertical
      ∃ (κ : Cell((OnBase F).X, (stackActionQuotient G X A).X; t.vcomp f, i.left.vcomp tX))
        (m : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (stackActionQuotient G X A).X;
          g₁.vcomp tX, g₂.vcomp tX)),
        IsTwoCartesianWithCell f tX t i.left κ ∧ IsTwoCartesianWithCell tX tX g₁ g₂ m ∧
        (∀ z, (Pseudofunctor.CoGrothendieck.map f).map (squareCellComponent p t p t w.cell z) ≫
        squareCellComponent t f i.left tX κ ((Pseudofunctor.CoGrothendieck.map p).obj z) ≫
          (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p i.left j g₂ c₂ z) =
      squareCellComponent t f i.left tX κ ((Pseudofunctor.CoGrothendieck.map p).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p i.left j g₁ c₁ z) ≫
          squareCellComponent g₁ tX g₂ tX m ((Pseudofunctor.CoGrothendieck.map j).obj z)) := by
  intro A' α' t tX f p j g₁ g₂ e vertical w c₁ c₂
  let ρ := yonedaGrp.map ε.hom
  let ZF := (stackActionQuotientSlicePresentation G F Triv[G, F]).1
  let ZX := (stackActionQuotientSlicePresentation G X A).1
  let d := stackActionQuotientSliceMap G F X Triv[G, F] A α
  have hZF := stackActionQuotient_isStack G F Triv[G, F] ZF _
    (stackActionQuotientSlicePresentation G F Triv[G, F]).2.property
  have hZX := stackActionQuotient_isStack G X A ZX _ (stackActionQuotientSlicePresentation G X A).2.property
  obtain ⟨qX, hqX⟩ := exists_identityEvaluationCocone G X A
  obtain ⟨θ⟩ := exists_quotientCocone_comp_iso G α w.quotient (quotient_evaluation w) qX hqX
  obtain ⟨eX, vX⟩ := exists_quotientAtlas_comparison G X A qX hqX
  obtain ⟨eᵩ, vᵩ⟩ := StackOver.ofSliceMap_comparison hZF.1 hZX.1 hZF.2 hZX.2 d
  obtain ⟨r, r', hr, hr', hr₁, hr₁', ⟨θ'⟩⟩ := exists_restrictGroup_comp_iso ε.hom
    (trivialCoherentAction_restrictGroup ρ F.val).symm rfl θ (α' := α')
    (restrictTrivialEquivariant_heq ε.hom F X A α)
  have hd : HEq d (One(T).whiskerLeft (Drop(T).whiskerLeft d)) :=
    strongTrans_heq_of_components (identityLabelProjection T ZF).symm (identityLabelProjection T ZX).symm
      (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  obtain ⟨κ, m, hm, compat⟩ := exists_quotientSquareCells_of_action F.property.1 F.property.2
    X.property.1 X.property.2 hZF.1 hZF.2 hZX.1 hZX.2 (K₀ := F.val) (identityLabelProjection T ZF)
    (identityLabelProjection T ZX) Triv[T, F] rfl A' α' i e vertical
    ((transport_heq _ _ _).trans hr₁.symm) t w.comparison w.comparison_lifts
    ((transport_heq _ _ _).trans hr₁'.symm) tX eX vX hd f eᵩ vᵩ θ' (trivialCoherentActionUnitCell T F)
    (trivialCoherentActionUnitCell_spec T F) (coherentActionMorphismCell Triv[T, F] A' α' i e vertical)
    (coherentActionMorphismCell_components Triv[T, F] A' α' i e vertical) w.cell HEq.rfl
    (fun V z a ha => by
      obtain rfl := eq_of_heq ha
      exact w.labelled_restrict _ hr V z)
    (s := c₁) rfl
    (fun U x y => restrictGroup_labelledArrow_bijective ρ rfl qX hr' U
      (ConcreteCategory.bijective_of_isIso (ρ.app (op U)))
      (quotientEvaluation_labelledArrow_bijective G X A qX hqX U) x y)
  refine ⟨κ, m, trivialAction_atlasSquare_isTwoCartesianWithCell G F X A α i hi κ, hm, ?_⟩
  dsimp only at compat
  dsimp only [t, tX, f, p, j, g₁, g₂, c₁, c₂, A', α'] at compat ⊢
  with_reducible exact compat

end HodgeAtoms
