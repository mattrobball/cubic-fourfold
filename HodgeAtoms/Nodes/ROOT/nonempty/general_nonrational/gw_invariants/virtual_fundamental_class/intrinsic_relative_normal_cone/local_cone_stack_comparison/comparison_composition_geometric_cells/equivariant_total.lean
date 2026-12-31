module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_lift_base
public import HodgeAtoms.Nodes.def.stack_layer.total_cartesian_square
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeEquivariantComparisonData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u v w w' uE vE uP vP

/-- Given an isomorphism between the total functors of two strong transformations after a fully
faithful functor, produce an isomorphism of the strong transformations whose total modification
components map to the given isomorphism. -/
theorem exists_strongTransIso_of_total_comp
    {P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {E : Type uE} [Category.{vE} E]
    (L : Q.CoGrothendieck ⥤ E) [L.Full] [L.Faithful]
    {u v : P ⟶ Q}
    (θ : Pseudofunctor.CoGrothendieck.map u ⋙ L ≅
      Pseudofunctor.CoGrothendieck.map v ⋙ L) :
    ∃ σ : u ≅ v, ∀ x : P.CoGrothendieck,
      L.map (totalModificationComponent σ x).hom = θ.hom.app x := by
  obtain ⟨η, hη⟩ := exists_natIso_lift L θ
  obtain ⟨σ, hσ⟩ := exists_strongTransIso_of_total u v η (base_eq_of_mapIso η)
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨T, y⟩ := x
  rw [totalModificationComponent_hom σ ⟨T, y⟩]
  rw [hσ T y]
  exact hη ⟨T, y⟩

/-- Given arbitrary source and comparison isomorphisms, an isomorphism between the total functors
of two strong transformations after a fully faithful functor determines an isomorphism of the
strong transformations and the total-square equation in the total categories. -/
theorem exists_strongTransIso_totalModification_square
    {T : Scheme.{0}}
    {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{uP, vP}}
    (L : Q.CoGrothendieck ⥤ G.CoGrothendieck) [L.Full] [L.Faithful]
    {f g : F ⟶ G}
    (S : P.CoGrothendieck ⥤ F.CoGrothendieck)
    (δ : Pseudofunctor.CoGrothendieck.map f ≅ Pseudofunctor.CoGrothendieck.map g)
    {u v : P ⟶ Q}
    (α : S ⋙ Pseudofunctor.CoGrothendieck.map f ≅
      Pseudofunctor.CoGrothendieck.map u ⋙ L)
    (γ : S ⋙ Pseudofunctor.CoGrothendieck.map g ≅
      Pseudofunctor.CoGrothendieck.map v ⋙ L) :
    ∃ σ : u ≅ v, ∀ x : P.CoGrothendieck,
      α.hom.app x ≫ L.map (totalModificationComponent σ x).hom =
        δ.hom.app (S.obj x) ≫ γ.hom.app x := by
  let θ : Pseudofunctor.CoGrothendieck.map u ⋙ L ≅
      Pseudofunctor.CoGrothendieck.map v ⋙ L :=
    α.symm ≪≫ Functor.isoWhiskerLeft S δ ≪≫ γ
  obtain ⟨σ, hσ⟩ := exists_strongTransIso_of_total_comp L θ
  refine ⟨σ, fun x => ?_⟩
  have hx := hσ x
  rw [iso_symm_isoWhiskerLeft_iso_hom_app α δ γ x] at hx
  rw [hx]
  have hα : α.hom.app x ≫ α.inv.app x = 𝟙 _ := by
    simpa using congrArg (fun m => m.app x) α.hom_inv_id
  rw [← Category.assoc (α.hom.app x) (α.inv.app x)
    (δ.hom.app (S.obj x) ≫ γ.hom.app x)]
  rw [hα, Category.id_comp]

/-- The slice extension of the hom-shrunk quotient pseudofunctor attached to a pointed
contracting affine-line action. -/
noncomputable def comparisonSliceExtension
    {T : Scheme.{0}} (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (A : RelativeConePointedActionData F) :
    LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
  sliceExtension (Pseudofunctor.shrinkHoms F)

/-- The source total-category comparison attached to a pointed contracting affine-line action. -/
noncomputable def comparisonSourceTotal
    {T : Scheme.{0}} {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (A : RelativeConePointedActionData F) :
    (comparisonSliceExtension F A).CoGrothendieck ⥤ F.CoGrothendieck :=
  letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
  sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F) ⋙ shrinkHomsTotalComparison F

/-- The target total-category comparison attached to a pointed contracting affine-line action. -/
noncomputable def comparisonTargetTotal
    {T : Scheme.{0}} {G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (B : RelativeConePointedActionData G) :
    (comparisonSliceExtension G B).CoGrothendieck ⥤ G.CoGrothendieck :=
  letI : ∀ U, LocallySmall.{0} (G.obj U) := B.locallySmall
  sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G) ⋙ shrinkHomsTotalComparison G

/-- The underlying strong transformation of an equivariant comparison, viewed between slice
extensions of the hom-shrunk quotient pseudofunctors. -/
noncomputable def comparisonEquivariantMap
    {T : Scheme.{0}} {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A : RelativeConePointedActionData F} {B : RelativeConePointedActionData G}
    {f : F ⟶ G} (dataF : RelativeConeEquivariantComparisonData F G A B f) :
    comparisonSliceExtension F A ⟶ comparisonSliceExtension G B :=
  dataF.equivariantMap.φ

/-- The stored total-category identification of an equivariant comparison, with its endpoint
functors written via the comparison source and target total comparisons. -/
noncomputable def comparisonTotalIdentification
    {T : Scheme.{0}} {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A : RelativeConePointedActionData F} {B : RelativeConePointedActionData G}
    {f : F ⟶ G} (dataF : RelativeConeEquivariantComparisonData F G A B f) :
    comparisonSourceTotal A ⋙ Pseudofunctor.CoGrothendieck.map f ≅
      Pseudofunctor.CoGrothendieck.map (comparisonEquivariantMap (B := B) dataF) ⋙
        comparisonTargetTotal B :=
  dataF.totalIdentification

/-- From a comparison isomorphism and its total-category presentation, the canonical
underlying modification isomorphism is cut out by the total square; here we construct
the underlying isomorphism and verify the total square by construction. -/
theorem exists_total_square_iso {T : Scheme.{0}}
    {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A : RelativeConePointedActionData F}
    {B : RelativeConePointedActionData G}
    {f g : F ⟶ G}
    (dataF : RelativeConeEquivariantComparisonData F G A B f)
    (dataG : RelativeConeEquivariantComparisonData F G A B g)
    (cell : f ≅ g) :
    letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
    letI : ∀ U, LocallySmall.{0} (G.obj U) := B.locallySmall
    let source := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F) ⋙
      shrinkHomsTotalComparison F
    let target := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G) ⋙
      shrinkHomsTotalComparison G
    ∃ iso : dataF.equivariantMap.φ ≅ dataG.equivariantMap.φ,
      ∀ x, dataF.totalIdentification.hom.app x ≫
          target.map (totalModificationComponent iso x).hom =
        (totalModificationComponent cell (source.obj x)).hom ≫
          dataG.totalIdentification.hom.app x := by
  letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
  letI : ∀ U, LocallySmall.{0} (G.obj U) := B.locallySmall
  haveI hI : (shrinkHomsTotalComparison G).IsEquivalence :=
    HodgeAtoms.shrinkHomsTotalComparison_isEquivalence (F := G)
  haveI hslice : (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G)).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence (Pseudofunctor.shrinkHoms G)
  haveI htarget : (comparisonTargetTotal (G := G) B).IsEquivalence := by
    change (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G) ⋙
      shrinkHomsTotalComparison G).IsEquivalence
    infer_instance
  haveI htargetFull : (comparisonTargetTotal (G := G) B).Full :=
    Functor.IsEquivalence.full
  haveI htargetFaith : (comparisonTargetTotal (G := G) B).Faithful :=
    Functor.IsEquivalence.faithful
  obtain ⟨iso, hiso⟩ := exists_strongTransIso_totalModification_square
    (F := F) (G := G)
    (P := comparisonSliceExtension F A) (Q := comparisonSliceExtension G B)
    (L := comparisonTargetTotal (G := G) B) (f := f) (g := g)
    (S := comparisonSourceTotal (F := F) A) (δ := coGrothendieckMapIso cell)
    (u := comparisonEquivariantMap (B := B) dataF)
    (v := comparisonEquivariantMap (B := B) dataG)
    (α := comparisonTotalIdentification (B := B) dataF)
    (γ := comparisonTotalIdentification (B := B) dataG)
  refine ⟨iso, fun x => ?_⟩
  have hx := hiso x
  have hδ : (coGrothendieckMapIso cell).hom.app
      ((comparisonSourceTotal (F := F) A).obj x) =
      (totalModificationComponent cell
        ((comparisonSourceTotal (F := F) A).obj x)).hom := by
    rw [coGrothendieckMapIso_hom_app, totalModificationComponent_hom]
  rw [hδ] at hx
  exact hx

end HodgeAtoms.Stack
