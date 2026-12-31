module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

namespace RelativeDmCotangentPresentationMap
local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Cancelling a symmetrically whiskered prefix in a heterogeneous equality
of isomorphisms gives a heterogeneous equality of the unwhiskered ones. -/
private theorem heq_of_symm_whiskerLeftIso_trans_heq
    {ιW : AlgSpace.{u}} {V : AlgSpace.{u}} {X₀ W₀ : SchPseudofunctor.{u}}
    {OFW : (HodgeAtoms.Stack.ofAlgSpace ιW).toSchPseudofunctor ⟶ W₀}
    {v : (HodgeAtoms.Stack.ofAlgSpace V).toSchPseudofunctor ⟶ X₀}
    {g₁ g₂ : W₀ ⟶ X₀} {α : g₁ ≅ g₂} {φ₁ φ₂ : ιW ⟶ V}
    {η₁ : OFW ≫ g₁ ≅ HodgeAtoms.Stack.ofPresheafHom φ₁.hom ≫ v}
    {η₂ : OFW ≫ g₁ ≅ HodgeAtoms.Stack.ofPresheafHom φ₂.hom ≫ v}
    (hφ : φ₁ = φ₂)
    (h : HEq ((Bicategory.whiskerLeftIso OFW α).symm ≪≫ η₁)
      ((Bicategory.whiskerLeftIso OFW α).symm ≪≫ η₂)) :
    HEq η₁ η₂ := by
  have hc : ∀ {ψ : ιW ⟶ V}
      (θ : OFW ≫ g₁ ≅ HodgeAtoms.Stack.ofPresheafHom ψ.hom ≫ v),
      Bicategory.whiskerLeftIso OFW α ≪≫
        ((Bicategory.whiskerLeftIso OFW α).symm ≪≫ θ) = θ := by
    intro ψ θ
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  subst hφ
  exact HEq.trans (heq_of_eq (hc η₁).symm)
    (HEq.trans (heq_of_eq (congrArg (Bicategory.whiskerLeftIso OFW α ≪≫ ·) (eq_of_heq h)))
      (heq_of_eq (hc η₂)))

/-- Whiskering right by the second of two isomorphic 1-cells is whiskering
right by the first, conjugated by the left whiskers of the isomorphism. -/
private theorem whiskerRightIso_trans_whiskerLeftIso {A B C : SchPseudofunctor.{u}}
    {p q : A ⟶ B} (θ : p ≅ q) {g₁ g₂ : B ⟶ C} (α : g₁ ≅ g₂) :
    Bicategory.whiskerRightIso θ g₂ =
      (Bicategory.whiskerLeftIso p α).symm ≪≫ Bicategory.whiskerRightIso θ g₁ ≪≫
        Bicategory.whiskerLeftIso q α := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv]
  rw [← Category.assoc, Bicategory.whisker_exchange, Category.assoc,
    ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id]
  simp

/-- The associator is natural in its third argument for invertible 2-cells,
written with whiskered isomorphisms. -/
private theorem associator_whiskerLeftIso {A B C D : SchPseudofunctor.{u}}
    (p : A ⟶ B) (q : B ⟶ C) {g₁ g₂ : C ⟶ D} (α : g₁ ≅ g₂) :
    Bicategory.whiskerLeftIso (p ≫ q) α ≪≫ Bicategory.associator p q g₂ =
      Bicategory.associator p q g₁ ≪≫
        Bicategory.whiskerLeftIso p (Bicategory.whiskerLeftIso q α) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
  exact Bicategory.associator_naturality_right p q α.hom

/-- Left whiskering an isomorphism by a fixed 1-cell preserves composition. -/
private theorem whiskerLeftIso_trans {A B C : SchPseudofunctor.{u}} (F : A ⟶ B)
    {g₁ g₂ g₃ : B ⟶ C} (η₁ : g₁ ≅ g₂) (η₂ : g₂ ≅ g₃) :
    Bicategory.whiskerLeftIso F (η₁ ≪≫ η₂) =
      Bicategory.whiskerLeftIso F η₁ ≪≫ Bicategory.whiskerLeftIso F η₂ := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp]

/-- Left whiskering commutes with symmetry of invertible 2-cells. -/
private theorem whiskerLeftIso_symm_eq {A B C : SchPseudofunctor.{u}} (F : A ⟶ B)
    {g₁ g₂ : B ⟶ C} (α : g₁ ≅ g₂) :
    (Bicategory.whiskerLeftIso F α).symm = Bicategory.whiskerLeftIso F α.symm := by
  apply Iso.ext
  simp only [Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom]

/-- Transport of a restriction pasting along a whisker 2-cell. -/
private theorem restrictPasting_transport
    {A B C D E : SchPseudofunctor.{u}}
    {src : A ⟶ B} {augPB : B ⟶ C} {augW : A ⟶ C} {nat : augW ≅ src ≫ augPB}
    {g₁ g₂ : C ⟶ D} {p₁ p₂ : B ⟶ E} {v : E ⟶ D}
    {η₁ : augPB ≫ g₁ ≅ p₁ ≫ v} {η₂ : augPB ≫ g₂ ≅ p₂ ≫ v}
    {s₁ s₂ : A ⟶ E} {comp₁ : s₁ ≅ src ≫ p₁} {comp₂ : s₂ ≅ src ≫ p₂}
    (α : g₁ ≅ g₂) (hp : p₁ = p₂) (hs : s₁ = s₂) (hcomp : HEq comp₁ comp₂)
    (hη : HEq η₂ ((Bicategory.whiskerLeftIso augPB α).symm ≪≫ η₁)) :
    (Bicategory.whiskerLeftIso augW α).symm ≪≫
        ((Bicategory.whiskerRightIso nat g₁ ≪≫ Bicategory.associator src augPB g₁) ≪≫
          Bicategory.whiskerLeftIso src η₁ ≪≫
          (Bicategory.associator src p₁ v).symm ≪≫
            Bicategory.whiskerRightIso comp₁.symm v) ≍
      ((Bicategory.whiskerRightIso nat g₂ ≪≫ Bicategory.associator src augPB g₂) ≪≫
        Bicategory.whiskerLeftIso src η₂ ≪≫
        (Bicategory.associator src p₂ v).symm ≪≫
          Bicategory.whiskerRightIso comp₂.symm v) := by
  subst hp
  subst hs
  have hcomp' : comp₂ = comp₁ := (eq_of_heq hcomp).symm
  subst hcomp'
  have hη' : η₂ = (Bicategory.whiskerLeftIso augPB α).symm ≪≫ η₁ := eq_of_heq hη
  subst hη'
  apply heq_of_eq
  have hw : ∀ {P Q : SchPseudofunctor.{u}} {x y : P ⟶ Q} (i : x ≅ y),
      i ≪≫ i.symm = Iso.refl x := by
    intro P Q x y i
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, Iso.refl_hom]
  rw [whiskerRightIso_trans_whiskerLeftIso nat α]
  simp only [Iso.trans_assoc]
  erw [← Iso.trans_assoc (Bicategory.whiskerLeftIso (src ≫ augPB) α)
    (Bicategory.associator src augPB g₂) _]
  rw [associator_whiskerLeftIso src augPB α]
  simp only [Iso.trans_assoc]
  erw [← Iso.trans_assoc (Bicategory.whiskerLeftIso src (Bicategory.whiskerLeftIso augPB α))
    (Bicategory.whiskerLeftIso src ((Bicategory.whiskerLeftIso augPB α).symm ≪≫ η₁)) _]
  erw [← whiskerLeftIso_trans src (Bicategory.whiskerLeftIso augPB α)
    ((Bicategory.whiskerLeftIso augPB α).symm ≪≫ η₁)]
  rw [← Iso.trans_assoc (Bicategory.whiskerLeftIso augPB α)
    (Bicategory.whiskerLeftIso augPB α).symm η₁]
  rw [hw, Iso.refl_trans]

/-- Transport of a composition pasting along a whisker 2-cell. -/
private theorem composePasting_transport
    {A C D E F : SchPseudofunctor.{u}}
    {augW : A ⟶ D} {pk : A ⟶ C} {V'v : C ⟶ D} {kcomp : augW ≅ pk ≫ V'v}
    {g₁ g₂ : D ⟶ E} {q₁ q₂ : C ⟶ F} {v : F ⟶ E}
    {η₁ : q₁ ≫ v ≅ V'v ≫ g₁} {η₂ : q₂ ≫ v ≅ V'v ≫ g₂}
    {s₁ s₂ : A ⟶ F} {comp₁ : s₁ ≅ pk ≫ q₁} {comp₂ : s₂ ≅ pk ≫ q₂}
    (α : g₁ ≅ g₂) (hp : q₁ = q₂) (hs : s₁ = s₂) (hcomp : HEq comp₁ comp₂)
    (hη : HEq η₂ (η₁ ≪≫ Bicategory.whiskerLeftIso V'v α)) :
    (Bicategory.whiskerLeftIso augW α).symm ≪≫
        (Bicategory.whiskerRightIso kcomp g₁ ≪≫ Bicategory.associator pk V'v g₁ ≪≫
          Bicategory.whiskerLeftIso pk η₁.symm ≪≫
          (Bicategory.associator pk q₁ v).symm ≪≫
            Bicategory.whiskerRightIso comp₁.symm v) ≍
      (Bicategory.whiskerRightIso kcomp g₂ ≪≫ Bicategory.associator pk V'v g₂ ≪≫
        Bicategory.whiskerLeftIso pk η₂.symm ≪≫
        (Bicategory.associator pk q₂ v).symm ≪≫
          Bicategory.whiskerRightIso comp₂.symm v) := by
  subst hp
  subst hs
  have hcomp' : comp₂ = comp₁ := (eq_of_heq hcomp).symm
  subst hcomp'
  have hη' : η₂ = η₁ ≪≫ Bicategory.whiskerLeftIso V'v α := eq_of_heq hη
  subst hη'
  apply heq_of_eq
  have hw : ∀ {P Q : SchPseudofunctor.{u}} {x y : P ⟶ Q} (i : x ≅ y),
      i ≪≫ i.symm = Iso.refl x := by
    intro P Q x y i
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, Iso.refl_hom]
  rw [whiskerRightIso_trans_whiskerLeftIso kcomp α]
  simp only [Iso.trans_assoc]
  erw [← Iso.trans_assoc (Bicategory.whiskerLeftIso (pk ≫ V'v) α)
    (Bicategory.associator pk V'v g₂) _]
  rw [associator_whiskerLeftIso pk V'v α]
  simp only [Iso.trans_assoc]
  rw [Iso.trans_symm]
  erw [← Iso.trans_assoc (Bicategory.whiskerLeftIso pk (Bicategory.whiskerLeftIso V'v α))
    (Bicategory.whiskerLeftIso pk ((Bicategory.whiskerLeftIso V'v α).symm ≪≫ η₁.symm)) _]
  erw [← whiskerLeftIso_trans pk (Bicategory.whiskerLeftIso V'v α)
    ((Bicategory.whiskerLeftIso V'v α).symm ≪≫ η₁.symm)]
  rw [← Iso.trans_assoc (Bicategory.whiskerLeftIso V'v α)
    (Bicategory.whiskerLeftIso V'v α).symm η₁.symm]
  rw [hw, Iso.refl_trans]

/-- Component form of the object-level augmentation transport along whiskering. -/
private theorem augmentationIso_object_whiskerLeft_at
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (hθ : ∀ n, relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
        (P.transport α β e₂ hcompat).sourceComm (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1) n =
      relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
        (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1) n ≪≫
        Bicategory.whiskerLeftIso
          (relativeCechSourceAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n) α) 
    (U' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))
    (W₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((ofAlgSpace (SimplicialSpaceEtaleSite.pullbackObj p₁ U').obj.left).toSchPseudofunctor).obj W₀) :
    ((relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ A.source A'.source p₁
          (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
            (P.transport α β e₂ hcompat).sourceComm
            (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1)) U').hom.as.app W₀).toNatTrans.app x =
      (((Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U')) α).symm ≪≫ relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ A.source A'.source p₁
            (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
              (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
              (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1)) U').hom.as.app W₀).toNatTrans.app x := by
    have hIso : relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ A.source A'.source p₁
          (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
            (P.transport α β e₂ hcompat).sourceComm
            (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1)) U' =
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U')) α).symm ≪≫
          relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ A.source A'.source p₁
            (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
              (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
              (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1)) U' := by
      rw [relativeCechObjectAugmentationIso_eq, relativeCechObjectAugmentationIso_eq]
      dsimp only
      rw [hθ U'.obj.right]
      erw [Iso.trans_symm]
      rw [whiskerLeftIso_trans]
      erw [whiskerLeftIso_symm_eq]
      simp only [← Iso.trans_assoc]
      erw [← associator_whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom (Limits.pullback.fst (p₁.app U'.obj.right).hom U'.obj.hom.hom)) (relativeCechSourceAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source U'.obj.right) α.symm]
      simp only [Iso.trans_assoc, whiskerLeftIso_symm_eq]
      congr 1
      try rfl
    exact congrArg (fun i => (i.hom.as.app W₀).toNatTrans.app x) hIso

set_option backward.isDefEq.respectTransparency false in
/-- Object-level augmentation comparison transported along whiskering by an
invertible 2-cell, extracted from the chart-map transport proof. -/
private theorem augmentationIso_object_whiskerLeft
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (hθ : ∀ n, relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
        (P.transport α β e₂ hcompat).sourceComm (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1) n =
      relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
        (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1) n ≪≫
        Bicategory.whiskerLeftIso
          (relativeCechSourceAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n) α) :
    ∀ U' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)),
      relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ A.source A'.source p₁
          (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
            (P.transport α β e₂ hcompat).sourceComm
            (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1)) U' =
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U')) α).symm ≪≫
          relativeCechObjectAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ A.source A'.source p₁
            (relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
              (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
              (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1)) U' := by
    intro U'
    apply Iso.ext
    ext W₀ x
    exact augmentationIso_object_whiskerLeft_at hX hX' hS hS' P α β e₂ hcompat points₂ points₁ hθ U' W₀ x

/-- Restriction transport along the whisker of the square. -/
private theorem hL_transport
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))) (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) (𝟙 X'.toSchPseudofunctor) A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj p₁ U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source U V)
    (hPB :  (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k).2 ≍
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) α).symm ≪≫
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k).2) :
 (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source W) α).symm ≪≫
        (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).2 ≍
        (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r) g₂ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₂)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
            (P.transport α β e₂ hcompat).sourceComm points₂ U V k)).2 := by
    have ePB : (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm points₂ U V k).1 =
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm points₁ U V k).1 := by
      rw [relativeCechSquarePullbackLift_fst, relativeCechSquarePullbackLift_fst]
    erw [relativeCechEtaleLiftRestrict_eq, relativeCechEtaleLiftRestrict_eq]
    dsimp only
    refine restrictPasting_transport α
      (congrArg (fun φ => HodgeAtoms.Stack.ofPresheafHom φ.hom) ePB.symm)
      (congrArg (fun φ => HodgeAtoms.Stack.ofPresheafHom (r.hom.left.hom ≫ φ.hom)) ePB.symm) ?_ hPB
    rw [ePB]
    exact HEq.rfl

/-- Composition transport along the whisker of the square. -/
private theorem hC_transport
    {X X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS' : IsAlgebraicStack S')
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (α : g₁ ≅ g₂)
    (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) (𝟙 X'.toSchPseudofunctor) A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k' : relativeCechEtaleLift hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source W V')
    (l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V'))
    (l₂ : ((sectionPairFunctor g₂ hX hX').obj V).obj.obj (op V'))
    (hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩) :
 (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source W) α).symm ≪≫
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') g₁ A'.source
          W V V' k' l₁).2 ≍
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') g₂ A'.source
          W V V' k' l₂).2 := by
    erw [relativeCechSquareComposeLift_def, relativeCechSquareComposeLift_def]
    dsimp only
    refine composePasting_transport α
      (congrArg (fun φ => HodgeAtoms.Stack.ofPresheafHom φ.hom)
        (congrArg Sigma.fst hl₂).symm)
      (congrArg (fun φ => HodgeAtoms.Stack.ofPresheafHom (k'.liftedMap.hom ≫ φ.hom))
        (congrArg Sigma.fst hl₂).symm) ?_ (Sigma.ext_iff.mp hl₂).2
    subst hl₂
    exact HEq.rfl

/-- Pullback-lift comparison for the factorization transport. -/
private theorem hfac1_aux1
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cellX₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
    let cellX₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
    ∀ {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.2))) (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX' A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.2))) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj p₁ U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack idX hId A.source U V)
    (k' : relativeCechEtaleLift hX'.isAlgebraicStack idX' hId' A'.source W V')
    (l₂ : ((sectionPairFunctor g₂ hX hX').obj V).obj.obj (op V'))
    (hfac₂ : relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
        (Bicategory.whiskerRightIso
          (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₂ ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
              (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₂)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k) =
      relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₂ A'.source
        W V V' k' l₂)
    (l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V'))
    (hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩),
(relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k).2 ≍
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) α).symm ≪≫
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k).2 := by
    intro idX idX' hId hId' cellX₁ cellX₂ p₁ q₁ q₂ points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂
    have hcommα : Bicategory.whiskerRightIso α (𝟙 X.toSchPseudofunctor) ≪≫ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) =
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) ≪≫ Bicategory.whiskerLeftIso (𝟙 X'.toSchPseudofunctor) α := by
      apply Iso.ext
      exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality α.hom
    have hθ : ∀ n, relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1) n =
        relativeCechSquareAugmentationIso hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
          (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1) n ≪≫
          Bicategory.whiskerLeftIso
            (relativeCechSourceAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n) α := by
      intro n
      have hsrc : (P.transport α β e₂ hcompat).sourceMap = P.sourceMap :=
        congrArg Sigma.fst (transport_sourcePair P α β e₂ hcompat)
      have he₂t : HEq (P.transport α β e₂ hcompat).sourceComm
          (P.sourceComm ≪≫ Bicategory.whiskerLeftIso A'.source.map α) :=
        (Sigma.ext_iff.mp (transport_sourcePair P α β e₂ hcompat)).2
      exact relativeCechSquareAugmentationIso_symm_hom_app_whiskerLeft
        hX.isAlgebraicStack hX'.isAlgebraicStack α α hcommα hsrc P.sourceComm
        (P.transport α β e₂ hcompat).sourceComm he₂t (fun n W => ((relativeCechSquareHasPoints_iff.mp points₁) n W).1)
        (fun n W => ((relativeCechSquareHasPoints_iff.mp points₂) n W).1) n
    have hObj := augmentationIso_object_whiskerLeft hX hX' hS hS' P α β e₂ hcompat points₂ points₁ hθ
    have hPB : (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k).2 ≍
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) α).symm ≪≫
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k).2 := by
      rw [relativeCechSquarePullbackLift_eq, relativeCechSquarePullbackLift_eq]
      apply heq_of_eq
      rw [hObj U]
      exact Iso.trans_assoc _ _ _
    exact hPB

/-- Restriction and composition transports for the factorization condition. -/
private theorem hfac1_aux2
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cellX₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
    let cellX₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
    ∀ {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.2))) (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX' A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.2))) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj p₁ U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack idX hId A.source U V)
    (k' : relativeCechEtaleLift hX'.isAlgebraicStack idX' hId' A'.source W V')
    (l₂ : ((sectionPairFunctor g₂ hX hX').obj V).obj.obj (op V'))
    (hfac₂ : relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
        (Bicategory.whiskerRightIso
          (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₂ ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
              (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₂)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k) =
      relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₂ A'.source
        W V V' k' l₂)
    (l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V'))
    (hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩)
    (hPB : (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k).2 ≍
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) α).symm ≪≫
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k).2),
(relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).1 =
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₁ A'.source
          W V V' k' l₁).1 := by
    intro idX idX' hId hId' cellX₁ cellX₂ p₁ q₁ q₂ points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂ hPB
    have hf1 := congrArg Sigma.fst hfac₂
    have hl2fst : l₂.1 = l₁.1 := congrArg Sigma.fst hl₂
    have hij : (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).1 =
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') g₁ A'.source
          W V V' k' l₁).1 := by
      have hf1' : r.hom.left ≫ ((relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm points₂ U V k)).1 = k'.liftedMap ≫ l₂.1 := by
        have h := hf1
        rw [relativeCechSquareComposeLift_def] at h
        exact h
      rw [relativeCechSquarePullbackLift_fst] at hf1'
      show r.hom.left ≫ ((relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm points₁ U V k)).1 = _
      rw [relativeCechSquareComposeLift_def, relativeCechSquarePullbackLift_fst]
      exact hf1'.trans (congrArg (k'.liftedMap ≫ ·) hl2fst)
    exact hij


set_option backward.isDefEq.respectTransparency false in
/-- Whiskered second-component transport for the factorization condition. -/
private theorem hfac1_aux3
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cellX₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
    let cellX₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
    ∀ {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX' A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          idX' hId' A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          idX hId A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.2))) (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX' A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.2))) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj p₁ U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack idX hId A.source U V)
    (k' : relativeCechEtaleLift hX'.isAlgebraicStack idX' hId' A'.source W V')
    (l₂ : ((sectionPairFunctor g₂ hX hX').obj V).obj.obj (op V'))
    (hfac₂ : relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
        (Bicategory.whiskerRightIso
          (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₂ ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
              (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₂)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k) =
      relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₂ A'.source
        W V V' k' l₂)
    (l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V'))
    (hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩)
    (hPB : (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k).2 ≍
        (Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
            (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) α).symm ≪≫
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k).2),
HEq ((Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source W) α).symm ≪≫
        (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).2)
        ((Bicategory.whiskerLeftIso
          (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source W) α).symm ≪≫
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₁ A'.source
          W V V' k' l₁).2) := by
    intro idX idX' hId hId' cellX₁ cellX₂ p₁ q₁ q₂ points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂ hPB
    have hL := hL_transport (p₁ := p₁) (q₁ := q₁) (q₂ := q₂) hX hX' hS hS' P α β e₂ hcompat points₂ points₁ U W r V k hPB
    have hC := hC_transport (g₁ := g₁) (g₂ := g₂) hX hX' hS' α W V V' k' l₁ l₂ hl₂
    exact HEq.trans hL (HEq.trans (Sigma.ext_iff.mp hfac₂).2 hC.symm)

/-- Factorisation transport along a whisker 2-cell, in first-component
and second-component form. -/
private theorem hfac1_all
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cellX₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
    let cellX₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
    ∀ {p₁ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.2))}
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₁ q₂)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        idX hId A.source n).1.2))) (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) idX' A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        idX' hId' A'.source n).1.2))) (r : W ⟶ SimplicialSpaceEtaleSite.pullbackObj p₁ U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack idX hId A.source U V)
    (k' : relativeCechEtaleLift hX'.isAlgebraicStack idX' hId' A'.source W V')
    (l₂ : ((sectionPairFunctor g₂ hX hX').obj V).obj.obj (op V'))
    (hfac₂ : relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
        (Bicategory.whiskerRightIso
          (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₂ ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
              (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₂)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm points₂ U V k) =
      relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₂ A'.source
        W V V' k' l₂)
    (l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V'))
    (hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩),
(relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).1 =
        (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₁ A'.source
          W V V' k' l₁).1 ∧
    HEq (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack idX' hId' A'.source r
          (Bicategory.whiskerRightIso
            (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack idX' hId' A'.source r) g₁ ≪≫
            associator (HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom)
              (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack idX' hId' A'.source
                (SimplicialSpaceEtaleSite.pullbackObj p₁ U)) g₁)
          (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
            idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
            points₁ U V k)).2 (relativeCechSquareComposeLift hX hX' hX'.isAlgebraicStack idX' hId' g₁ A'.source
          W V V' k' l₁).2 := by
  intro idX idX' hId hId' cellX₁ cellX₂ p₁ q₁ q₂ points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂
  have hPB := hfac1_aux1 hX hX' hS hS' P α β e₂ hcompat points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂
  have hij := hfac1_aux2 hX hX' hS hS' P α β e₂ hcompat points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂ hPB
  have hw2 := hfac1_aux3 hX hX' hS hS' P α β e₂ hcompat points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂ hPB
  exact ⟨hij, heq_of_symm_whiskerLeftIso_trans_heq hij hw2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport along invertible 2-cells preserves compatibility on
representables for the source augmentation square: if `eAug₁` satisfies the
predicate for the first square and `c` is the whiskered two-cell comparison,
then `eAug₁.trans c` (transported along an equality of the two source maps)
satisfies the predicate for the transported square. -/
@[blueprint "relative_dm_cotangent_chart_map_transport_augmentation"]
theorem augmentationOnRepresentables_transport
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cellX₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
    let cellX₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX'
    let η₁ := inducedEtaleRingedToposMorphism g₁ hX hX'
    let η₂ := inducedEtaleRingedToposMorphism g₂ hX hX'
    ∀ {p₁ p₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).2.2))}
    (hp : p₁ = p₂)
    (points₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₂ g₂ cellX₂ A.source A'.source
      (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm p₂ q₂)
    (eAug₁ : Sheaf.RingedToposMorphism.Iso (ε.comp (Ringed p₁)) (η₁.comp ε'))
    (c : Sheaf.RingedToposMorphism.Iso (η₁.comp ε') (η₂.comp ε'))
    (hc1 : c.toGeometricIso.alpha =
      Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha
        ε'.geometric.L)
    (points₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm p₁ q₁)
    (h₁ : relativeCechSquareAugmentationOnRepresentables hX hX'
      hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId' g₁ g₁ cellX₁
      A.source A'.source P.sourceMap P.sourceComm points₁ eAug₁),
    relativeCechSquareAugmentationOnRepresentables hX hX'
      hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId'
      g₂ g₂ cellX₂ A.source A'.source (P.transport α β e₂ hcompat).sourceMap
      (P.transport α β e₂ hcompat).sourceComm
      points₂ (hp ▸ eAug₁.trans c) := by
  intro idX idX' hId hId' cellX₁ cellX₂ ε ε' η₁ η₂ p₁ p₂ q₁ q₂ hp points₂ eAug₁ c hc1
    points₁ h₁
  cases hp
  rw [relativeCechSquareAugmentationOnRepresentables_eq,
    relativeCechSquareAugmentationOnRepresentablesGeom_iff] at h₁ ⊢
  intro U W r V V' k k' l₂ hfac₂
  obtain ⟨βs, hβ, hβgeo⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hX' α
  let l₁ : ((sectionPairFunctor g₁ hX hX').obj V).obj.obj (op V') :=
    (βs.inv.app V).hom.app (op V') l₂
  have hl₂ : l₂ = ⟨l₁.1, l₁.2 ≪≫ Bicategory.whiskerLeftIso V'.v α⟩ := by
    have h1 : (βs.hom.app V).hom.app (op V') l₁ = l₂ := by
      show (βs.hom.app V).hom.app (op V') ((βs.inv.app V).hom.app (op V') l₂) = l₂
      have h := congrArg (fun f => f l₂) (congrArg
        (fun τ : sectionPairFunctor g₂ hX hX' ⟶ sectionPairFunctor g₂ hX hX' =>
          (τ.app V).hom.app (op V')) βs.inv_hom_id)
      exact h
    rw [hβ V V' l₁] at h1
    exact h1.symm
  have key := h₁ U W r V V' k k' l₁ (Sigma.ext_iff.mpr (hfac1_all hX hX' hS hS' P α β e₂ hcompat points₂ points₁ U W r V V' k k' l₂ hfac₂ l₁ hl₂))
  let Q : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
    (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
  refine Eq.trans ?_ (Eq.trans (congrArg
    ((ε'.geometric.L.map
      ((etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha.hom.app Q)).hom.app
        (op W)) key) ?_)
  · have hcompare : ((eAug₁.trans c).toGeometricIso.alpha.hom.app Q) =
        eAug₁.toGeometricIso.alpha.hom.app Q ≫
          ε'.geometric.L.map
            ((etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha.hom.app Q) := by
      rw [Sheaf.RingedToposMorphism.Iso.trans_alpha, hc1]
      rfl
    erw [hcompare, CategoryTheory.Adjunction.homEquiv_naturality_right]
    exact (congrArg (fun φ => (ConcreteCategory.hom φ)
      ((ConcreteCategory.hom
        ((((SimplicialSpaceEtaleSite.ringedToposMorphism p₁
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p₁)).geometric.adj.homEquiv
            (ε.geometric.L.obj Q) (ε'.geometric.L.obj (η₁.geometric.L.obj Q)))
          (eAug₁.toGeometricIso.alpha.hom.app Q)).hom.app (op U)))
        ((ConcreteCategory.hom
          ((relativeCechLiftIdentification hX.isAlgebraicStack idX hId A.source hX V).inv.app
            (op U))) k)))
      ((ε'.geometric.L.map
        ((etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha.hom.app Q)).hom.naturality
          r.op)).symm
  · have hι : (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
          (Type (u + 1))).homEquiv (yoneda.obj V')
          ((sectionPairFunctor g₁ hX hX').obj V)).symm
        (yonedaEquiv.symm l₁) ≫ sectionPairsToEtaleInverseImage hX hX' g₁ V) ≫
        (etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha.hom.app Q =
      ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
          (Type (u + 1))).homEquiv (yoneda.obj V')
          ((sectionPairFunctor g₂ hX hX').obj V)).symm
        (yonedaEquiv.symm l₂) ≫ sectionPairsToEtaleInverseImage hX hX' g₂ V := by
      have hβl : (ConcreteCategory.hom ((βs.hom.app V).hom.app (op V'))) l₁ = l₂ := by
        rw [hβ V V' l₁]; exact hl₂.symm
      have hyon : yonedaEquiv.symm l₂ = yonedaEquiv.symm l₁ ≫ (βs.hom.app V).hom := by
        ext Y f
        simp only [yonedaEquiv_symm_app, NatTrans.comp_app, CategoryTheory.types_comp_apply]
        rw [← hβl]
        exact (congrArg (fun φ => (ConcreteCategory.hom φ) l₁)
          ((βs.hom.app V).hom.naturality f.op)).symm
      have hs : ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
            (Type (u + 1))).homEquiv (yoneda.obj V')
            ((sectionPairFunctor g₂ hX hX').obj V)).symm
          (yonedaEquiv.symm l₂) =
        (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
            (Type (u + 1))).homEquiv (yoneda.obj V')
            ((sectionPairFunctor g₁ hX hX').obj V)).symm
          (yonedaEquiv.symm l₁)) ≫ βs.hom.app V := by
        apply ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
          (Type (u + 1))).homEquiv (yoneda.obj V')
          ((sectionPairFunctor g₂ hX hX').obj V)).injective
        rw [CategoryTheory.Adjunction.homEquiv_naturality_right]
        simp only [Equiv.apply_symm_apply]
        change yonedaEquiv.symm l₂ = yonedaEquiv.symm l₁ ≫ (βs.hom.app V).hom
        exact hyon
      have h3 := congrArg (fun f => f.hom) (congrArg (fun η => η.app V)
        ((uliftYoneda.{u + 1}.lanUnit).naturality βs.hom))
      have hι' : (sectionPairsToEtaleInverseImage hX hX' g₁ V) ≫
            (etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha.hom.app Q =
          (βs.hom.app V) ≫ sectionPairsToEtaleInverseImage hX hX' g₂ V := by
        apply CategoryTheory.Sheaf.hom_ext
        have halpha : (etaleRingedToposTwoCellIso hX hX' α).toGeometricIso.alpha =
            Functor.isoWhiskerLeft
              (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
              (uliftYoneda.{u + 1}.lan.mapIso βs) := by
          rw [hβgeo]
          exact (CategoryTheory.Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
            _).1
        rw [sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq, halpha]
        dsimp only
        simp only [Functor.isoWhiskerLeft_hom, Functor.mapIso_hom]
        simp only [Category.assoc]
        erw [(uliftYoneda.{u + 1}.lan.map βs.hom).naturality
            ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              (Type (u + 1))).unit.app (yoneda.obj V))]
        simp only [CategoryTheory.Functor.id_obj]
        set lanβ' : uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g₁ hX hX') ⟶
            uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g₂ hX hX') :=
          uliftYoneda.{u + 1}.lan.map βs.hom with hlanβ'
        rw [← CategoryTheory.Category.assoc
          ((uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g₁ hX hX')).map
            (uliftYonedaIsoYoneda.{u + 1, u + 1}.hom.app V))
          (lanβ'.app (yoneda.obj V))
          ((uliftYoneda.{u + 1}.lan.obj (sectionPairFunctor g₂ hX hX')).map
            ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              (Type (u + 1))).unit.app (yoneda.obj V)))]
        rw [lanβ'.naturality (uliftYonedaIsoYoneda.{u + 1, u + 1}.hom.app V)]
        simp only [Category.assoc]
        erw [← CategoryTheory.Category.assoc]
        exact congrArg (· ≫ _) h3.symm
      rw [Category.assoc, hι', ← Category.assoc, ← hs]
    refine Eq.trans ?_ (congrArg (fun f =>
      (ConcreteCategory.hom ((ε'.geometric.L.map f).hom.app (op W)))
        ((ConcreteCategory.hom
          ((relativeCechLiftIdentification hX'.isAlgebraicStack idX' hId' A'.source
            hX' V').inv.app (op W))) k')) hι)
    conv_rhs => rw [CategoryTheory.Functor.map_comp]
    rfl

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
