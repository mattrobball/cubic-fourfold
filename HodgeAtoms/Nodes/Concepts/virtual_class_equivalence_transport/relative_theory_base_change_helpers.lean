module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.composite_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_transport
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.realization_comparison
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_compare
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_same

public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.projection_iso



public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme



theorem eq_inv_comp_of_hom_comp_eq {C : Type*} [Category C] {a b c d e : C}
    (x : a ⟶ b) (u : b ⟶ e) (y : a ≅ c) (z : c ≅ d) (v : d ⟶ e)
    (h : x ≫ u = y.hom ≫ z.hom ≫ v) : v = (z.inv ≫ y.inv ≫ x) ≫ u := by
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc]

/-- T1: the cotangent maps of the four faces of a commutative cube. -/
theorem relativeDmCotangentDescent_cube
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂) :
    (dmDerivedPullbackCompIso π₁ θ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val ≫
        (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val =
      (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback π₂ hM₂ hU₂).map
          (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val ≫
        (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val := by
  refine relativeDmCotangentDescent_comp_eq_comp hM₁ hU₁ hM₂ hU₂ hB₁ hC₁ hB₂ hC₂ cell eC ?_
    P₁ R₁ P₂ R₂
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
        (𝟙 _ ≫ (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _) =
      (𝟙 _ ≫ (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _) ≫
        (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x)
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact hpt T x

/-- T1, in the form used below: the cotangent maps of the four faces of a commutative cube. -/
theorem relativeDmCotangentDescent_cube_pullback
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂) :
    (dmStackDerivedPullback π₂ hM₂ hU₂).map
          (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val ≫
        (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val =
      (((dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
          (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell).symm ≪≫
            dmDerivedPullbackCompIso π₁ θ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) ≫
        (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val := by
  refine (eq_inv_comp_of_hom_comp_eq _ _ ((dmEtaleDerivedTwoMorphism hM₁ hU₂ cell).app _)
    ((dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).app _) _
    (relativeDmCotangentDescent_cube hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ p₂ q₁ q₂
      π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ hpt P₁ P₂ R₁ R₂)).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc, Iso.app_inv]

set_option cleanup.letToHave false in
/-- T2: the differential of the target map along a square of source and base. -/
theorem smoothTargetRelativeDifferential_square_iso
    {Y B : Scheme.{0}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS₁ aS₂ : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {U₁ U₂ C₁ C₂ : StackInGroupoids.{0}} (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (ρ₁ : St U₁ ⟶ St C₁) (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (ρ₂ : St U₂ ⟶ St C₂) (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (a₁ : SmoothAtlas C₁.toSchPseudofunctor) (a₂ : SmoothAtlas C₂.toSchPseudofunctor)
    (h₁ : St C₁ ⟶ St (schemeStack B)) (h₂ : St C₂ ⟶ St (schemeStack B))
    (F₁ : St U₁ ⟶ St (schemeStack Y)) (F₂ : St U₂ ⟶ St (schemeStack Y))
    (eF₁ : F₁ ≫ StMap p ≅ ρ₁ ≫ h₁) (eF₂ : F₂ ≫ StMap p ≅ ρ₂ ≫ h₂)
    (θ : St U₂ ⟶ St U₁) (iC : St C₂ ⟶ St C₁) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hh : iC ≫ h₁ ≅ h₂) (eTarget : θ ≫ F₁ ≅ F₂) :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let J := dmStackDerivedPullback θ hU₁ hU₂
    ∃ α : J.obj ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (Ring[U₁]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F₁ hY hU₁)).obj Ω)) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (Ring[U₂]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ hY hU₂)).obj Ω),
      α.hom ≫ (smoothTargetRelativeDifferential p hY hB aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂ h₂ F₂ eF₂).val =
        J.map (smoothTargetRelativeDifferential p hY hB aS₁ hU₁ hC₁ ρ₁ hρ₁ a₁ h₁ F₁ eF₁).val ≫
          (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ
            (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ a₁)
            (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂)).val := by
  intro pStack Ω J
  let e' : (θ ≫ F₁) ≫ StMap p ≅ ρ₂ ≫ h₂ := Bicategory.whiskerRightIso eTarget (StMap p) ≪≫ eF₂
  obtain ⟨ι, hι⟩ := smoothTargetRelativeDifferential_pullback_along_square p hY hB aS₁ hU₁ hC₁
    ρ₁ hρ₁ a₁ h₁ F₁ eF₁ hU₂ hC₂ ρ₂ hρ₂ a₂ iC θ eρ h₂ hh e'
  obtain ⟨κ, hκ⟩ := smoothTargetRelativeDifferential_source_iso p hY hB aS₁ aS₂ hU₂ hC₂
    ρ₂ hρ₂ a₂ h₂ (θ ≫ F₁) F₂ e' eF₂ eTarget
  exact ⟨ι.symm ≪≫ κ, by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hκ, ← hι, Iso.inv_hom_id_assoc]⟩


/-- Assembly of the comparison, in any two categories. -/
theorem compare_realized_arrows_of_base_change
    {C C' D : Type*} [Category C] [Category C'] [Category D] (G : C ⥤ C') (R : D ⥤ C')
    {Q₁ P₁ E₁ K₁ : C} {Q₂ P₂ E₂ K₂ : C'} {A A' : D}
    (r₁ : Q₁ ⟶ P₁) (r₂ : Q₂ ⟶ P₂) (e₁ : Q₁ ≅ E₁) (e₂ : Q₂ ≅ E₂)
    (p₁ : P₁ ≅ K₁) (p₂ : P₂ ≅ K₂) (φ₁ : E₁ ⟶ K₁) (φ₂ : E₂ ⟶ K₂)
    (h₁ : e₁.hom ≫ φ₁ = r₁ ≫ p₁.hom) (h₂ : e₂.hom ≫ φ₂ = r₂ ≫ p₂.hom)
    (b : G.obj E₁ ⟶ R.obj A) (t : A ⟶ A') (hb : IsIso b) (ht : IsIso t)
    (φ' : R.obj A' ⟶ G.obj K₁) (hbc : G.map φ₁ = b ≫ R.map t ≫ φ')
    (m : G.obj K₁ ⟶ K₂) (hε : ∃ ε : R.obj A' ≅ E₂, ε.hom ≫ φ₂ = φ' ≫ m)
    (d : G.obj P₁ ⟶ P₂) (hd : G.map p₁.hom ≫ m = d ≫ p₂.hom) :
    ∃ c : G.obj Q₁ ≅ Q₂, c.hom ≫ r₂ = G.map r₁ ≫ d := by
  obtain ⟨ε, hε⟩ := hε
  refine ⟨G.mapIso e₁ ≪≫ asIso b ≪≫ R.mapIso (asIso t) ≪≫ ε ≪≫ e₂.symm, ?_⟩
  rw [← cancel_mono p₂.hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Category.assoc]
  rw [← h₂, Iso.inv_hom_id_assoc, hε, ← hd, ← Category.assoc (G.map r₁), ← G.map_comp, ← h₁,
    G.map_comp, hbc]
  simp only [Category.assoc]

/-- Equal presentations give corresponding descended maps. -/
theorem relativeDmCotangentDescent_eqToHom
    {X X' S S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : St X ⟶ St S) (f' : St X' ⟶ St S') (g : St X' ⟶ St X) (h : St S' ⟶ St S)
    (e : g ≫ f ≅ f' ≫ h)
    (A P : RelativeDmCotangentPresentation f) (A' P' : RelativeDmCotangentPresentation f')
    (hA : A = P) (hA' : A' = P')
    (w : A.cotangentObject hX hS = P.cotangentObject hX hS)
    (w' : A'.cotangentObject hX' hS' = P'.cotangentObject hX' hS') :
    (dmStackDerivedPullback g hX hX').map (eqToIso w).hom ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e P P').val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫ (eqToIso w').hom := by
  subst hA
  subst hA'
  simp only [eqToIso_refl, Iso.refl_hom]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end HodgeAtoms.Stack
