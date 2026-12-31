module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleCoefficientMap_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringedIsoOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api

/-!
# Cotangent maps over a square of thickenings

Restriction of the cotangent map of a lifting square along a morphism of square-zero thickenings.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- Transport of two factorisations of a morphism along isomorphisms of the objects. -/
private theorem factorisation_transport {D D₁ D₂ D₃ : Type*} [Category D] [Category D₁]
    [Category D₂] [Category D₃] {G₁ : D ⥤ D₁} {K₁ : D₁ ⥤ D₃} {G₂ : D ⥤ D₂} {K₂ : D₂ ⥤ D₃}
    {P Q : D ⥤ D₃} (c₁ : P ≅ G₁ ⋙ K₁) (c₂ : Q ≅ G₂ ⋙ K₂) (θ : P ≅ Q)
    {L A : D} (κ : L ⟶ A) {L₁ A₁ : D₁} (κ₁ : L₁ ≅ A₁) {L₂ A₂ : D₂} (κ₂ : L₂ ≅ A₂)
    {L₃ A₃ : D₃} (κ₃ : L₃ ≅ A₃) (d₁ : G₁.obj A ⟶ A₁) (d₁' : K₁.obj A₁ ⟶ A₃)
    (d₂ : G₂.obj A ⟶ A₂) (d₂' : K₂.obj A₂ ⟶ A₃)
    (h : c₁.hom.app A ≫ K₁.map d₁ ≫ d₁' = θ.hom.app A ≫ c₂.hom.app A ≫ K₂.map d₂ ≫ d₂') :
    c₂.inv.app L ≫ θ.inv.app L ≫ c₁.hom.app L ≫ K₁.map (G₁.map κ ≫ d₁ ≫ κ₁.inv) ≫
        K₁.map κ₁.hom ≫ d₁' ≫ κ₃.inv =
      K₂.map (G₂.map κ ≫ d₂ ≫ κ₂.inv) ≫ K₂.map κ₂.hom ≫ d₂' ≫ κ₃.inv := by
  have h₁ : K₁.map (G₁.map κ ≫ d₁ ≫ κ₁.inv) ≫ K₁.map κ₁.hom = K₁.map (G₁.map κ) ≫ K₁.map d₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp]; simp
  have h₂ : K₂.map (G₂.map κ ≫ d₂ ≫ κ₂.inv) ≫ K₂.map κ₂.hom = K₂.map (G₂.map κ) ≫ K₂.map d₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp]; simp
  have n₁ : c₁.hom.app L ≫ K₁.map (G₁.map κ) = P.map κ ≫ c₁.hom.app A :=
    (c₁.hom.naturality κ).symm
  have n₂ : c₂.inv.app L ≫ Q.map κ = K₂.map (G₂.map κ) ≫ c₂.inv.app A :=
    (c₂.inv.naturality κ).symm
  have n₃ : θ.inv.app L ≫ P.map κ = Q.map κ ≫ θ.inv.app A := (θ.inv.naturality κ).symm
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% n₁, reassoc_of% n₃, reassoc_of% n₂]
  have h' := congrArg (fun z => θ.inv.app A ≫ z ≫ κ₃.inv) h
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at h'
  rw [h', Iso.inv_hom_id_app_assoc]

/-- Assembly of the restriction of a class from the restriction of its factors. -/
private theorem restriction_assembly {D D₁ : Type*} [Category D] [Category D₁] (F : D ⥤ D₁)
    {K L L' P₁ P₂ J : D} {K₁ N₁ N₂ N₃ M M' Q₁ Q₂ J₁ : D₁} (x : K ⟶ L) (d : L ⟶ L') (p₁ : L' ⟶ P₁)
    (p₂ : P₁ ⟶ P₂) (p₃ : P₂ ⟶ J) (c : F.obj J ⟶ J₁) (e : F.obj K ≅ K₁) (y : K₁ ⟶ M)
    (u₁ : F.obj L ⟶ N₁) (u₂ : N₁ ⟶ N₂) (u₃ : N₂ ⟶ N₃) (u₄ : N₃ ⟶ M) (d' : M ⟶ M')
    (R : F.obj L' ⟶ M') (q₁ : M' ⟶ Q₁) (q₂ : Q₁ ⟶ Q₂) (q₃ : Q₂ ⟶ J₁)
    (hx : F.map x ≫ u₁ ≫ u₂ ≫ u₃ ≫ u₄ = e.hom ≫ y)
    (hd : u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ d' = F.map d ≫ R)
    (hp : F.map (p₁ ≫ p₂ ≫ p₃) ≫ c = R ≫ q₁ ≫ q₂ ≫ q₃) :
    e.inv ≫ F.map ((x ≫ d ≫ p₁ ≫ p₂) ≫ p₃) ≫ c = (y ≫ d' ≫ q₁ ≫ q₂) ≫ q₃ := by
  rw [Iso.inv_comp_eq]
  have h₁ : F.map (x ≫ d ≫ p₁ ≫ p₂ ≫ p₃) = F.map x ≫ F.map d ≫ F.map (p₁ ≫ p₂ ≫ p₃) := by
    simp only [Functor.map_comp, Category.assoc]
  have h₂ := congrArg (fun z => z ≫ d' ≫ q₁ ≫ q₂ ≫ q₃) hx
  simp only [Category.assoc] at h₂ ⊢
  rw [h₁, Category.assoc, Category.assoc, hp, ← h₂, ← reassoc_of% hd]

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent map of a lifting square, restricted along a square of schemes, is the cotangent map
of the restricted lifting square through any morphism of the targets compatible with the two. -/
theorem dmSquareZeroCotangentMap_comp_eq_comp
    {Y D Z E : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    (hZ : IsDeligneMumford Z) (hE : IsDeligneMumford E)
    {T T' U U' : Scheme.{u}} (i : T ⟶ T') (j : U ⟶ U')
    (q : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (t : Rep T ⟶ Y.toSchPseudofunctor) (h : Rep T' ⟶ D.toSchPseudofunctor)
    (σ : t ≫ q ≅ schemeStackMap i ≫ h)
    (s : Rep U ⟶ Z.toSchPseudofunctor) (k : Rep U' ⟶ E.toSchPseudofunctor)
    (τ : s ≫ r ≅ schemeStackMap j ≫ k)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (n : E.toSchPseudofunctor ⟶ D.toSchPseudofunctor) (ε : m ≫ q ≅ r ≫ n)
    (a : Rep U ⟶ Rep T) (b : Rep U' ⟶ Rep T') (w : a ≫ schemeStackMap i ≅ schemeStackMap j ≫ b)
    (θ : s ≫ m ≅ a ≫ t) (β : k ≫ n ≅ b ≫ h)
    (hθ : Bicategory.whiskerRightIso θ q ≪≫
        (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ σ ≪≫
          (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso w _ ≪≫
          Bicategory.associator _ _ _) =
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ε ≪≫
          (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso τ _ ≪≫
          Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ β)
    (A : RelativeDmCotangentPresentation (X := Y) (S := D) q)
    (A₁ : RelativeDmCotangentPresentation (X := Z) (S := E) r)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (B₁ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))] :
    (dmDerivedPullbackCompIso (X := Y) (Y := schemeStack T) (Z := schemeStack U) t a hY (SchemeDM T) (SchemeDM U)).inv.app
          (dmEtaleCotangentComplex q hY hD) ≫
        (dmEtaleDerivedTwoMorphism (X := Y) (Y := schemeStack U) hY (SchemeDM U) θ).inv.app (dmEtaleCotangentComplex q hY hD) ≫
        (dmDerivedPullbackCompIso (X := Y) (Y := Z) (Z := schemeStack U) m s hY hZ (SchemeDM U)).hom.app
          (dmEtaleCotangentComplex q hY hD) ≫
        (dmStackDerivedPullback (X := Z) (X' := schemeStack U) s hZ (SchemeDM U)).map
          ((dmStackDerivedPullback m hY hZ).map (dmCotangentPresentationIso hY hD q A).hom ≫
            (RelativeDmCotangentDescent hY hZ hD.isAlgebraicStack hE.isAlgebraicStack
              q r m n ε A A₁).val ≫ (dmCotangentPresentationIso hZ hE r A₁).inv) ≫
        dmSquareZeroCotangentMap hZ hE j r s k τ A₁ B₁ =
      (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) a (SchemeDM T) (SchemeDM U)).map
          (dmSquareZeroCotangentMap hY hD i q t h σ A B) ≫
        dmSquareZeroCotangentMap (X := schemeStack T) (S := schemeStack T')
          (SchemeDM T) (SchemeDM T') j (schemeStackMap i) a b w B B₁ := by
  rw [dmSquareZeroCotangentMap_def, dmSquareZeroCotangentMap_def, dmSquareZeroCotangentMap_def]
  exact factorisation_transport
    (dmDerivedPullbackCompIso (X := Y) (Y := Z) (Z := schemeStack U) m s hY hZ (SchemeDM U))
    (dmDerivedPullbackCompIso (X := Y) (Y := schemeStack T) (Z := schemeStack U) t a hY (SchemeDM T) (SchemeDM U))
    (dmEtaleDerivedTwoMorphism (X := Y) (Y := schemeStack U) hY (SchemeDM U) θ)
    (dmCotangentPresentationIso hY hD q A).hom (dmCotangentPresentationIso hZ hE r A₁)
    _ _ _ _ _ _
    (relativeDmCotangentDescent_comp_eq_comp (X := Y) (S := D) (X₁ := Z) (S₁ := E)
      (X₂ := schemeStack T) (S₂ := schemeStack T') (X₃ := schemeStack U) (S₃ := schemeStack U')
      hY hZ (SchemeDM T) (SchemeDM U)
      hD.isAlgebraicStack hE.isAlgebraicStack (SchemeDM T').isAlgebraicStack
      (SchemeDM U').isAlgebraicStack θ β hθ A A₁ B B₁)

set_option backward.isDefEq.respectTransparency false in
/-- For a commutative square of schemes the cotangent map defined through smooth presentations is the
cotangent map of the square of étale ringed topoi. -/
theorem dmSquareZeroCotangentMap_eq_of_scheme_square
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'}
    (w : a ≫ i = j ≫ b)
    (e : (schemeStackMap a ≫ schemeStackMap i : Rep U ⟶ Rep T') =
      (schemeStackMap j ≫ schemeStackMap b : Rep U ⟶ Rep T'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (B₁ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))] :
    dmSquareZeroCotangentMap (X := schemeStack T) (S := schemeStack T')
        (SchemeDM T) (SchemeDM T') j (schemeStackMap i) (schemeStackMap a) (schemeStackMap b)
        (eqToIso e) B B₁ =
      ringedToposCotangentBaseChange (schemeMapToEtaleRingedTopos i)
        (schemeMapToEtaleRingedTopos j) (schemeMapToEtaleRingedTopos b)
        (schemeMapToEtaleRingedTopos a) (squareZeroSchemeEtaleSquare_exists w).choose := by
  rw [dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange]
  congr 1
  apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
  rw [(squareZeroSchemeEtaleSquare_exists w).choose_spec,
    Sheaf.RingedToposMorphism.Iso.trans_alpha, Sheaf.RingedToposMorphism.Iso.trans_alpha,
    ringedToposIsoSymm_alpha, etaleRingedToposTwoCellIso_eqToIso_alpha]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a class with values in the conormal sheaf of a thickening, when the class is the
composite of a morphism `x` with the cotangent map of a lifting square. -/
theorem squareZeroEtaleHomRestriction_cotangentMap
    {Y D Z E : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    (hZ : IsDeligneMumford Z) (hE : IsDeligneMumford E)
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    (ew : (schemeStackMap a ≫ schemeStackMap i : Rep U ⟶ Rep T') =
      (schemeStackMap j ≫ schemeStackMap b : Rep U ⟶ Rep T'))
    (q : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (t : Rep T ⟶ Y.toSchPseudofunctor) (h : Rep T' ⟶ D.toSchPseudofunctor)
    (σ : t ≫ q ≅ schemeStackMap i ≫ h)
    (s : Rep U ⟶ Z.toSchPseudofunctor) (k : Rep U' ⟶ E.toSchPseudofunctor)
    (τ : s ≫ r ≅ schemeStackMap j ≫ k)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (n : E.toSchPseudofunctor ⟶ D.toSchPseudofunctor) (ε : m ≫ q ≅ r ≫ n)
    (θ : s ≫ m ≅ schemeStackMap a ≫ t) (β : k ≫ n ≅ schemeStackMap b ≫ h)
    (hθ : Bicategory.whiskerRightIso θ q ≪≫
        (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ σ ≪≫
          (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (eqToIso ew) _ ≪≫
          Bicategory.associator _ _ _) =
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ε ≪≫
          (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso τ _ ≪≫
          Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ β)
    (A : RelativeDmCotangentPresentation (X := Y) (S := D) q)
    (A₁ : RelativeDmCotangentPresentation (X := Z) (S := E) r)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (B₁ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))]
    {K : DerivedCategory (ModuleSheaves (schemeStack T))}
    {K₁ : DerivedCategory (ModuleSheaves (schemeStack U))}
    (x : K ⟶ (dmStackDerivedPullback (X := Y) (X' := schemeStack T) t hY (SchemeDM T)).obj (dmEtaleCotangentComplex q hY hD))
    (y : K₁ ⟶ (dmStackDerivedPullback (X := Z) (X' := schemeStack U) s hZ (SchemeDM U)).obj (dmEtaleCotangentComplex r hZ hE))
    (e : (Sheaf.ringedToposTotalLeftPullback _ _ (schemeMapToEtaleRingedTopos a)).obj K ≅ K₁)
    (hxy : (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) (schemeStackMap a) (SchemeDM T) (SchemeDM U)).map x ≫
        (dmDerivedPullbackCompIso (X := Y) (Y := schemeStack T) (Z := schemeStack U) t (schemeStackMap a) hY (SchemeDM T) (SchemeDM U)).inv.app
          (dmEtaleCotangentComplex q hY hD) ≫
        (dmEtaleDerivedTwoMorphism (X := Y) (Y := schemeStack U) hY (SchemeDM U) θ).inv.app (dmEtaleCotangentComplex q hY hD) ≫
        (dmDerivedPullbackCompIso (X := Y) (Y := Z) (Z := schemeStack U) m s hY hZ (SchemeDM U)).hom.app
          (dmEtaleCotangentComplex q hY hD) ≫
        (dmStackDerivedPullback (X := Z) (X' := schemeStack U) s hZ (SchemeDM U)).map
          ((dmStackDerivedPullback m hY hZ).map (dmCotangentPresentationIso hY hD q A).hom ≫
            (RelativeDmCotangentDescent hY hZ hD.isAlgebraicStack hE.isAlgebraicStack
              q r m n ε A A₁).val ≫ (dmCotangentPresentationIso hZ hE r A₁).inv) = e.hom ≫ y) :
    squareZeroEtaleHomRestriction hi hj w e (-1)
        ((x ≫ dmSquareZeroCotangentMap hY hD i q t h σ A B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i))) =
      (y ≫ dmSquareZeroCotangentMap hZ hE j r s k τ A₁ B₁ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j)
            (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom) ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j)) := by
  have hcoeff := (squareZeroEtaleCoefficientMap_existsUnique hi hj w).exists.choose_spec
  have hpaste := dmSquareZeroCotangentMap_comp_eq_comp hY hD hZ hE i j q r t h σ s k τ m n ε
    (schemeStackMap a) (schemeStackMap b) (eqToIso ew) θ β hθ A A₁ B B₁
  rw [dmSquareZeroCotangentMap_eq_of_scheme_square w ew B B₁] at hpaste
  rw [squareZeroEtaleHomRestriction_eq]
  exact restriction_assembly _ x _ _ _ _ _ e y _ _ _ _ _ _ _ _ _ hxy hpaste hcoeff

end HodgeAtoms.Stack
