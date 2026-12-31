module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_thickening_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_homology_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.top_homology_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_top_homology_square

/-!
# Restriction of the difference class of two lifts

The difference class is obtained from the cotangent map of the square of the pair of lifts to the relative
diagonal, through the top homology. It is compatible with morphisms of square-zero thickenings.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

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

set_option hygiene false in
set_option quotPrecheck false in
/-- The universal data of the diagonal. -/
local notation "DiagonalData" W:max V:max q:max =>
  (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := StackInGroupoids.toSchPseudofunctor W) (G := StackInGroupoids.toSchPseudofunctor V)
    (H := StackInGroupoids.toSchPseudofunctor W) q q (StackInGroupoids.toSchPseudofunctor W)).1
      (𝟙 (StackInGroupoids.toSchPseudofunctor W)) (𝟙 (StackInGroupoids.toSchPseudofunctor W))
        (Iso.refl (𝟙 (StackInGroupoids.toSchPseudofunctor W) ≫ q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the first projection. -/
local notation "CellFst" W:max V:max q:max => Exists.choose (Exists.choose_spec (DiagonalData W V q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the second projection. -/
local notation "CellSnd" W:max V:max q:max =>
  Exists.choose (Exists.choose_spec (Exists.choose_spec (DiagonalData W V q)))

set_option quotPrecheck false in
/-- The comparison of ringed topoi given by a 2-commutative square of stacks `h ≫ f ≅ k ≫ g`. -/
local notation "SquareCell[" s₁ "," y₁ "," s₂ "," y₂ ";" k₁ "," k₂ "," k₃ "," k₄ "," k₅ ";" d₁ "," d₂ "," d₃ "," d₄ "]" =>
  RingedToposMorphism.Iso.trans
    (ringedToposIsoSymm (etaleRingedToposCompositionIso (X := s₁) (Y := y₁) (Z := y₂) k₁ k₂ d₁ d₂ d₄))
    (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso (X := s₁) (Y := y₂) d₁ d₄ k₅)
      (etaleRingedToposCompositionIso (X := s₁) (Y := s₂) (Z := y₂) k₃ k₄ d₁ d₃ d₄))

/-- The identity 2-cell gives the identity comparison of derived pullbacks. -/
private theorem twoMorphism_refl_inv {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)] [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (K : DerivedCategory (ModuleSheaves X)) :
    (dmEtaleDerivedTwoMorphism hX hY (Iso.refl f)).inv.app K = 𝟙 _ := by
  have h := (dmEtaleDerivedTwoMorphism hX hY (Iso.refl f)).inv_hom_id_app K
  rw [dmEtaleDerivedTwoMorphism_refl_app] at h
  exact (Category.comp_id _).symm.trans h

/-- The value on the top homology of a transported class. -/
private theorem transport_value {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M] {K D : DerivedCategory M}
    (hK : K.IsLE 0) (hD : D.IsLE (-1))
    (E : (DerivedCategory.homologyFunctor M 0).obj K ≅ (DerivedCategory.homologyFunctor M (-1)).obj D) {I : M}
    (α : D ⟶ ((DerivedCategory.singleFunctor M 0).obj I)⟦(1 : ℤ)⟧) {P Q R : M}
    (x : (DerivedCategory.homologyFunctor M 0).obj K ⟶ P) (p : P ≅ Q) (q : Q ≅ R)
    (r : (DerivedCategory.homologyFunctor M (-1)).obj D ≅ R) (hE : E.hom = x ≫ (p ≪≫ q ≪≫ r.symm).hom) :
    homologyToSingleAddEquiv K 0 hK I (derivedCotangentDifferenceTransport K D hK hD E I α) =
      x ≫ p.hom ≫ q.hom ≫ r.inv ≫ homologyToSingleAddEquiv D (-1) hD I
        (α ≫ ((DerivedCategory.singleFunctors M).shiftIso 1 (-1) 0 (by simp)).hom.app I) := by
  rw [derivedCotangentDifferenceTransport_def, AddEquiv.apply_symm_apply, hE]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Removing the identities in the restriction of the class of a pair. -/
private theorem pair_clean {D D₁ : Type*} [Category D] [Category D₁] (F : D ⥤ D₁) {k l l' : D} {a₁ a₂ a₃ a₄ a₅ : D₁}
    {b₁ b₂ : D₁} (p : k ⟶ l) (h : l ⟶ l') (c : F.obj l' ⟶ b₁) (r : b₁ ⟶ b₂) (x₁ : F.obj k ⟶ a₁) (x₂ : a₁ ⟶ a₂)
    (x₃ : a₂ ⟶ a₃) (x₄ : a₃ ⟶ a₄) (p₁ : a₄ ⟶ a₅) (h₁ : a₅ ⟶ b₂)
    (H : (Iso.refl (F.obj k)).inv ≫ F.map ((𝟙 k ≫ p) ≫ h) ≫ c ≫ r = ((x₁ ≫ x₂ ≫ x₃ ≫ x₄) ≫ p₁) ≫ h₁) :
    F.map (p ≫ h) ≫ c ≫ r = (x₁ ≫ x₂ ≫ x₃) ≫ x₄ ≫ p₁ ≫ h₁ := by
  rw [Iso.refl_inv, Category.id_comp, Category.id_comp] at H
  simpa only [Category.assoc] using H

/-- Bracketing of a composite of five maps. -/
private theorem bracket_five {C : Type*} [Category C] {a b c d e f g : C} (x : a ⟶ b) (k₁ : b ⟶ c) (k₂ : c ⟶ d)
    (k₃ : d ⟶ e) (y : e ⟶ f) (z : a ⟶ g) (w : g ⟶ f) (h : x ≫ k₁ ≫ k₂ ≫ k₃ ≫ y = z ≫ w) :
    x ≫ (k₁ ≫ k₂ ≫ k₃) ≫ y = z ≫ w := by
  simpa only [Category.assoc] using h

/-- The descended cotangent map of a square, read on the cotangent complexes of the ringed topoi, is the base
change map of the square of ringed topoi. -/
private theorem descent_eq_baseChange {X₁ S₁ X₂ S₂ : StackInGroupoids.{u}}
    (hX₁ : IsDeligneMumford X₁) (hS₁ : IsDeligneMumford S₁) (hX₂ : IsDeligneMumford X₂) (hS₂ : IsDeligneMumford S₂)
    (f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor) (f₂ : X₂.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor)
    (g : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor) (h : S₂.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor)
    (e : g ≫ f₁ ≅ f₂ ≫ h) (A₁ : RelativeDmCotangentPresentation f₁) (A₂ : RelativeDmCotangentPresentation f₂)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X₁)] [HasDerivedCategory.{u + 1} (ModuleSheaves X₂)] :
    (dmStackDerivedPullback g hX₁ hX₂).map (dmCotangentPresentationIso hX₁ hS₁ f₁ A₁).hom ≫
        (RelativeDmCotangentDescent hX₁ hX₂ hS₁.isAlgebraicStack hS₂.isAlgebraicStack f₁ f₂ g h e A₁ A₂).val ≫
          (dmCotangentPresentationIso hX₂ hS₂ f₂ A₂).inv =
      ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f₁ hS₁ hX₁)
        (inducedEtaleRingedToposMorphism f₂ hS₂ hX₂) (inducedEtaleRingedToposMorphism h hS₁ hS₂)
        (inducedEtaleRingedToposMorphism g hX₁ hX₂) SquareCell[S₁, X₁, S₂, X₂; f₁, g, h, f₂, e; hS₁, hX₁, hS₂, hX₂] := by
  have h₁ := dmCotangentPresentationIso_naturality hX₁ hS₁ hX₂ hS₂ (Iso.refl g) e A₁ A₂
  have he : Bicategory.whiskerRightIso (Iso.refl g).symm f₁ ≪≫ e = e := by
    apply Iso.ext
    exact (congrArg (· ≫ e.hom) (Bicategory.id_whiskerRight g f₁)).trans (Category.id_comp _)
  have h₂ := h₁.trans (congrArg (fun z => ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f₁ hS₁ hX₁)
        (inducedEtaleRingedToposMorphism f₂ hS₂ hX₂) (inducedEtaleRingedToposMorphism h hS₁ hS₂)
        (inducedEtaleRingedToposMorphism g hX₁ hX₂) SquareCell[S₁, X₁, S₂, X₂; f₁, g, h, f₂, z; hS₁, hX₁, hS₂, hX₂]) he)
  refine Eq.trans ?_ h₂
  refine congrArg ((dmStackDerivedPullback g hX₁ hX₂).map (dmCotangentPresentationIso hX₁ hS₁ f₁ A₁).hom ≫ ·) ?_
  exact ((congrArg (· ≫ _) (twoMorphism_refl_inv hX₁ hX₂ g _)).trans (Category.id_comp _)).symm

variable {W₁ V₁ W₂ V₂ : StackInGroupoids.{u}}

/-- A morphism between the target lifting problems need not induce an
isomorphism on test complexes. If the cotangent square factors through
a map f, restriction of the first difference factors through f as well. -/
theorem affineObstruction_difference_factor
    (hW₁ : IsDeligneMumford W₁) (hV₁ : IsDeligneMumford V₁)
    (hW₂ : IsDeligneMumford W₂) (hV₂ : IsDeligneMumford V₂)
    (q₁ : W₁.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) (hq₁ : HasSeparatedUnramifiedDiagonal q₁)
    (hD₁ : IsDeligneMumford (twoFibreProductStack q₁ q₁))
    (q₂ : W₂.toSchPseudofunctor ⟶ V₂.toSchPseudofunctor) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor)
    (v : V₂.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (n : (twoFibreProductStack q₂ q₂).toSchPseudofunctor ⟶
      (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
    (c : n ≫ (Fst q₁) ≅ (Fst q₂) ≫ m) (c' : n ≫ (Snd q₁) ≅ (Snd q₂) ≫ m) :
    let δ₁ : StackInGroupoids.Hom W₁ (twoFibreProductStack q₁ q₁) := StackDiagonal q₁
    let δ₂ : StackInGroupoids.Hom W₂ (twoFibreProductStack q₂ q₂) := StackDiagonal q₂
    ∀ (ε : m ≫ δ₁ ≅ δ₂ ≫ n)
    (H : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Fst q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Fst q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Fst q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Fst q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c)
    (H' : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Snd q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Snd q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Snd q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Snd q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c')
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    (ew : (schemeStackMap a ≫ schemeStackMap i : Rep U ⟶ Rep T') =
      (schemeStackMap j ≫ schemeStackMap b : Rep U ⟶ Rep T'))
    (t : Rep T ⟶ W₁.toSchPseudofunctor) (k₁ : Rep T' ⟶ (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
    (σ₁ : t ≫ δ₁ ≅ schemeStackMap i ≫ k₁)
    (s : Rep U ⟶ W₂.toSchPseudofunctor) (k₂ : Rep U' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ δ₂ ≅ schemeStackMap j ≫ k₂)
    (Θ : s ≫ m ≅ schemeStackMap a ≫ t) (β : k₂ ≫ n ≅ schemeStackMap b ≫ k₁)
    (hβ : TwoCellCubeCommutes (B := SchPseudofunctor.{u}) ε (eqToIso ew) σ₁ σ₂ Θ β)
    (C₁ : RelativeDmCotangentPresentation (X := W₁) (S := V₁) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := V₂) q₂)
    (A₁ : RelativeDmCotangentPresentation (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁))
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (B₁ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U') (schemeStackMap j))
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₁)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₂)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))]
    {K : DerivedCategory (ModuleSheaves (schemeStack T))} (hK : K.IsLE 0)
    {K₁ : DerivedCategory (ModuleSheaves (schemeStack U))} (hK₁ : K₁.IsLE 0)
    {K₂ : DerivedCategory (ModuleSheaves (schemeStack U))} (hK₂ : K₂.IsLE 0)
    (f : K₁ ⟶ K₂)
    (x : K ⟶ (dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex q₁ hW₁ hV₁))
    (y : K₂ ⟶ (dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex q₂ hW₂ hV₂))
    (eK : (Sheaf.ringedToposTotalLeftPullback _ _ (schemeMapToEtaleRingedTopos a)).obj K ≅ K₁)
    (hxy : (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) (schemeStackMap a) (SchemeDM T) (SchemeDM U)).map x ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := schemeStack T) (Z := schemeStack U) t (schemeStackMap a) hW₁ (SchemeDM T) (SchemeDM U)).inv.app
          (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmEtaleDerivedTwoMorphism (X := W₁) (Y := schemeStack U) hW₁ (SchemeDM U) Θ).inv.app (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := W₂) (Z := schemeStack U) m s hW₁ hW₂ (SchemeDM U)).hom.app
          (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).map
          ((dmStackDerivedPullback m hW₁ hW₂).map (dmCotangentPresentationIso (X := W₁) (S := V₁) hW₁ hV₁ q₁ C₁).hom ≫
            (RelativeDmCotangentDescent (X := W₁) (S := V₁) (X' := W₂) (S' := V₂) hW₁ hW₂ hV₁.isAlgebraicStack hV₂.isAlgebraicStack
              q₁ q₂ m v e C₁ C₂).val ≫ (dmCotangentPresentationIso (X := W₂) (S := V₂) hW₂ hV₂ q₂ C₂).inv) = eK.hom ≫ f ≫ y)
    (hΔ : ((dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁)).IsLE (-1))
    (hΔ₁ : ((dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1))
    (E : (DerivedCategory.homologyFunctor _ 0).obj K ≅ (DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁)))
    (hE : E.hom = (DerivedCategory.homologyFunctor _ 0).map x ≫
      (dmEtaleTestDiagonalHomologyIso (W := W₁) (V := V₁) hW₁ hV₁ q₁ hq₁ hD₁ t).hom)
    (E₁ : (DerivedCategory.homologyFunctor _ 0).obj K₂ ≅ (DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)))
    (hE₁ : E₁.hom = (DerivedCategory.homologyFunctor _ 0).map y ≫
      (dmEtaleTestDiagonalHomologyIso (W := W₂) (V := V₂) hW₂ hV₂ q₂ hq₂ hD₂ s).hom),
    squareZeroEtaleHomRestriction hi hj w eK 0
        (derivedCotangentDifferenceTransport K _ hK hΔ E (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i))
          (dmSquareZeroCotangentMap (X := W₁) (S := twoFibreProductStack q₁ q₁) hW₁ hD₁ i (StackDiagonal q₁) t k₁ σ₁ A₁ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom)) =
      f ≫ derivedCotangentDifferenceTransport K₂ _ hK₂ hΔ₁ E₁ (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j))
        (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ j (StackDiagonal q₂) s k₂ σ₂ A₂ B₁ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j)
            (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom) := by
  intro δ₁ δ₂ ε H H' T T' U U' i j hi hj a b w ew t k₁ σ₁ s k₂ σ₂ Θ β hβ C₁ C₂ A₁ A₂ B B₁ _ _ _ _
    K hK K₁ hK₁ K₂ hK₂ f x y eK hxy hΔ hΔ₁ E hE E₁ hE₁
  obtain ⟨κ, hκ⟩ := dmDerivedPullback_topHomology_square (X := W₁) (Y := schemeStack T) (Z := W₂)
    (V := schemeStack U) hW₁ (SchemeDM T) hW₂ (SchemeDM U) t (schemeStackMap a) m s Θ
  have hL₁ := ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism q₁ hV₁ hW₁)
  have hL₂ := ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism q₂ hV₂ hW₂)
  have hΔ' := dmEtaleDiagonalCotangent_isLE hW₁ q₁ hq₁ hD₁
  have hΔ₁' := dmEtaleDiagonalCotangent_isLE hW₂ q₂ hq₂ hD₂
  have htL := (derivedPullbackTopHomology_isIso (inducedEtaleRingedToposMorphism (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T))
    (dmEtaleCotangentComplex q₁ hW₁ hV₁) 0 hL₁).choose
  have hmL := (derivedPullbackTopHomology_isIso (inducedEtaleRingedToposMorphism m hW₁ hW₂) (dmEtaleCotangentComplex q₁ hW₁ hV₁) 0 hL₁).choose
  have hmD := (derivedPullbackTopHomology_isIso (inducedEtaleRingedToposMorphism m hW₁ hW₂) (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁) (-1) hΔ').choose
  -- the comparison of the two diagonals, for the descended cotangent maps
  have N := dmEtaleDiagonalHomologyIso_baseChange hW₁ hV₁ hW₂ hV₂ q₁ hq₁ hD₁ q₂ hq₂ hD₂ m v e n c c' ε H H'
  have h₁ := descent_eq_baseChange hW₁ hV₁ hW₂ hV₂ q₁ q₂ m v e C₁ C₂
  have h₂ := descent_eq_baseChange (S₁ := twoFibreProductStack q₁ q₁) (S₂ := twoFibreProductStack q₂ q₂) hW₁ hD₁ hW₂ hD₂
      (StackDiagonal q₁) (StackDiagonal q₂) m n ε A₁ A₂
  have hN := (congrArg (fun z => (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hW₁ hW₂)
          (dmEtaleCotangentComplex q₁ hW₁ hV₁) 0 hL₁).inv ≫ (DerivedCategory.homologyFunctor _ 0).map z ≫
        (dmEtaleDiagonalHomologyIso hW₂ hV₂ q₂ hq₂ hD₂).hom) h₁).trans (N.trans
    (congrArg (fun z => (modulePullback _ _ (inducedEtaleRingedToposMorphism m hW₁ hW₂)).map
          (dmEtaleDiagonalHomologyIso hW₁ hV₁ q₁ hq₁ hD₁).hom ≫
        (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hW₁ hW₂) (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁) (-1) hΔ').inv ≫
        (DerivedCategory.homologyFunctor _ (-1)).map z) h₂).symm)
  -- the restriction of the class of the pair
  have hpr := squareZeroEtaleHomRestriction_cotangentMap (Y := W₁) (D := twoFibreProductStack q₁ q₁) (Z := W₂)
    (E := twoFibreProductStack q₂ q₂) hW₁ hD₁ hW₂ hD₂ hi hj w ew (StackDiagonal q₁) (StackDiagonal q₂) t k₁ σ₁ s k₂ σ₂
    m n ε Θ β ((twoCellCubeCommutes_iff ε (eqToIso ew) σ₁ σ₂ Θ β).mp hβ) A₁ A₂ B B₁ (𝟙 _)
      ((dmDerivedPullbackCompIso (X := W₁) (Y := schemeStack T) (Z := schemeStack U) t (schemeStackMap a) hW₁ (SchemeDM T) (SchemeDM U)).inv.app
          (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁) ≫
        (dmEtaleDerivedTwoMorphism (X := W₁) (Y := schemeStack U) hW₁ (SchemeDM U) Θ).inv.app (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁) ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := W₂) (Z := schemeStack U) m s hW₁ hW₂ (SchemeDM U)).hom.app
          (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁) ≫
        (dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).map
          ((dmStackDerivedPullback m hW₁ hW₂).map (dmCotangentPresentationIso (X := W₁) (S := (twoFibreProductStack q₁ q₁)) hW₁ hD₁ (StackDiagonal q₁) A₁).hom ≫
            (RelativeDmCotangentDescent (X := W₁) (S := (twoFibreProductStack q₁ q₁)) (X' := W₂) (S' := (twoFibreProductStack q₂ q₂)) hW₁ hW₂ hD₁.isAlgebraicStack hD₂.isAlgebraicStack
              (StackDiagonal q₁) (StackDiagonal q₂) m n ε A₁ A₂).val ≫ (dmCotangentPresentationIso (X := W₂) (S := (twoFibreProductStack q₂ q₂)) hW₂ hD₂ (StackDiagonal q₂) A₂).inv)) (Iso.refl _)
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _))
  refine (squareZeroEtaleHomRestriction_eq hi hj w eK 0 _).trans ?_
  have hpr' := pair_clean _ _ _ _ _ _ _ _ _ _ _ ((squareZeroEtaleHomRestriction_eq hi hj w _ (-1) _).symm.trans hpr)
  have v₁ := transport_value hK hΔ E (dmSquareZeroCotangentMap (X := W₁) (S := twoFibreProductStack q₁ q₁) hW₁ hD₁ i (StackDiagonal q₁) t k₁ σ₁ A₁ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) _ _
    ((modulePullback _ _ (inducedEtaleRingedToposMorphism (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T))).mapIso
      (dmEtaleDiagonalHomologyIso hW₁ hV₁ q₁ hq₁ hD₁)) _
    (hE.trans (congrArg (fun z => (DerivedCategory.homologyFunctor _ 0).map x ≫ Iso.hom z)
      (dmEtaleTestDiagonalHomologyIso_def hW₁ hV₁ q₁ hq₁ hD₁ t)))
  have v₂ := transport_value hK₂ hΔ₁ E₁ (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ j (StackDiagonal q₂) s k₂ σ₂ A₂ B₁ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j)
            (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom) _ _
    ((modulePullback _ _ (inducedEtaleRingedToposMorphism (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U))).mapIso
      (dmEtaleDiagonalHomologyIso hW₂ hV₂ q₂ hq₂ hD₂)) _
    (hE₁.trans (congrArg (fun z => (DerivedCategory.homologyFunctor _ 0).map y ≫ Iso.hom z)
      (dmEtaleTestDiagonalHomologyIso_def hW₂ hV₂ q₂ hq₂ hD₂ s)))
  refine topHomologyClass_restriction _ _ _ _ κ hL₁ hΔ' hL₂ hΔ₁' htL hΔ hmL hmD hΔ₁ _ _ _ _ hN _ _
    (hκ 0 _ hL₁ htL hmL) (hκ (-1) _ hΔ' hΔ hmD) hK hK₁ x (f ≫ y) eK (bracket_five _ _ _ _ _ _ _ hxy) _ _ _ hpr' _ _ v₁ ?_
  rw [homologyToSingleAddEquiv_comp hK₂ hK₁, v₂]
  erw [(DerivedCategory.homologyFunctor _ 0).map_comp f y, Category.assoc ((DerivedCategory.homologyFunctor _ 0).map f)]
  rfl

/-- **The difference class of two lifts is compatible with morphisms of thickenings.** The squares `σ₁`, `σ₂` to
the relative diagonals of `q₁` and `q₂` are compared by the cell `β`, and the classes are transported to the test
complexes `K`, `K₁` through the top homology. -/
theorem squareZeroDifferenceClass_restriction
    (hW₁ : IsDeligneMumford W₁) (hV₁ : IsDeligneMumford V₁)
    (hW₂ : IsDeligneMumford W₂) (hV₂ : IsDeligneMumford V₂)
    (q₁ : W₁.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) (hq₁ : HasSeparatedUnramifiedDiagonal q₁)
    (hD₁ : IsDeligneMumford (twoFibreProductStack q₁ q₁))
    (q₂ : W₂.toSchPseudofunctor ⟶ V₂.toSchPseudofunctor) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor)
    (v : V₂.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (n : (twoFibreProductStack q₂ q₂).toSchPseudofunctor ⟶
      (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
    (c : n ≫ (Fst q₁) ≅ (Fst q₂) ≫ m) (c' : n ≫ (Snd q₁) ≅ (Snd q₂) ≫ m) :
    let δ₁ : StackInGroupoids.Hom W₁ (twoFibreProductStack q₁ q₁) := StackDiagonal q₁
    let δ₂ : StackInGroupoids.Hom W₂ (twoFibreProductStack q₂ q₂) := StackDiagonal q₂
    ∀ (ε : m ≫ δ₁ ≅ δ₂ ≫ n)
    (H : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Fst q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Fst q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Fst q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Fst q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c)
    (H' : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Snd q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Snd q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε (Snd q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Snd q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c')
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    (ew : (schemeStackMap a ≫ schemeStackMap i : Rep U ⟶ Rep T') =
      (schemeStackMap j ≫ schemeStackMap b : Rep U ⟶ Rep T'))
    (t : Rep T ⟶ W₁.toSchPseudofunctor) (k₁ : Rep T' ⟶ (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
    (σ₁ : t ≫ δ₁ ≅ schemeStackMap i ≫ k₁)
    (s : Rep U ⟶ W₂.toSchPseudofunctor) (k₂ : Rep U' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ δ₂ ≅ schemeStackMap j ≫ k₂)
    (Θ : s ≫ m ≅ schemeStackMap a ≫ t) (β : k₂ ≫ n ≅ schemeStackMap b ≫ k₁)
    (hβ : TwoCellCubeCommutes (B := SchPseudofunctor.{u}) ε (eqToIso ew) σ₁ σ₂ Θ β)
    (C₁ : RelativeDmCotangentPresentation (X := W₁) (S := V₁) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := V₂) q₂)
    (A₁ : RelativeDmCotangentPresentation (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁))
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (B₁ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U') (schemeStackMap j))
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₁)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₂)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))]
    {K : DerivedCategory (ModuleSheaves (schemeStack T))} (hK : K.IsLE 0)
    {K₁ : DerivedCategory (ModuleSheaves (schemeStack U))} (hK₁ : K₁.IsLE 0)
    (x : K ⟶ (dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex q₁ hW₁ hV₁))
    (y : K₁ ⟶ (dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex q₂ hW₂ hV₂))
    (eK : (Sheaf.ringedToposTotalLeftPullback _ _ (schemeMapToEtaleRingedTopos a)).obj K ≅ K₁)
    (hxy : (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) (schemeStackMap a) (SchemeDM T) (SchemeDM U)).map x ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := schemeStack T) (Z := schemeStack U) t (schemeStackMap a) hW₁ (SchemeDM T) (SchemeDM U)).inv.app
          (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmEtaleDerivedTwoMorphism (X := W₁) (Y := schemeStack U) hW₁ (SchemeDM U) Θ).inv.app (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := W₂) (Z := schemeStack U) m s hW₁ hW₂ (SchemeDM U)).hom.app
          (dmEtaleCotangentComplex q₁ hW₁ hV₁) ≫
        (dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).map
          ((dmStackDerivedPullback m hW₁ hW₂).map (dmCotangentPresentationIso (X := W₁) (S := V₁) hW₁ hV₁ q₁ C₁).hom ≫
            (RelativeDmCotangentDescent (X := W₁) (S := V₁) (X' := W₂) (S' := V₂) hW₁ hW₂ hV₁.isAlgebraicStack hV₂.isAlgebraicStack
              q₁ q₂ m v e C₁ C₂).val ≫ (dmCotangentPresentationIso (X := W₂) (S := V₂) hW₂ hV₂ q₂ C₂).inv) = eK.hom ≫ y)
    (hΔ : ((dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁)).IsLE (-1))
    (hΔ₁ : ((dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1))
    (E : (DerivedCategory.homologyFunctor _ 0).obj K ≅ (DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback (X := W₁) (X' := schemeStack T) t hW₁ (SchemeDM T)).obj (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁)))
    (hE : E.hom = (DerivedCategory.homologyFunctor _ 0).map x ≫
      (dmEtaleTestDiagonalHomologyIso (W := W₁) (V := V₁) hW₁ hV₁ q₁ hq₁ hD₁ t).hom)
    (E₁ : (DerivedCategory.homologyFunctor _ 0).obj K₁ ≅ (DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback (X := W₂) (X' := schemeStack U) s hW₂ (SchemeDM U)).obj (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)))
    (hE₁ : E₁.hom = (DerivedCategory.homologyFunctor _ 0).map y ≫
      (dmEtaleTestDiagonalHomologyIso (W := W₂) (V := V₂) hW₂ hV₂ q₂ hq₂ hD₂ s).hom),
    squareZeroEtaleHomRestriction hi hj w eK 0
        (derivedCotangentDifferenceTransport K _ hK hΔ E (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i))
          (dmSquareZeroCotangentMap (X := W₁) (S := twoFibreProductStack q₁ q₁) hW₁ hD₁ i (StackDiagonal q₁) t k₁ σ₁ A₁ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom)) =
      derivedCotangentDifferenceTransport K₁ _ hK₁ hΔ₁ E₁ (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j))
        (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ j (StackDiagonal q₂) s k₂ σ₂ A₂ B₁ ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j)
            (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom) := by
  intro δ₁ δ₂ ε H H' T T' U U' i j hi hj a b w ew t k₁ σ₁ s k₂ σ₂ Θ β hβ C₁ C₂ A₁ A₂ B B₁ _ _ _ _
    K hK K₁ hK₁ x y eK hxy hΔ hΔ₁ E hE E₁ hE₁
  have h := affineObstruction_difference_factor hW₁ hV₁ hW₂ hV₂ q₁ hq₁ hD₁ q₂ hq₂ hD₂
    m v e n c c' ε H H' hi hj w ew t k₁ σ₁ s k₂ σ₂ Θ β hβ C₁ C₂ A₁ A₂ B B₁
    hK hK₁ hK₁ (𝟙 K₁) x y eK (by rw [Category.id_comp]; exact hxy) hΔ hΔ₁ E hE E₁ hE₁
  exact h.trans (Category.id_comp _)

end HodgeAtoms.Stack
