module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonal_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomology_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_homology_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_etale_diagonal_structure_map
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

/-!
# The diagonal comparison and a square of Deligne-Mumford stacks

The comparison of the degree zero cotangent cohomology of an unramified `q` with the degree `-1`
cotangent cohomology of its diagonal is compatible with squares.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)
set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

/-- An equation of maps of sheaves of rings `g^*l ≫ a = b ≫ l'`, evaluated on pulled back sections. -/
private theorem pulledBackSections_eq_of_square {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    (g : GeometricMorphism J K) {B P : Sheaf J CommRingCat.{u + 1}} {B' P' : Sheaf K CommRingCat.{u + 1}}
    {l : B ⟶ P} {a : (ringedInverseImage g).obj P ⟶ P'} {b : (ringedInverseImage g).obj B ⟶ B'}
    {l' : B' ⟶ P'} (h : (ringedInverseImage g).map l ≫ a = b ≫ l') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (x : B.obj.obj (op V)) :
    cotangentPulledBackRingSections g a p (l.hom.app (op V) x) =
      l'.hom.app (op U) (cotangentPulledBackRingSections g b p x) :=
  (congrArg (fun k => k x) (cotangentPulledBackRingSections_precomp g l a V U p)).symm.trans
    ((congrArg (fun k => cotangentPulledBackRingSections g k p x) h).trans
      (cotangentPulledBackRingSections_comp g b l' V U p x))

section Square

variable {W₁ V₁ W₂ V₂ : StackInGroupoids.{u}}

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

/-- **Base change of the diagonal comparison for Deligne-Mumford stacks.** Let `(m, v)` be a square from
`q₂` to `q₁` and `(m, n)` a square from the diagonal of `q₂` to that of `q₁`, compatible with both
projections. The comparisons for `q₁` and `q₂` commute with the cotangent maps of the two squares. -/
theorem dmEtaleDiagonalHomologyIso_baseChange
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
    (c : n ≫ (Fst q₁) ≅ (Fst q₂) ≫ m) (c' : n ≫ (Snd q₁) ≅ (Snd q₂) ≫ m)
    (θ : m ≫ StackDiagonal q₁ ≅ StackDiagonal q₂ ≫ n)
    (H : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Fst q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Fst q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ (Fst q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Fst q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c)
    (H' : Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Snd q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Snd q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ (Snd q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Snd q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W₁)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W₂)))] :
    (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hW₁ hW₂)
          (dmEtaleCotangentComplex (X := W₁) (S := V₁) q₁ hW₁ hV₁) 0
          (ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism q₁ hV₁ hW₁))).inv ≫
        (DerivedCategory.homologyFunctor _ 0).map
          (ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism q₁ hV₁ hW₁)
            (inducedEtaleRingedToposMorphism q₂ hV₂ hW₂) (inducedEtaleRingedToposMorphism v hV₁ hV₂)
            (inducedEtaleRingedToposMorphism m hW₁ hW₂)
            SquareCell[V₁, W₁, V₂, W₂; q₁, m, v, q₂, e; hV₁, hW₁, hV₂, hW₂]) ≫
        (dmEtaleDiagonalHomologyIso hW₂ hV₂ q₂ hq₂ hD₂).hom =
      (modulePullback _ _ (inducedEtaleRingedToposMorphism m hW₁ hW₂)).map
          (dmEtaleDiagonalHomologyIso hW₁ hV₁ q₁ hq₁ hD₁).hom ≫
        (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hW₁ hW₂)
          (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁)
            hW₁ hD₁) (-1) (dmEtaleDiagonalCotangent_isLE hW₁ q₁ hq₁ hD₁)).inv ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (ringedToposCotangentBaseChange
            (inducedEtaleRingedToposMorphism (X := twoFibreProductStack q₁ q₁) (X' := W₁)
              (StackDiagonal q₁) hD₁ hW₁)
            (inducedEtaleRingedToposMorphism (X := twoFibreProductStack q₂ q₂) (X' := W₂)
              (StackDiagonal q₂) hD₂ hW₂)
            (inducedEtaleRingedToposMorphism (X := twoFibreProductStack q₁ q₁)
              (X' := twoFibreProductStack q₂ q₂) n hD₁ hD₂)
            (inducedEtaleRingedToposMorphism m hW₁ hW₂)
            SquareCell[(twoFibreProductStack q₁ q₁), W₁, (twoFibreProductStack q₂ q₂), W₂; (StackDiagonal q₁), m, n,
              (StackDiagonal q₂), θ; hD₁, hW₁, hD₂, hW₂]) := by
  have hsurj : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism
      (X := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hD₁ hW₁).structureMap := dmEtaleDiagonalStructureMap_isLocallySurjective hW₁ q₁ hq₁ hD₁
  obtain ⟨-, hdet⟩ := dmEtaleDiagonal_derivations hW₁ hV₁ hD₁ q₁ _ _
    (stackTwoFibreProductCartesianCell_isTwoCartesian q₁ q₁) (StackDiagonal q₁)
    (CellFst W₁ V₁ q₁) (CellSnd W₁ V₁ q₁)
  rw [dmEtaleDiagonalHomologyIso_def, dmEtaleDiagonalHomologyIso_def]
  rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def]
  have hl := squareRingMap_comp_section (D₁ := twoFibreProductStack q₁ q₁)
    (D₂ := twoFibreProductStack q₂ q₂) hW₁ hD₁ hW₂ hD₂ (StackDiagonal q₁) (Fst q₁)
    (CellFst W₁ V₁ q₁) (StackDiagonal q₂) (Fst q₂) (CellFst W₂ V₂ q₂) m n θ c H
  have hr := squareRingMap_comp_section (D₁ := twoFibreProductStack q₁ q₁)
    (D₂ := twoFibreProductStack q₂ q₂) hW₁ hD₁ hW₂ hD₂ (StackDiagonal q₁) (Snd q₁)
    (CellSnd W₁ V₁ q₁) (StackDiagonal q₂) (Snd q₂) (CellSnd W₂ V₂ q₂) m n θ c' H'
  exact ringedToposDiagonalHomology_baseChange (inducedEtaleRingedToposMorphism q₁ hV₁ hW₁).structureMap
    (inducedEtaleRingedToposMorphism q₂ hV₂ hW₂).structureMap
    (inducedEtaleRingedToposMorphism m hW₁ hW₂) _ _
    (dmEtaleStructureSection hW₁ hD₁ (StackDiagonal q₁) (Fst q₁) (CellFst W₁ V₁ q₁))
    (dmEtaleStructureSection hW₁ hD₁ (StackDiagonal q₁) (Snd q₁) (CellSnd W₁ V₁ q₁))
    (inducedEtaleRingedToposMorphism (X := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hD₁ hW₁).structureMap
    (dmEtaleStructureSection hW₂ hD₂ (StackDiagonal q₂) (Fst q₂) (CellFst W₂ V₂ q₂))
    (dmEtaleStructureSection hW₂ hD₂ (StackDiagonal q₂) (Snd q₂) (CellSnd W₂ V₂ q₂))
    (inducedEtaleRingedToposMorphism (X := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hD₂ hW₂).structureMap
    _ _ _ _
    (dmEtaleStructureSection_comp_structureMap hW₁ hD₁ _ _ _)
    (dmEtaleStructureSection_comp_structureMap hW₁ hD₁ _ _ _) hdet _ _
    (dmEtaleDiagonalHomology_existsUnique hW₁ hV₁ q₁ hq₁ hD₁).exists.choose_spec
    (dmEtaleDiagonalHomology_existsUnique hW₂ hV₂ q₂ hq₂ hD₂).exists.choose_spec
    (pulledBackSections_eq_of_square _ hl) (pulledBackSections_eq_of_square _ hr)

end Square

end HodgeAtoms.Stack
