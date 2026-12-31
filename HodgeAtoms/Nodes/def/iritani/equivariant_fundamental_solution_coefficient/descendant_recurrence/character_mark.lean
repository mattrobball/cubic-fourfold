module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.universal_basis
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.mark_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.translation_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open MonoidalCategory
section
universe u
variable {K : Type u} [Field K] {σ : Type u} [Finite σ]
variable {Tgrp : Grp (Over (Spec (CommRingCat.of K)))}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BT" => quotientStackOver T (Over.mk (𝟙 (Spec (CommRingCat.of K))))
local notation "BG" => quotientSlice T (Over.mk (𝟙 (Spec (CommRingCat.of K))))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice T (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
/-- The vertical translation formula for a character line evaluated on a basis. -/
theorem BT_character_basis_action
    (split : Tgrp ≅ splitTorusOver (Spec (CommRingCat.of K)) σ) (χ : σ →₀ ℤ)
    (y : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (x : y.base ⟶ Spec (CommRingCat.of K))
    (e : (Ω).obj y ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (he : ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (g : Over.mk x ⟶ Tgrp.X)
    (α : y ⟶ y) (hαbase : α.base = 𝟙 y.base)
    (hα : (Ω).map α = e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv) :
    let L := torusCharacterLine split χ
    ∀ i : 𝟙_ y.base.Modules ≅ (L.pullback y).obj,
      L.carrier.val.map α.op (sectionOfUnitHom' L y i.hom) =
        gammaSmul' L (charUnit split χ g).val (sectionOfUnitHom' L y i.hom) := by
  intro L i
  exact carrier_map_sectionOfUnitHom_of_trans_smul (torusCharacterLine split χ)
    α hαbase (charUnit split χ g).val
    (torusCharacterLine_trivial_rightTranslation_action split χ y x e he g α hαbase hα) i.hom

end

set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "BT" => (quotientStackOver (T).X (Over.mk (𝟙 S))).X
set_option quotPrecheck false in
local notation "BG" => quotientSlice (T).X (Over.mk (𝟙 S))
set_option quotPrecheck false in
local notation "tot" => (BT).toSchPseudofunctor.CoGrothendieck
set_option quotPrecheck false in
local notation "split₁" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
set_option quotPrecheck false in
local notation "wt" n:max => Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (n : ℤ)
set_option quotPrecheck false in
local notation "ringB" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf (BT).toSchPseudofunctor (BT).isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- The tautological bases of the character lines detect markings on fields.
On every affine scheme any prescribed unit occurs as a change of marking. -/
theorem BT_character_markings
    (t : StackInGroupoids.Hom (schemeStack S) BT)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison BG).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (hb : ∀ (z : tot) (α β : z ⟶ schemePointObject t), β.base = α.base)
    (hvert : ∀ (y : tot) (x : y.base ⟶ S)
        (e : (sliceExtensionTotalComparison BG).obj y ≅ (trivialTorsorFunctor T).obj (Over.mk x))
        (δ : y ⟶ y), δ.base = 𝟙 y.base → ∃ g : Over.mk x ⟶ (T).X,
        (sliceExtensionTotalComparison BG).map δ =
          e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv)
    (hc : ∀ (R : Type) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S),
      Function.Bijective (fun g : Over.mk x ⟶ (T).X => charUnit split₁ (wt 1) g) ∧
      ∀ (g : Over.mk x ⟶ (T).X) (n : ℤ),
        charUnit split₁ (wt n) g = charUnit split₁ (wt 1) g ^ n) :
    let L := fun n : ℤ => torusCharacterLine split₁ (wt n)
    let d := schemePointObject t
    ∃ τ : ∀ n, (L n).carrier.val.obj (op d),
      (∀ (K : Type) [Field K] (z : (BT).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
        (α : (⟨Spec (CommRingCat.of K),z⟩ : tot) ⟶ d) (n : ℤ),
        (L n).carrier.val.map α.op (τ n) ≠ 0) ∧
      ∀ (R : Type) [CommRing R] (z : (BT).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        let Z : tot := ⟨Spec (CommRingCat.of R),z⟩
        ∀ α : Z ⟶ d,
        let shift := fun (β : Z ⟶ d) (r : Γ(Z.base, ⊤)ˣ) =>
          ∀ n : ℤ, (L n).carrier.val.map β.op (τ n) =
            (show (ringB).obj.obj (op Z) from (r ^ n).val) • (L n).carrier.val.map α.op (τ n)
        (∀ β : Z ⟶ d, ∃ r : Γ(Z.base, ⊤)ˣ, (r = 1 → β = α) ∧ shift β r) ∧
        (∀ r : Γ(Z.base, ⊤)ˣ, ∃ β : Z ⟶ d, shift β r) := by
  intro L d
  have bases := fun n : ℤ => stackLine_universal_basis (Q := BT) (L n) (K := ℂ)
    d.fiber (torusCharacterLine_rank (k := ℂ) (r := 1) (wt n) d)
  let τ := fun n => Classical.choose (bases n)
  have hτ := fun n => Classical.choose_spec (bases n)
  refine ⟨τ,?_,?_⟩
  · intro K _ z α n
    obtain ⟨e,he⟩ := hτ n _ α
    intro h
    exact sectionOfUnitHom'_ne_zero_of_iso (L n) _ (F := K) rfl e
      ((sectionOfUnitHom'_def (L n) _ e.hom).trans (he.symm.trans h))
  intro R _ z Z α shift
  let U := Spec (CommRingCat.of R)
  let x : U ⟶ S := α.base
  let y := (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩
  let Y : tot := ⟨U,y⟩
  let a : Y ⟶ d := (Pseudofunctor.CoGrothendieck.map t).map
    (⟨x,⟨(Category.comp_id x).symm⟩⟩ :
      (⟨U,⟨⟨x⟩⟩⟩ : (schemeStack S).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨S,⟨⟨𝟙 S⟩⟩⟩)
  obtain ⟨e,he⟩ := ht U x
  obtain ⟨hbij,hpow⟩ := hc R x
  let _ := splitTorus_isAffineHom (K := ℂ) 1
  let _ := splitTorus_flat (K := ℂ) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := ℂ) 1
  let Ω := ΩBT' T
  let _ : Ω.IsEquivalence := ΩBT'_isEquivalence T
  have act (δ : Y ⟶ Y) (hδ : δ.base = 𝟙 U) (g : Over.mk x ⟶ (T).X)
      (hg : Ω.map δ = e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv) (n : ℤ) :
      (L n).carrier.val.map δ.op ((L n).carrier.val.map a.op (τ n)) =
        (show (ringB).obj.obj (op Y) from (charUnit split₁ (wt 1) g ^ n).val) •
          (L n).carrier.val.map a.op (τ n) := by
    obtain ⟨i,hi⟩ := hτ n Y a
    have hi' : (L n).carrier.val.map a.op (τ n) = sectionOfUnitHom' (L n) Y i.hom :=
      hi.trans (sectionOfUnitHom'_def (L n) Y i.hom).symm
    rw [hi', ← hpow]
    exact (BT_character_basis_action split₁ (wt n) Y x e he g δ hδ hg i).trans
      (gammaSmul'_def (L n) (charUnit split₁ (wt n) g).val (sectionOfUnitHom' (L n) Y i.hom))
  have main := marked_section_transport (Q := BT) L τ y z a α rfl
  suffices h : (∀ β : Z ⟶ d, β.base = α.base → ∃ r : Γ(Z.base, ⊤)ˣ, (r = 1 → β = α) ∧ shift β r) ∧
      (∀ r : Γ(Z.base, ⊤)ˣ, ∃ β : Z ⟶ d, shift β r) from ⟨fun β => h.1 β (hb Z α β), h.2⟩
  apply main
  · intro δ hδ
    obtain ⟨g,hg⟩ := hvert Y x e δ hδ
    refine ⟨charUnit split₁ (wt 1) g,?_,act δ hδ g hg⟩
    intro h
    have hg1 : g = 1 := hbij.injective (h.trans (charUnit_one (U := Over.mk x) split₁ (wt 1)).symm)
    apply Ω.map_injective
    rw [Ω.map_id]
    refine hg.trans ?_
    rw [hg1, trivialTorsorRightTranslation_one, Category.id_comp, e.hom_inv_id]
  · intro r
    obtain ⟨g,rfl⟩ := hbij.surjective r
    let δ := Ω.preimage (e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv)
    have hδ : δ.base = 𝟙 U := preimage_conj_rightTranslation_base T x e he g
    exact ⟨δ,hδ,act δ hδ g (Ω.map_preimage _)⟩

end HodgeAtoms.Stack
