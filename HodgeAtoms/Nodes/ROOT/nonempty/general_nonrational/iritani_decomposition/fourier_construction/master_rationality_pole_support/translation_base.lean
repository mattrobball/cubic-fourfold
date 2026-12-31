module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.two_cartesian_torus_action
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section CommutativeTrivialTorsor

variable {S : Scheme.{u}} (Tgrp : Grp (Over S))
  [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Tgrp.X
local notation "BG" => quotientSlice T (Over.mk (𝟙 S))
local notation "BT" => quotientStackOver T (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison BG

/-- `sliceExtensionTotalComparison BG` typed directly on `(BT).X.toSchPseudofunctor.CoGrothendieck`.
This is a transparent abbreviation because it is a pure renaming of
`sliceExtensionTotalComparison BG` at its native type. -/
abbrev ΩBT' : (BT).X.toSchPseudofunctor.CoGrothendieck ⥤ (BG).CoGrothendieck :=
  sliceExtensionTotalComparison BG

omit [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
lemma ΩBT'_isEquivalence : (ΩBT' Tgrp).IsEquivalence :=
  sliceExtensionTotalComparison_isEquivalence BG

omit [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
lemma ΩBT'_map_base_left {y' y : (BT).X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    eqToHom y'.fiber.2.symm ≫ ((ΩBT' Tgrp).map f).base.left ≫ eqToHom y.fiber.2 = f.base :=
  sliceExtensionTotalComparison_map_base_left BG f

set_option backward.isDefEq.respectTransparency false in
/-- Helper: for any `e : ΩBT' ⟨U, z⟩ ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x)` over `eqToHom h`,
the preimage of `e.hom ≫ R_g ≫ e.inv` in `BT.CoGrothendieck` has base `𝟙 U`. -/
lemma preimage_conj_rightTranslation_base {U : Scheme.{u}}
    {z : (BT).X.toSchPseudofunctor.obj ⟨op U⟩}
    (x : U ⟶ S)
    (e : (ΩBT' Tgrp).obj ⟨U, z⟩ ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (he : ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (g : Over.mk x ⟶ Tgrp.X) :
    letI : (ΩBT' Tgrp).IsEquivalence := ΩBT'_isEquivalence Tgrp
    ((ΩBT' Tgrp).preimage
      (e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv)).base = 𝟙 U := by
  let _ : (ΩBT' Tgrp).IsEquivalence := ΩBT'_isEquivalence Tgrp
  obtain ⟨h, hh⟩ := he
  let α := (ΩBT' Tgrp).preimage (e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv)
  have hmap : (ΩBT' Tgrp).map α = e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv :=
    (ΩBT' Tgrp).map_preimage _
  have hbase_left := ΩBT'_map_base_left Tgrp α
  have hproj_inv : (totalProj BG).map e.inv = eqToHom h.symm := by
    have hcomp : (totalProj BG).map e.hom ≫ (totalProj BG).map e.inv = 𝟙 _ := by
      rw [← (totalProj BG).map_comp, e.hom_inv_id, (totalProj BG).map_id]
    rw [hh] at hcomp
    have h2 := congrArg (eqToHom h.symm ≫ ·) hcomp
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h2
    exact h2
  have hproj : ((ΩBT' Tgrp).map α).base.left = 𝟙 _ := by
    change (totalProj BG).map ((ΩBT' Tgrp).map α) = 𝟙 _
    rw [hmap, (totalProj BG).map_comp, (totalProj BG).map_comp, hh, hproj_inv]
    have hR : (totalProj BG).map (trivialTorsorRightTranslation Tgrp g) = 𝟙 _ :=
      congrArg CommaMorphism.left (trivialTorsorRightTranslation_base Tgrp g)
    rw [hR, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [hproj] at hbase_left
  have hcancel := congrArg
    (fun f => eqToHom (⟨U, z⟩ : (BT).X.toSchPseudofunctor.CoGrothendieck).fiber.2.symm ≫ f)
    (Category.id_comp (eqToHom (⟨U, z⟩ : (BT).X.toSchPseudofunctor.CoGrothendieck).fiber.2))
  have hunit : eqToHom (⟨U, z⟩ : (BT).X.toSchPseudofunctor.CoGrothendieck).fiber.2.symm ≫
      eqToHom (⟨U, z⟩ : (BT).X.toSchPseudofunctor.CoGrothendieck).fiber.2 = 𝟙 U := by
    rw [eqToHom_trans, eqToHom_refl]
  exact hbase_left.symm.trans (hcancel.trans hunit)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: for any two trivializations `e₁, e₂` of `ΩBT' ⟨U, z⟩` over `Over.mk x` whose base
projections are `eqToHom`, conjugation of `trivialTorsorRightTranslation Tgrp g` is independent
of the choice of trivialization when `Tgrp.X` is commutative. -/
lemma conj_rightTranslation_indep [IsCommMonObj Tgrp.X] {U : Scheme.{u}}
    {z : (BT).X.toSchPseudofunctor.obj ⟨op U⟩} (x : U ⟶ S)
    (e₁ e₂ : (ΩBT' Tgrp).obj ⟨U, z⟩ ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (he₁ : ∃ h₁, (totalProj BG).map e₁.hom = eqToHom h₁)
    (he₂ : ∃ h₂, (totalProj BG).map e₂.hom = eqToHom h₂)
    (g : Over.mk x ⟶ Tgrp.X) :
    e₁.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e₁.inv =
      e₂.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e₂.inv := by
  obtain ⟨h₁, hh₁⟩ := he₁
  obtain ⟨h₂, hh₂⟩ := he₂
  let ψ : (trivialTorsorFunctor Tgrp).obj (Over.mk x) ⟶
      (trivialTorsorFunctor Tgrp).obj (Over.mk x) := e₁.inv ≫ e₂.hom
  have hψ_left : ψ.base.left = 𝟙 _ := by
    have hinv₁ : (totalProj BG).map e₁.inv = eqToHom h₁.symm := by
      have hc : (totalProj BG).map e₁.hom ≫ (totalProj BG).map e₁.inv = 𝟙 _ := by
        rw [← (totalProj BG).map_comp, e₁.hom_inv_id, (totalProj BG).map_id]
      rw [hh₁] at hc
      have h' := congrArg (eqToHom h₁.symm ≫ ·) hc
      rwa [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
    change (totalProj BG).map (e₁.inv ≫ e₂.hom) = 𝟙 _
    rw [(totalProj BG).map_comp, hinv₁, hh₂, eqToHom_trans, eqToHom_refl]
  have hbase : ((trivialTorsorFunctor Tgrp).obj (Over.mk x)).base = Over.mk x :=
    congrArg (fun F => F.obj (Over.mk x)) (trivialTorsorFunctor_forget Tgrp)
  have hψ_base : ψ.base =
      eqToHom hbase ≫ 𝟙 (Over.mk x) ≫ eqToHom hbase.symm := by
    apply Over.OverMorphism.ext
    rw [hψ_left]
    simp
  have hcomm := trivialTorsorRightTranslation_comm_of_comm Tgrp (𝟙 (Over.mk x)) ψ hψ_base g
  rw [Category.id_comp] at hcomm
  calc e₁.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e₁.inv
      = e₁.hom ≫ (trivialTorsorRightTranslation Tgrp g ≫ (e₁.inv ≫ e₂.hom)) ≫ e₂.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = e₁.hom ≫ (ψ ≫ trivialTorsorRightTranslation Tgrp g) ≫ e₂.inv := by
          dsimp only [ψ]
          rw [hcomm]
    _ = e₂.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e₂.inv := by
          dsimp only [ψ]
          simp only [Category.assoc]
          rw [← Category.assoc (e₁.hom), Iso.hom_inv_id, Category.id_comp]

end CommutativeTrivialTorsor

end HodgeAtoms.Stack
