module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.translation_base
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

set_option backward.isDefEq.respectTransparency false in
/-- A marking by the distinguished point of the classifying stack has
base map determined by its source. -/
theorem BT_marking_base (y : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (e : (ΩBT' Tgrp).obj y ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk (𝟙 S)))
    (z : (BT).X.toSchPseudofunctor.CoGrothendieck) (α β : z ⟶ y) : β.base = α.base := by
  have hbase : ((trivialTorsorFunctor Tgrp).obj (Over.mk (𝟙 S))).base = Over.mk (𝟙 S) :=
    (congrArg (fun F => F.obj (Over.mk (𝟙 S))) (trivialTorsorFunctor_forget Tgrp))
  have ht : IsTerminal ((ΩBT' Tgrp).obj y).base := by
    apply IsTerminal.ofIso _ ((Pseudofunctor.CoGrothendieck.forget BG).mapIso e.symm)
    change IsTerminal ((trivialTorsorFunctor Tgrp).obj (Over.mk (𝟙 S))).base
    rw [hbase]
    exact Over.mkIdTerminal
  have hh := ht.hom_ext ((ΩBT' Tgrp).map β).base ((ΩBT' Tgrp).map α).base
  rw [← ΩBT'_map_base_left Tgrp β, ← ΩBT'_map_base_left Tgrp α, hh]

set_option backward.isDefEq.respectTransparency false in
/-- A vertical endomorphism of a trivialized torsor is a translation. -/
theorem BT_vertical_translation (y : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (x : y.base ⟶ S)
    (e : (ΩBT' Tgrp).obj y ≅ (trivialTorsorFunctor Tgrp).obj (Over.mk x))
    (δ : y ⟶ y) (hδ : δ.base = 𝟙 y.base) :
    ∃ g : Over.mk x ⟶ Tgrp.X, (ΩBT' Tgrp).map δ =
      e.hom ≫ trivialTorsorRightTranslation Tgrp g ≫ e.inv := by
  let b := (ΩBT' Tgrp).map δ
  have hb : b.base = 𝟙 _ := by
    apply Over.OverMorphism.ext
    have h := ΩBT'_map_base_left Tgrp δ
    rw [hδ] at h
    apply (cancel_mono (eqToHom y.fiber.2)).mp
    apply (cancel_epi (eqToHom y.fiber.2.symm)).mp
    change eqToHom y.fiber.2.symm ≫ b.base.left ≫ eqToHom y.fiber.2 =
      eqToHom y.fiber.2.symm ≫ 𝟙 _ ≫ eqToHom y.fiber.2
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    exact h
  have hproj : (Pseudofunctor.CoGrothendieck.forget BG).map b = 𝟙 _ := hb
  have hconj : (e.inv ≫ b ≫ e.hom).base = 𝟙 _ := by
    change (Pseudofunctor.CoGrothendieck.forget BG).map (e.inv ≫ b ≫ e.hom) = 𝟙 _
    rw [Functor.map_comp,Functor.map_comp,hproj,Category.id_comp,
      ← Functor.map_comp,e.inv_hom_id,CategoryTheory.Functor.map_id]
  obtain ⟨g,hg,_⟩ := trivialTorsorRightTranslation_existsUnique Tgrp _ hconj
  refine ⟨g,?_⟩
  rw [← hg]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

end CommutativeTrivialTorsor

end HodgeAtoms.Stack
