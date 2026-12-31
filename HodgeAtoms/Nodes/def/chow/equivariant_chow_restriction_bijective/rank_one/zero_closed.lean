module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Pt" => equivariantChowPoint (k := k) r

/-- The zero section of the character total space is a closed immersion. -/
theorem isClosedImmersion_characterTotSpaceZero (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    Stack.IsClosedImmersion (coherentActionUnderlyingMap Tgrp X.stack X.action
      (equivariantChowCharacterTotSpace X χ).stack (equivariantChowCharacterTotSpace X χ).action
      (equivariantChowCharacterTotSpaceZero X χ)).left := by
  let A := equivariantChowCharacterAffineLine (k := k) χ
  let V : Over S := Over.mk (AffineSpace (ULift (Fin 1)) S ↘ S)
  let P : StackOver S := StackOver.ofSlice (Pt).stack.val (Pt).stack.property.1 (Pt).stack.property.2
  let toP : StackOver.Hom
      (StackOver.ofSlice A.stack.val A.stack.property.1 A.stack.property.2) P :=
    coherentActionUnderlyingMap Tgrp A.stack A.action (Pt).stack (Pt).action
      (equivariantChowToPoint A)
  let Vₛ : StackOver S := ⟨schemeStack V.left, schemeStackMap V.hom⟩
  let Bₛ : StackOver S := ⟨schemeStack S, schemeStackMap (𝟙 S)⟩
  let π : StackOver.Hom Vₛ Bₛ := Over.homMk (schemeStackMap V.hom) (by
    apply strongTrans_eq_of_pt
    intro W x
    change (x.down.as ≫ V.hom) ≫ 𝟙 S = x.down.as ≫ V.hom
    exact Category.comp_id _)
  obtain ⟨eA, heA⟩ := ofSlice_ofPresheaf_equiv_schemeStack V A.stack.property.1 A.stack.property.2
    (equivariantChowCharacterAffineLine_stack_val (k := k) χ)
  obtain ⟨eP, heP⟩ := ofSlice_ofPresheaf_equiv_schemeStack (Over.mk (𝟙 S)) (Pt).stack.property.1
    (Pt).stack.property.2 (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
  let f : StackOver.Hom Vₛ P := CategoryStruct.comp (X := Vₛ.toOver)
    (Y := (StackOver.ofSlice A.stack.val A.stack.property.1 A.stack.property.2).toOver)
    (Z := P.toOver) eA toP
  let g : StackOver.Hom Vₛ P :=
    CategoryStruct.comp (X := Vₛ.toOver) (Y := Bₛ.toOver) (Z := P.toOver) π eP
  obtain ⟨sq⟩ := stackOver_iso_of_target_equiv_base eP heP f g
  have : IsSeparated V.hom :=
    inferInstanceAs (IsSeparated (AffineSpace (ULift (Fin 1)) S ↘ S))
  have hπ : IsRepresentableWith IsSeparatedHom π.left :=
    schemeStackMap_isRepresentableWith_isSeparatedHom V.hom
  have hePi : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eP.left.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨W⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff eP.left).mp heP W
  let E := eP.left.equivalenceOfIsEquivalence
  have hg : IsRepresentableWith IsSeparatedHom (π.left.vcomp eP.left) :=
    isRepresentableWith_postcomp_of_equivalenceData hπ E.hom E.inv E.unit.symm E.counit
  have hP : IsRepresentableWith IsSeparatedHom toP.left :=
    isRepresentableWith_of_equiv_precomp eA.left
      (fun ⟨⟨W⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff eA.left).mp heA W) sq hg
  have hp := isRepresentableWith_fst_of_isTwoCartesian
    (equivariantChowCharacterTotSpace_underlying_isTwoCartesian X χ) hP
  obtain ⟨-, -, -, ⟨i⟩⟩ := equivariantChowCharacterTotSpace_maps_properties X χ
  obtain ⟨j⟩ := coherentActionUnderlyingMap_comp_id_iso Tgrp X.stack.property.1
    (equivariantChowCharacterTotSpace X χ).stack.property.1 X.stack.property.2
    (equivariantChowCharacterTotSpace X χ).stack.property.2 X.action
    (equivariantChowCharacterTotSpace X χ).action _ _ i
  exact isClosedImmersion_of_isSeparated_section_stack j hp

end HodgeAtoms.Stack
