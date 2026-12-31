module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.restricted_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_conjugation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cell_uniqueness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.torsor_trivialization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.forget_vertical_conjugation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.label_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.label_character
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-! # The labelled cell of a trivial torus quotient under its two maps -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))

/-- A vertical translation on an object of an action quotient acts through the
forgetful morphism on a character line by that character. -/
theorem quotientForget_scalar_of_translation
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (split : G ≅ splitTorusOver S (ULift.{0} (Fin 1))) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (z : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck)
    (u : z ⟶ z) (hu : u.base = 𝟙 _)
    (X₀ : (stackActionQuotientSlicePresentation G F A).1.CoGrothendieck)
    (δ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj z ≅ X₀)
    (hδ : ∃ h, δ.hom.base = eqToHom h)
    (τ : X₀ ⟶ X₀)
    (hμ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map u =
      δ.hom ≫ τ ≫ δ.inv)
    (x : z.base ⟶ S) (hx : Over.mk x = X₀.base) (g : X₀.base ⟶ (G).X) :
    let P := stackActionQuotientSlicePresentation G F A
    let q : StackInGroupoids.Hom (stackActionQuotient G F A).X
        (quotientStackOver (G).X (Over.mk (𝟙 S))).X := (stackActionQuotientForget G F A).left
    let R := P.2.val.functor.obj X₀
    let p : QuotientStackObj (G).X (Over.mk (𝟙 S)) R.base.base := R.base.fiber
    ∀ (s : R.base.base ⟶ p.E) (hs : s ≫ p.π = 𝟙 _),
      (P.2.val.functor.map τ).base = verticalBaseAt G p (pointedTorsorTranslation G p s hs
            (eqToHom (Functor.congr_obj P.2.property X₀) ≫ g)) →
      ∃ hb, bigJFixed_scalar_action (torusCharacterLine split χ)
        ((Pseudofunctor.CoGrothendieck.map q).map u) hb
        (charUnit split χ (eqToHom hx ≫ g)).val := by
  intro P q R p s hs hτr
  obtain ⟨ε₁, ⟨r₁, hε₁⟩, H₁⟩ := stackActionQuotientForget_vertical_conjugation G F A z X₀ δ hδ
  obtain ⟨ε₂, ⟨r₂, hε₂⟩, H₂⟩ := exists_trivialization_translation G
    (splitTorusGroupScheme_mul_comm (k := k)) p s hs
  have h₁ := H₁ u τ hμ
  rw [hτr, H₂] at h₁
  refine ⟨hu, ?_⟩
  have h₂ := torusCharacterLine_scalar_of_translation G split χ _
    ((Pseudofunctor.CoGrothendieck.map q).map u) hu _ _ (ε₁ ≪≫ ε₂)
    ⟨r₁.trans r₂, by
      change ε₁.hom.base ≫ ε₂.hom.base = _
      rw [hε₁, hε₂, eqToHom_trans]⟩
    (h₁.trans
      ((congrArg (ε₁.hom ≫ ·) (Category.assoc ε₂.hom
          (trivialTorsorRightTranslation G _ ≫ ε₂.inv) ε₁.inv)).trans
        ((congrArg (ε₁.hom ≫ ·) (congrArg (ε₂.hom ≫ ·)
            (Category.assoc (trivialTorsorRightTranslation G _) ε₂.inv ε₁.inv))).trans
          (Category.assoc ε₁.hom ε₂.hom
            (trivialTorsorRightTranslation G _ ≫ (ε₂.inv ≫ ε₁.inv))).symm))) x
    (hx.trans (Functor.congr_obj P.2.property X₀).symm)
  rw [eqToHom_trans_assoc] at h₂
  exact h₂

end HodgeAtoms
