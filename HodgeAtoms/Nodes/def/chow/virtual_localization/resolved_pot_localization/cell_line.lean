module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_scalar_translation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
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
attribute [local irreducible] stackActionQuotientSlicePresentation

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))

/-- The automorphism of the atlas point given by the labelled cell at a label. -/
abbrev labelledCellArrow (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (w : StackActionQuotientLabelledCellWitness
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F A).X :=
      (stackActionQuotientAtlasMap G F A).left
    (t.app ⟨op V⟩).toFunctor.obj b ⟶ (t.app ⟨op V⟩).toFunctor.obj b :=
  (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app ⟨a, b, i⟩

/-- The classifying map of the quotient of a trivial torus action sends the labelled cell to an
arrow which acts on each character line by the value of the character at the inverse label. -/
theorem stackActionQuotientForget_labelledCell_scalar
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (w : StackActionQuotientLabelledCellWitness
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (split : G ≅ splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1)))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b)
    (x : V ⟶ Spec (CommRingCat.of k)) (hx : Over.mk x = b.1.base) :
    let q : StackInGroupoids.Hom
        (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X
        (quotientStackOver (G).X (Over.mk (𝟙 S))).X :=
      (stackActionQuotientForget G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    let g : b.1.base ⟶ (G).X := (((yonedaGrp.map e.hom).app (op b.1.base)).hom
      (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹
    ∃ hb, bigJFixed_scalar_action (torusCharacterLine split χ)
      ((Pseudofunctor.CoGrothendieck.map q).map
        ((Pseudofunctor.CoGrothendieck.ι _ V).map (labelledCellArrow F T e w V b a i))) hb
      (charUnit split χ (eqToHom hx ≫ g)).val := by
  intro q g
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let P := stackActionQuotientSlicePresentation G F A
  let m := labelledCellArrow F T e w V b a i
  let z : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V, ((stackActionQuotientAtlasMap G F A).left.app ⟨op V⟩).toFunctor.obj b⟩
  let u : z ⟶ z := (Pseudofunctor.CoGrothendieck.ι _ V).map m
  refine (splitTorus_labelled_cell_translation F T e).elim fun d h => ?_
  refine (h.2 V b).elim fun s hs => hs.elim fun hπ H => ?_
  refine (H g).elim fun τ hτ => ?_
  let δ := d.app (⟨V, b⟩ : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
  let X₀ : P.1.CoGrothendieck := ⟨b.1.base,
    ((stackActionQuotient_unit_marked_exists G F A).choose.app ⟨op b.1.base⟩).toFunctor.obj
      b.1.fiber⟩
  have hcell : m.val ≫ δ.hom = δ.hom ≫ τ := hτ.2.2 w a i rfl
  have hμ : (sliceExtensionTotalComparison P.1).map u = δ.hom ≫ τ ≫ δ.inv := by
    have hcomp := congrArg (fun n => n ≫ δ.hom) (sliceExtensionTotalComparison_map_vertical P.1 m)
    exact ((Iso.eq_comp_inv δ).mpr (hcomp.trans hcell)).trans (Category.assoc δ.hom τ δ.inv)
  have ht := quotientForget_scalar_of_translation F A split χ z u rfl X₀ δ
    (h.1 ⟨V, b⟩).1 τ hμ x hx g
  refine ht s hπ ?_
  with_reducible exact hτ.2.1

end HodgeAtoms
