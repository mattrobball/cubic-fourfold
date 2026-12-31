module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_line
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label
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

/-! # The labelled cell of a trivial group quotient under its two maps -/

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

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
/-- The projection of the quotient of a trivial group action to the stack sends the labelled cell
to the identity. -/
theorem trivialActionQuotientProjection_labelledCell
    {S : Scheme.{0}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (F : FppfSliceStack S)
    (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (desc : (stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        F.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F A).X :=
      (stackActionQuotientAtlasMap G F A).left
    ∀ (m : (t.app ⟨op V⟩).toFunctor.obj b ⟶ (t.app ⟨op V⟩).toFunctor.obj b),
      m =
      (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app ⟨a, b, i⟩ →
    let y : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (t.app ⟨op V⟩).toFunctor.obj b⟩
    let mm : y ⟶ y := (Pseudofunctor.CoGrothendieck.ι _ V).map m
    (Pseudofunctor.CoGrothendieck.map (trivialActionQuotientProjection G F desc hd).left).map mm = 𝟙 _ := by
  intro A t m hm
  subst m
  let m : (t.app ⟨op V⟩).toFunctor.obj b ⟶ (t.app ⟨op V⟩).toFunctor.obj b :=
    (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app ⟨a, b, i⟩
  intro y mm
  let P := stackActionQuotientSlicePresentation G F A
  let Z : FppfSliceStack S := ⟨P.1, stackActionQuotient_isStack G F A P.1 P.2.val P.2.property⟩
  let U := b.1.base
  let x : CategoricalPullback ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
    ((OnBase F).toBase.app ⟨op V⟩).toFunctor := ⟨a, b, i⟩
  let g : (yonedaGrp.obj G).obj (op U) := ((yonedaGrp.map e.hom).app (op U)).hom
    (sliceExtensionActionGroupPoint F.property.1 F.property.2 V x)
  have hh := witness_evaluationId G F T e _ _ _ _ Z.property w
  refine (witness_cell_conjugate_label G F T e w V x).elim fun c' hc => ?_
  have h₁ := trivialActionQuotientProjection_map_eq_id_of_label G F desc hd w.quotient hh
  have h₂ := h₁ y mm U g⁻¹ b.1.fiber
  have h₃ := h₂ c'
  have hc' := congrArg (fun n => c'.inv ≫ n ≫ c'.hom)
    (sliceExtensionTotalComparison_map_vertical P.1 m)
  have h₄ := h₃ (hc'.trans hc.2)
  with_reducible exact h₄

end HodgeAtoms
