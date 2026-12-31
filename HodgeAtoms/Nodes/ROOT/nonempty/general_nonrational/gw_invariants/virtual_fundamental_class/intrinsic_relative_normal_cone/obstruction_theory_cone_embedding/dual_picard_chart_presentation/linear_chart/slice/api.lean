module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_res
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (R : StructureSheafLinearPicardStack (J.over U) (O.over U)
    Quot(J.over U, O.over U, Sl(O, U, d)))
  (l : QuotientScalarWitness O d.hom L)
  (r : QuotientScalarWitness (O.over U) (Sl(O, U, d)).hom R)
  (g : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (J.over U) _))
  (D : SliceTransportData (d := d)
    (Y := Arr(O.over U, Sl(O, U, d)))
    (fun V s => moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U) (Sl(O, U, d)).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := (ringCatSheaf O).over U)
      (Sl(O, U, d)).hom V s x W p) g)

local notation "G(" V ")" => (g.toStrongTrans.app ⟨op V⟩).toFunctor
local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

local notation "Src(" V ")" =>
  sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom (Over.left V)
local notation "Tgt(" V ")" =>
  sliceQuotientObjects (J.over U) (Arr(O.over U, Sl(O, U, d))).left
    (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom V
local notation "sc(" V ", " s ")" => (sliceTransport_scalarIso O U d L R l r g D V s).choose
variable (hl : QuotientScalarLaws O d.hom L l)
  (hr : QuotientScalarLaws (O.over U) (Sl(O, U, d)).hom R r)

include D in
theorem sliceTransport_underlying :
    HEq g.toStrongTrans (abelianQuotientStackSliceRestriction J (Arr(O, d)).left
      (Arr(O, d)).right (Arr(O, d)).hom U) := by
  suffices ∀ (Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
      (g' : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
        (PicardStackDiagram.ofArrow (J.over U) Y)
        (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
        (quotientPicardRestriction (J.over U) _)),
      (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj Arr(O, d) = Y →
      HEq g' (quotientPicardSliceRestriction J U Arr(O, d)) →
      HEq g'.toStrongTrans (abelianQuotientStackSliceRestriction J (Arr(O, d)).left
        (Arr(O, d)).right (Arr(O, d)).hom U) from this _ g D.base D.transport_heq
  intro Y g' hy hg
  subst Y
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (quotientPicardSliceRestriction_eq J U Arr(O, d))

include hl hr D in
/-- The transport of torsors to the iterated slice is a linear equivalence
for any pair of quotient structures satisfying the scalar laws. -/
theorem quotientPicard_sliceScalarCompatibility_concrete :
    let A := chartPicardRestrictedLinear U Quot(J, O, d) L
    ∃ F : PicardStackMorphism ((Quot(J, O, d)).over U) Quot(J.over U, O.over U, Sl(O, U, d))
        (fun c => A.monoidal c.as.unop) (fun c => R.monoidal c.as.unop)
        (fun c => A.symmetric c.as.unop) (fun c => R.symmetric c.as.unop)
        (fun f => A.restrictionMonoidal f) (fun f => R.restrictionMonoidal f),
      (∀ V : Over U, (F.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility A R F) ∧ F.toStrongTrans = g.toStrongTrans := by
  intro A
  let P := (PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op
  let Q := PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d))
  have mk := mk_picardStackMorphism_of_eq (O.over U) A R
    P.monoidal P.symmetric
    (fun {_ _} f => PicardStackDiagram.reindexTransition (Over.forget U).op
      (quotientPicardRestriction J Arr(O, d)) f)
    Q.monoidal Q.symmetric (fun {_ _} f => quotientPicardRestriction (J.over U)
      Arr(O.over U, Sl(O, U, d)) f)
    (fun V => l.mon V.left) (fun V => l.sym V.left)
    (fun {_ _} f => l.res ((Over.forget U).op.toPseudofunctor.map f))
    r.mon r.sym (fun {_ _} f => r.res f) g (fun V s => sc(V, s))
  obtain ⟨F, hF, he⟩ := mk
    (fun {_ _} f => sliceTransport_scalarRes O U d L R l r g D hl hr f)
    (sliceTransport_scalarOne O U d L R l r g D hl hr)
    (sliceTransport_scalarMul O U d L R l r g D hl hr)
    (sliceTransport_scalarZero O U d L R l r g D hl hr)
    (sliceTransport_scalarUnit O U d L R l r g D hl hr)
  refine ⟨F, fun V => ?_, hF, he⟩
  rw [he]
  exact D.app_isEquivalence V

include hl hr D in
/-- The transport of torsors to the iterated slice is a linear equivalence
for any pair of quotient structures satisfying the scalar laws. -/
theorem quotientPicard_sliceScalarCompatibility_of_laws :
    let A := chartPicardRestrictedLinear U Quot(J, O, d) L
    ∃ F : PicardStackMorphism ((Quot(J, O, d)).over U) Quot(J.over U, O.over U, Sl(O, U, d))
        (fun c => A.monoidal c.as.unop) (fun c => R.monoidal c.as.unop)
        (fun c => A.symmetric c.as.unop) (fun c => R.symmetric c.as.unop)
        (fun f => A.restrictionMonoidal f) (fun f => R.restrictionMonoidal f),
      (∀ V : Over U, (F.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility A R F) := by
  obtain ⟨F, hf, hk, _⟩ := quotientPicard_sliceScalarCompatibility_concrete O U d L R l r g D hl hr
  exact ⟨F, hf, hk⟩

/-- The linear quotient of a differential restricts to the linear
quotient of the differential on the slice. -/
theorem quotientPicard_sliceScalarCompatibility_canonical :
    let L := (moduleQuotient_linearPicard O d.hom).choose
    let R := (moduleQuotient_linearPicard (O.over U) (Sl(O, U, d)).hom).choose
    let A := chartPicardRestrictedLinear U Quot(J, O, d) L
    ∃ F : PicardStackMorphism ((Quot(J, O, d)).over U) Quot(J.over U, O.over U, Sl(O, U, d))
        (fun c => A.monoidal c.as.unop) (fun c => R.monoidal c.as.unop)
        (fun c => A.symmetric c.as.unop) (fun c => R.symmetric c.as.unop)
        (fun f => A.restrictionMonoidal f) (fun f => R.restrictionMonoidal f),
      (∀ V : Over U, (F.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility A R F) ∧
      HEq F.toStrongTrans (abelianQuotientStackSliceRestriction J (Arr(O, d)).left (Arr(O, d)).right
        (Arr(O, d)).hom U) := by
  intro L R
  have hL : QuotientLinearScalarCompatibility O d.hom L := by
    dsimp only [L]
    rw [(moduleQuotient_linearPicard O d.hom).choose_spec.1]
    exact quotientPicardLinear_compatibility O _
  have hR : QuotientLinearScalarCompatibility (O.over U) (Sl(O, U, d)).hom R := by
    dsimp only [R]
    rw [(moduleQuotient_linearPicard (O.over U) (Sl(O, U, d)).hom).choose_spec.1]
    exact quotientPicardLinear_compatibility _ _
  obtain ⟨l, hl⟩ := exists_quotientScalarWitness O d.hom L hL
  obtain ⟨r, hr⟩ := exists_quotientScalarWitness (O.over U) (Sl(O, U, d)).hom R hR
  obtain ⟨g, ⟨D⟩⟩ := exists_moduleSliceTransport U d
  obtain ⟨F, hf, hk, he⟩ := quotientPicard_sliceScalarCompatibility_concrete O U d L R l r g D hl hr
  refine ⟨F, hf, hk, (heq_of_eq he).trans ?_⟩
  exact sliceTransport_underlying O U d g D

/-- The linear quotient of a differential restricts to the linear
quotient of the differential on the slice. -/
theorem quotientPicard_sliceScalarCompatibility :
    let L := (moduleQuotient_linearPicard O d.hom).choose
    let R := (moduleQuotient_linearPicard (O.over U) (Sl(O, U, d)).hom).choose
    let A := chartPicardRestrictedLinear U Quot(J, O, d) L
    ∃ F : PicardStackMorphism ((Quot(J, O, d)).over U) Quot(J.over U, O.over U, Sl(O, U, d))
        (fun c => A.monoidal c.as.unop) (fun c => R.monoidal c.as.unop)
        (fun c => A.symmetric c.as.unop) (fun c => R.symmetric c.as.unop)
        (fun f => A.restrictionMonoidal f) (fun f => R.restrictionMonoidal f),
      (∀ V : Over U, (F.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility A R F) := by
  obtain ⟨F, hf, hk, _⟩ := quotientPicard_sliceScalarCompatibility_canonical O U d
  exact ⟨F, hf, hk⟩

end HodgeAtoms.Stack
