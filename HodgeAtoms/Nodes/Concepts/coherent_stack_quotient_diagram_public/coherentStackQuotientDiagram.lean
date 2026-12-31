module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_atlasIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_unitCartesian
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_unitForget
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientComparison
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.isAlgebraicStackOfAtlas
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) {X Y : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
variable {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}






/-- For a smooth affine group scheme of finite presentation, the quotient maps
are representable smooth surjections and the natural equivariant square is 2-Cartesian. -/
@[blueprint "coherent_stack_quotient_diagram"]
theorem coherentStackQuotientDiagram [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (Q : CoherentStackActionQuotient A) (R : CoherentStackActionQuotient B)
    (α : A.action ⟶ B.action)
    (hX : IsDeligneMumford (OnBase X).X) (hY : IsDeligneMumford (OnBase Y).X) :
    let p := (coherentStackQuotientAtlas G Q).left
    let q := (coherentStackQuotientAtlas G R).left
    let f := (coherentActionUnderlyingMap G X A Y B α).left
    let fQ := (coherentStackQuotientMap G Q R α).left
    IsAlgebraicStack (OnBase Q.stack).X ∧ IsAlgebraicStack (OnBase R.stack).X ∧
    IsRepresentableWith (HoldsViaSome @Smooth) p ∧
    IsRepresentableWith (HoldsViaSome @Smooth) q ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p ∧
    IsRepresentableWith (HoldsViaSome @Surjective) q ∧
    IsTwoCartesian f p q fQ := by
  obtain ⟨qA, hA⟩ := exists_identityEvaluationCocone G X A
  obtain ⟨qB, hB⟩ := exists_identityEvaluationCocone G Y B
  obtain ⟨dA, hdA⟩ := torsorQuotientCoconeDescent_id G X Q.stack A Q.quotient
  obtain ⟨dB, hdB⟩ := torsorQuotientCoconeDescent_id G Y R.stack B R.quotient
  obtain ⟨iA⟩ := quotientEvaluation_coconeIso G qA hA Q.stack Q.quotient dA hdA
  obtain ⟨iB⟩ := quotientEvaluation_coconeIso G qB hB R.stack R.quotient dB hdB
  have eA := quotientEvaluation_isFiberwiseEquiv G Q qA dA hdA hA iA
  have eB := quotientEvaluation_isFiberwiseEquiv G R qB dB hdB hB iB
  obtain ⟨w⟩ := coherentStackQuotientMap_comm_concrete G Q R α dA dB hdA hdB
  have outer := isTwoCartesian_of_isFiberwiseEquiv
    (l := (stackActionQuotientMap G X Y A B α).left)
    (r := (coherentStackQuotientMap G Q R α).left) eA eB w.hom.as
    (fun U => by rw [← Pseudofunctor.StrongTrans.isoApp_hom]; infer_instance)
  have inner := quotientEvaluation_unitCartesian G qA qB hA hB α
  obtain ⟨a⟩ := quotientEvaluation_atlasIso G Q qA dA iA
  obtain ⟨b⟩ := quotientEvaluation_atlasIso G R qB dB iB
  have square := isTwoCartesian_of_iso_top_bot a b
    (isTwoCartesian_paste_left outer inner rfl rfl)
  obtain ⟨t, ht, ht'⟩ := quotientEvaluation_unitForget G qB hB
  obtain ⟨hs, hu⟩ := trivialTorsorMap_isRepresentableWith G t ht'
  let PB := stackActionQuotientSlicePresentation G Y B
  let hPB := stackActionQuotient_isStack G Y B PB.1 PB.2.val PB.2.property
  let D : (stackActionQuotient G Y B).X.toSchPseudofunctor ⟶
      (OnBase R.stack).X.toSchPseudofunctor :=
    (StackOver.ofSliceMap hPB.1 R.stack.property.1 hPB.2 R.stack.property.2 dB).left
  have : ∀ z, (D.app z).toFunctor.IsEquivalence :=
    fun z => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 eB z.as.unop
  let E := D.equivalenceOfIsEquivalence
  have qs := isRepresentableWith_of_iso b
    ((isRepresentableWith_vcomp_equivalence_hom_iff _ E _).mp
      (isRepresentableWith_fst_of_isTwoCartesian ht hs))
  have qu := isRepresentableWith_of_iso b
    ((isRepresentableWith_vcomp_equivalence_hom_iff _ E _).mp
      (isRepresentableWith_fst_of_isTwoCartesian ht hu))
  have ps := isRepresentableWith_fst_of_isTwoCartesian square qs
  have pu := isRepresentableWith_fst_of_isTwoCartesian square qu
  exact ⟨coherentStackQuotientAtlas_isAlgebraicStack G Q hX ps pu,
    coherentStackQuotientAtlas_isAlgebraicStack G R hY qs qu, ps, qs, pu, qu,
    isTwoCartesian_swap square⟩

end HodgeAtoms.Stack
