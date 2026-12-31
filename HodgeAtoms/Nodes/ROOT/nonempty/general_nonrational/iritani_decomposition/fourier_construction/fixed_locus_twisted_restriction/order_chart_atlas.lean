module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_cover
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
/-- The pullback of an étale chart has a smooth atlas locally of finite type over the ground field. -/
@[blueprint "HodgeAtoms.bigJFixed_order_chart_atlas"]
theorem bigJFixed_order_chart_atlas {B Z : StackOver S}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) {U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let W := StackInGroupoids.twoFiberProduct q.left p
    let D : StackOver S := ⟨W, (TauCeti.Stack.twoFiberProduct.fst.{1,0} q.left p).vcomp B.toBase⟩
    ∃ A : SmoothAtlas W.toSchPseudofunctor, LocallyOfFiniteType (D.atlasStr A) := by
  intro W D
  obtain ⟨hb,A₀,-,ha⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff B).mp hB.2.2
  have hf : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack B := ⟨hb,A₀,ha⟩
  obtain ⟨A,-⟩ := (stackBaseChange_locallyOfFiniteType q hf hZ.1.1 p).2
  have he := isRepresentableEtale_twoFiberProduct_fst hp A₀.isSmooth.2.1 q.left
  have hs := compositionRepresentableSmooth A.map _ A.isSmooth (isRepresentableWith_smooth_of_etale he)
  exact ⟨A, chartStr_locallyOfFiniteType B hf _ hs⟩
end HodgeAtoms
