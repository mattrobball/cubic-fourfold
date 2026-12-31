module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)
attribute [local instance] Q_locallySmall


/-- The image in the quotient fibre of the trivialization determined by a section
recovers that section. The test object and cone arrow may be given by equal
but differently presented data. -/
theorem section_heq_of_trivialQuotIsoOfSection {T : Over X}
    (x : S.Q.obj ⟨op T⟩) {W W' : Over T} (e : W = W')
    {p : x.obj.torsor.sheaf.obj.obj (op W)} {p' : x.obj.torsor.sheaf.obj.obj (op W')}
    {c : W.left ⟶ S.H} {c' : W'.left ⟶ S.H} (ec : HEq c c')
    {hc : S.jB W.left c = x.obj.toB W p} {hc' : S.jB W'.left c' = x.obj.toB W' p'}
    (h : HEq ((S.fibFunctor W.left).map (S.trivialQuotIsoOfSection x W p c hc).hom)
      ((S.fibFunctor W'.left).map (S.trivialQuotIsoOfSection x W' p' c' hc').hom)) :
    HEq p p' := by
  subst W'
  obtain rfl := eq_of_heq ec
  have he := S.fibFunctor_map_injective W.left (eq_of_heq h)
  have hp := S.trivialQuotIsoOfSection_apply_one x W p c hc
  rw [he] at hp
  exact heq_of_eq (hp.symm.trans (S.trivialQuotIsoOfSection_apply_one x W p' c hc'))

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
