module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection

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

variable {X : Scheme.{0}}

attribute [local instance] Q_locallySmall

/-- Every morphism from the trivial quotient object is induced by the section
obtained by evaluating its torsor map at the unit. -/
lemma exists_section_of_trivial_quot_hom (S : ConeQuotientSetup X) {T₀ : Over X}
    (x : S.Q.obj ⟨op T₀⟩) (W : Over T₀) (c : W.left ⟶ S.H)
    (q : S.trivialQuotObj W.left c ⟶ (S.Q.map W.hom.op.toLoc).toFunctor.obj x) :
    ∃ (p : x.obj.torsor.sheaf.obj.obj (op W)) (hc : S.jB W.left c = x.obj.toB W p),
      (S.trivialQuotIsoOfSection x W p c hc).hom = q := by
  let W1 : Over W.left := Over.mk (𝟙 W.left)
  let J := (Scheme.fppfTopology.over X).over W.left
  let G := (abelianSheafToGrpSheaf J).obj (S.A.over W.left)
  let u := (S.trivialQuotObjTriv W.left c).iso.hom.hom.hom.app (op W1) (1 : G.obj.obj (op W1))
  let p : x.obj.torsor.sheaf.obj.obj (op W) := q.hom.toIso.hom.hom.hom.app (op W1) u
  have hc : S.jB W.left c = x.obj.toB W p := by
    refine Eq.trans ?_ (q.hom.compatible W1 u).symm
    have ht := (S.trivialQuotObjTriv W.left c).toB_eq W1 0
    rw [ofAdd_zero, map_one, map_zero, zero_add] at ht
    refine Eq.trans ?_ ht.symm
    exact (congrArg (S.jB W.left) (Category.id_comp c)).symm.trans (S.jB_comp (𝟙 W.left) c)
  refine ⟨p, hc, ?_⟩
  apply ObjectProperty.hom_ext
  apply QuotientIso.ext
  apply Iso.ext
  have hcov : J.CoversTop (fun _ : PUnit.{1} => W1) := by
    intro V
    refine J.superset_covering ?_ (J.top_mem V)
    intro Z _ _
    exact ⟨PUnit.unit, ⟨Over.homMk Z.hom (Category.comp_id Z.hom)⟩⟩
  refine Sheaf.Torsor.hom_ext_of_coversTop hcov (fun _ => u) fun _ => ?_
  exact S.trivialQuotIsoOfSection_apply_one x W p c hc

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
