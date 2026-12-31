module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.conormal_atlas_flat_membership

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "St" => StackInGroupoids.toSchPseudofunctor

variable {Base : Scheme.{0}} {X B B' C C' : StackInGroupoids.{0}} {q : StackInGroupoids.Hom X B}
  {p : StackInGroupoids.Hom X B'} {r : St B' ⟶ St B} {pX : StackInGroupoids.Hom X (schemeStack Base)}

set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a smooth map `B' ⟶ B`. A point of the total space of the dual of
the conormal module of an embedding chart of `p` lies in the intrinsic normal cone of `p` exactly when the same
point for the chart of `q` with the same immersion lies in the intrinsic normal cone of `q`. -/
theorem chartPoint_mem_cone_changeBase (hr : ∀ (P : Scheme.{0}) (t : St (schemeStack P) ⟶ St B'),
    IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ r))
    (a : (𝟙 (St X)) ≫ (show St X ⟶ St B from q) ≅ (show St X ⟶ St B' from p) ≫ r)
    {M : CotangentNormalSheafCharts q pX} {M' : CotangentNormalSheafCharts p pX}
    {incl : RelativeConeLocalInclusions M} {incl' : RelativeConeLocalInclusions M'}
    {π : StackInGroupoids.Hom C X} {ι : StackInGroupoids.Hom C M.normal}
    {act : HodgeAtoms.Cones.PointedContractingA1Action X C π pX}
    {π' : StackInGroupoids.Hom C' X} {ι' : StackInGroupoids.Hom C' M'.normal}
    {act' : HodgeAtoms.Cones.PointedContractingA1Action X C' π' pX}
    (h : realizesIntrinsicConeDescent M incl π ι act) (h' : realizesIntrinsicConeDescent M' incl' π' ι' act')
    (c : RelativeConeEmbeddingChart p) (T : Over c.U)
    (t : letI := c.isClosedImmersion
      T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X) :
    letI := c.isClosedImmersion
    (saturatedImage ι).prop ⟨op T.left⟩
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection (c.changeBase hr a).toSource).app ⟨op T.left⟩).toFunctor.obj
          (((M.equivariant (c.changeBase hr a)).φ.app ⟨op T.left⟩).toFunctor.obj
            (((M.atlas (c.changeBase hr a)).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))))) ↔
      (saturatedImage ι').prop ⟨op T.left⟩
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} M'.projection c.toSource).app ⟨op T.left⟩).toFunctor.obj
          (((M'.equivariant c).φ.app ⟨op T.left⟩).toFunctor.obj
            (((M'.atlas c).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))))) := by
  let := c.isClosedImmersion
  let := (c.changeBase hr a).isClosedImmersion
  refine (h.chart_mem_iff (c.changeBase hr a) T.left _).symm.trans ?_
  refine Iff.trans ?_ (h'.chart_mem_iff c T.left _)
  exact (incl.atlas_mem_iff_degreeOne (c.changeBase hr a) T t).trans (incl'.atlas_mem_iff_degreeOne c T t).symm

end HodgeAtoms.Stack
