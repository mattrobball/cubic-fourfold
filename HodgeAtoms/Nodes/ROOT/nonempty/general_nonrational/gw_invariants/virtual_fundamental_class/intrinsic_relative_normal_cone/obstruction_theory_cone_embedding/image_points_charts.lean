module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.lemmaA
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
  {chartModel : CotangentNormalSheafCharts p baseMap}
  {localInclusions : RelativeConeLocalInclusions chartModel}
  {πC : StackInGroupoids.Hom C X} {ι : StackInGroupoids.Hom C chartModel.normal}
  {actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap}

/-- Let `ι : C ⟶ N` realize the descent of the local normal cones of the embedding charts. An
object of the fibre product of `N` with a chart lies in the image of the local cone of the chart
exactly when its first component lies in the image of `ι`. -/
theorem realizesIntrinsicConeDescent.chart_mem_iff
    (h : realizesIntrinsicConeDescent chartModel localInclusions πC ι actC)
    (c : RelativeConeEmbeddingChart p) (T : Scheme.{0})
    (r : (twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.obj ⟨op T⟩) :
    (saturatedImage (localInclusions.j c).φ).prop ⟨op T⟩ r ↔
      (saturatedImage ι).prop ⟨op T⟩
        (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app
          ⟨op T⟩).toFunctor.obj r) := by
  obtain ⟨incl, hincl, hchart, -⟩ := h
  subst hincl
  have he := inverseImage_fst_saturatedImage_eq incl c.toSource (chartModel.ground c)
    (chartModel.baseOver c) (localInclusions.j c) (hchart c)
  rw [← he]
  exact inverseImage_prop_iff _ _ _ _

/-- Let `ι : C ⟶ N` realize the descent of the local normal cones of the embedding charts and let
`d : N ⟶ W` be a morphism of stacks such that `C` is equivalent to a closed substack `V` of `W`
by an equivalence which followed by the inclusion is isomorphic to `ι` followed by `d`. An object
of `W` over a scheme lies in `V` exactly when, étale-locally on the scheme, it is isomorphic to the
image under `d` of an object of `N` which comes from the local cone of an embedding chart. -/
theorem realizesIntrinsicConeDescent.image_mem_iff
    (h : realizesIntrinsicConeDescent chartModel localInclusions πC ι actC)
    {S₀ : Scheme.{0}} (W : StackOver S₀) (V : ClosedSubstack W.X)
    (d : StackInGroupoids.Hom chartModel.normal W.X)
    (e : Bicategory.Equivalence C.toSchPseudofunctor V.toStack.toSchPseudofunctor)
    (comm : Nonempty ((e.hom ≫ (V.inclusionOver W).left :
      C.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≅ ι ≫ d))
    (T : Scheme.{0}) (z : W.X.toSchPseudofunctor.obj ⟨op T⟩) :
    V.objects.prop ⟨op T⟩ z ↔
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ i : R.I₀,
        ∃ (c : RelativeConeEmbeddingChart p)
          (r : (twoFibreProductStack chartModel.projection
            c.toSource).toSchPseudofunctor.obj ⟨op (R.X i)⟩),
          (saturatedImage (localInclusions.j c).φ).prop ⟨op (R.X i)⟩ r ∧
          Nonempty ((d.app ⟨op (R.X i)⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app
                ⟨op (R.X i)⟩).toFunctor.obj r) ≅
            (W.X.toSchPseudofunctor.map (R.f i).op.toLoc).toFunctor.obj z) := by
  constructor
  · intro hz
    obtain ⟨n, hn, ⟨k⟩⟩ := (V.mem_iff_of_equivalence_image W ι d e comm T z).mp hz
    obtain ⟨-, -, -, hloc, -⟩ := id h
    obtain ⟨R, hR⟩ := (hloc T n).mp hn
    refine ⟨R, fun i => ?_⟩
    obtain ⟨c, y, ε, hr⟩ := hR i
    refine ⟨c, ⟨_, y, ε⟩, hr, ⟨?_⟩⟩
    exact ((Cat.Hom.toNatIso (d.naturality (R.f i).op.toLoc)).app n) ≪≫
      (W.X.toSchPseudofunctor.map (R.f i).op.toLoc).toFunctor.mapIso k
  · rintro ⟨R, hR⟩
    refine (HodgeAtoms.IntrinsicConeDescent.ClosedSubstack.prop_iff_of_etaleCover V R z).mpr fun i => ?_
    obtain ⟨c, r, hr, hk⟩ := hR i
    exact (V.mem_iff_of_equivalence_image W ι d e comm (R.X i) _).mpr
      ⟨_, (h.chart_mem_iff c (R.X i) r).mp hr, hk⟩

end HodgeAtoms.Stack
