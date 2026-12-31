module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_associated_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- On a connected test lifting to the principal bundle, the relative
stable family comes from a stable family of a single integral degree. -/
theorem verticalConnectedChart (W : SmoothProjectiveComplexVariety)
    {G U B V : Over S} [ConnectedSpace V.left]
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ W.over ⟶ W.over} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) (u : V ⟶ U)
    {y : V.left ⟶ B.left} (hy : y = u.left ≫ π.left)
    {n : ℕ} (z : MarkedMapObject Y.hom y n) (hz : z.of.obj.IsStableMap) :
    ∃ (d : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
      (x : MarkedMapObject W.structureMap V.hom n),
      (degreeStableMapProperty W n d).prop ⟨op V⟩ x ∧
      ∃ k : z.of.obj.curve.total ≅ x.of.obj.curve.total,
        k.hom ≫ x.of.obj.curve.toBase = z.of.obj.curve.toBase ∧
        (∀ i, z.of.obj.curve.marking i ≫ k.hom = x.of.obj.curve.marking i) ∧
        ∃ j : x.of.obj.curve.total ⟶ (U ⊗ W.over).left,
          j ≫ (fst U W.over).left = x.of.obj.curve.toBase ≫ u.left ∧
          j ≫ (snd U W.over).left = x.of.obj.map ≫ pullback.fst W.structureMap V.hom ∧
          z.of.obj.map ≫ pullback.fst Y.hom y = k.hom ≫ j ≫ cover.left := by
  obtain ⟨x,hx,hchart⟩ := verticalAssociatedChart h u hy z hz
  obtain ⟨hd,_,hc⟩ := homdeg_base_loci_partition W n V x
  let D := markedMapDescendedDegreeOpen W.structureMap n V x
  obtain ⟨v⟩ := (inferInstance : Nonempty V.left)
  have hv : v ∈ ⋃ d, (D d : Set V.left) := by rw [show (⋃ d, (D d : Set V.left)) = _ from hc]; trivial
  obtain ⟨d,hv⟩ := Set.mem_iUnion.mp hv
  have hcl : IsClopen (D d : Set V.left) := by
    have : IsClosedImmersion (D d).ι := (hd d).2.1
    refine ⟨?_,(D d).isOpen⟩
    rw [← Scheme.Opens.range_ι]
    exact (D d).ι.isClosedEmbedding.isClosed_range
  refine ⟨d,x,degreeStableMapProperty_intro ?_ (stableMapObjectProperty_prop_iff.mpr hx),hchart⟩
  exact (show D d = ⊤ from SetLike.coe_injective (hcl.eq_univ ⟨v,hv⟩))

end HodgeAtoms
