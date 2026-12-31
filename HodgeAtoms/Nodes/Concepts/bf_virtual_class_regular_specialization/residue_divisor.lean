module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

public section
open AlgebraicGeometry CategoryTheory Order TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry

/-- The same residue unit gives the same principal cycle in the intermediate
scheme whether its component is formed above or below that scheme. -/
theorem regularSpecialization_residueDivisor {Y T V : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsLocallyNoetherian V]
    (l : T ⟶ Y) [_root_.AlgebraicGeometry.IsClosedImmersion l] (i : V ⟶ T) [_root_.AlgebraicGeometry.IsClosedImmersion i]
    (z : V) (e : cycleComponent Y (l (i z)) ⟶ T) [_root_.AlgebraicGeometry.IsClosedImmersion e]
    (he : e ≫ l = cycleComponentι Y (l (i z))) (s : (Y.residueField (l (i z)))ˣ) :
    letI : IsLocallyNoetherian (cycleComponent Y (l (i z))) := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y _)
    letI : IsLocallyNoetherian (cycleComponent V z) := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V _)
    let u := Units.map (l.residueFieldMap (i z)).hom.toMonoidHom s
    AlgebraicCycle.map e height height
      (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (l (i z))).toMonoidHom s)) =
    AlgebraicCycle.map (cycleComponentι V z ≫ i) height height
      (AlgebraicCycle.div (Units.map ((cycleComponentFunctionFieldEquiv z).toMonoidHom.comp
        (i.residueFieldMap z).hom.toMonoidHom) u)) := by
  let : IsLocallyNoetherian (cycleComponent Y (l (i z))) := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y _)
  let : IsLocallyNoetherian (cycleComponent V z) := LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V _)
  intro u
  let y := l (i z)
  let a := cycleComponentι V z ≫ i
  have hr : Set.range (a ≫ l) = Set.range (e ≫ l) := by
    rw [he]
    change Set.range ((i ≫ l) ∘ cycleComponentι V z) = _
    rw [Set.range_comp, range_cycleComponentι, range_cycleComponentι,
      ← (_root_.AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding (i ≫ l)).isClosedMap.closure_image_eq_of_continuous
        (i ≫ l).continuous, Set.image_singleton]
    rfl
  have hk : (a ≫ l).ker = (e ≫ l).ker :=
    le_antisymm (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset _ _ hr.ge)
      (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset _ _ hr.le)
  let b := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq _ _ hk
  have hc : b.hom ≫ a = e := by
    apply (cancel_mono l).mp
    rw [Category.assoc]
    exact Stacks.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp _ _ hk
  have hd : b.inv ≫ cycleComponentι Y y = a ≫ l := by
    rw [show cycleComponentι Y y = e ≫ l from he.symm, ← hc, Category.assoc, b.inv_hom_id_assoc]
  obtain ⟨j, hj, vj⟩ := regularSpecialization_componentEval (𝟙 Y) y s
  obtain ⟨k, hk', vk⟩ := regularSpecialization_componentEval (i ≫ l) z s
  have h : Spec.map b.inv.functionFieldMap ≫ j = k := by
    apply (cancel_mono (Y.fromSpecResidueField y)).mp
    erw [Category.assoc, hj, Category.comp_id, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
      hd, hk']
    simp only [a, Category.assoc]
  rw [Scheme.residueFieldMap_id] at vj
  rw [Scheme.residueFieldMap_comp] at vk
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality b.inv.functionFieldMap)
    (j.appTop ((Scheme.ΓSpecIso (Y.residueField y)).inv s.val))
  erw [← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at vk
  erw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hn
  simp only [← hc, AlgebraicCycle.map_height_comp_of_isClosedImmersion b.hom,
    AlgebraicCycle.map_height_div_of_isIso, IsIso.Iso.inv_hom]
  congr 2
  apply Units.ext
  exact (congrArg (fun w => b.inv.functionFieldMap w) vj.symm).trans (hn.symm.trans vk)

end HodgeAtoms.Stack
