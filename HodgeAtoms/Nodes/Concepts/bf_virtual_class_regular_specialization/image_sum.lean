module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_divisor
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutInvertible
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support

public section
open CategoryTheory AlgebraicGeometry Order TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical

/-- Transport a finite family of marked components and their principal
cycles through a closed immersion. The correction vanishes off its image. -/
theorem regularSpecialization_imageSum {T U : Scheme.{0}}
    [IsLocallyNoetherian T] [IsLocallyNoetherian U]
    (k : T ⟶ U) [AlgebraicGeometry.IsClosedImmersion k]
    {I : Type} [Fintype I] (z : I → T) (hz : Function.Injective z)
    (s : ∀ i, (T.residueField (z i))ˣ) :
    letI : ∀ y : T, IsLocallyNoetherian (cycleComponent T y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι T y)
    letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
    ∃ (A : Finset U) (v : ∀ y : A, (U.residueField y.val)ˣ) (e : I ≃ A)
      (he : ∀ i, (e i).val = k (z i)),
      (∀ i, (k.residueFieldMap (z i))
        ((U.residueFieldCongr (he i)).hom (v (e i)).val) = (s i).val) ∧
      let c := fun x : U => ∑ y : A, AlgebraicCycle.map (cycleComponentι U y.val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (v y))) x
      (∀ x : T, c (k x) = ∑ i, AlgebraicCycle.map (cycleComponentι T (z i)) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (z i)).toMonoidHom (s i))) x) ∧
      ∀ x : U, x ∉ Set.range k → c x = 0 := by
  let f : I ↪ U := ⟨fun i => k (z i), k.isClosedEmbedding.injective.comp hz⟩
  let A := Finset.univ.map f
  let g : I → A := fun i => ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have bg : Function.Bijective g := by
    refine ⟨fun _ _ h => f.injective (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp y.property
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective g bg
  let P := fun y : A => (U.residueField y.val)ˣ
  have : ∀ i, IsIso (k.residueFieldMap (z i)) :=
    fun i => Stacks.Pushout.isIso_residueFieldMap_of_isClosedImmersion k _
  let w : ∀ i, P (e i) := fun i =>
    Units.map (inv (k.residueFieldMap (z i))).hom.toMonoidHom (s i)
  let v := Equiv.piCongrLeft P e w
  have hv (i : I) : k.residueFieldMap (z i) (v (e i)).val = (s i).val := by
    unfold v
    rw [Equiv.piCongrLeft_apply_apply]
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (k.residueFieldMap (z i))) (s i).val
  refine ⟨A,v,e,fun i => rfl,hv,?_⟩
  let : ∀ y : T, IsLocallyNoetherian (cycleComponent T y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι T y)
  let : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
  have eq (i : I) :
      AlgebraicCycle.map (cycleComponentι U (e i).val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (e i).val).toMonoidHom (v (e i)))) =
      AlgebraicCycle.map k height height (AlgebraicCycle.map (cycleComponentι T (z i)) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (z i)).toMonoidHom (s i)))) := by
    have hc : AlgebraicGeometry.IsClosedImmersion (cycleComponentι T (z i)) :=
      AlgebraicGeometry.instIsClosedImmersionCycleComponentι T _
    have h := @regularSpecialization_commonDivisor T T U _ _ (𝟙 T) _ k _ (z i)
      (cycleComponentι T (z i)) hc (Category.comp_id _) (s i) (v (e i))
      (by rw [Scheme.residueFieldMap_id]; exact (hv i).symm)
    exact h.symm.trans (AlgebraicCycle.map_height_comp_of_isClosedImmersion (cycleComponentι T (z i)) k _)
  constructor
  · intro x
    dsimp only
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eq, AlgebraicCycle.map_height_apply_of_isClosedImmersion]
  · intro x hx
    dsimp only
    rw [← Equiv.sum_comp e]
    exact Finset.sum_eq_zero fun i _ => by
      rw [eq]
      exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx

end HodgeAtoms.Stack
