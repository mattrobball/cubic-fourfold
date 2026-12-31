module

public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.common_stage_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_colimit.equivalence

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

/-- If all transition functors at `U` are fully faithful, then the legs of a pointwise stack
bicolimit at `U` are fully faithful, and every object at `U` comes from a stage. -/
theorem PointwiseStackBicolimit.leg_app_fullyFaithful {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {I : Type z} [Category.{w} I] [IsFiltered I]
    {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn.{u, v, w, z} J}
    (P : PointwiseStackBicolimit J D)
    {K : Type w} [Category.{w} K] (E : K ⥤ I) (cofinal : ∀ i, IsFiltered (StructuredArrow i E))
    (U : C)
    (hfull : ∀ (i j : I) (a : i ⟶ j), ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.Full)
    (hfaith : ∀ (i j : I) (a : i ⟶ j), ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.Faithful) :
    (∀ i, ((P.pointwiseCocone.leg i).app ⟨op U⟩).toFunctor.Full ∧
        ((P.pointwiseCocone.leg i).app ⟨op U⟩).toFunctor.Faithful) ∧
      ∀ y : P.pointwise.obj ⟨op U⟩, ∃ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        Nonempty (((P.pointwiseCocone.leg i).app ⟨op U⟩).toFunctor.obj x ≅ y) := by
  obtain ⟨p, hleg, _, hp⟩ := P.eval_isBicolimit (op U)
  have : CommonStage.SmallHoms J D := (CommonStage.smallHoms_of_cofinal J D E cofinal).1
  obtain ⟨X, q, hq, hff, hsurj⟩ :=
    CommonStage.exists_eval_isBicolimit_fullyFaithful J D U hfull hfaith
  obtain ⟨B, e, _⟩ := bicolimit_equiv_of_isBicolimit hp hq
  have : B.hom.toFunctor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk B.hom.toFunctor B.inv.toFunctor
      (Cat.Hom.toNatIso B.unit) (Cat.Hom.toNatIso B.counit)).isEquivalence_functor
  have ε (i : I) : (p.leg i).toFunctor ⋙ B.hom.toFunctor ≅ (q.leg i).toFunctor :=
    Cat.Hom.toNatIso (e i)
  refine ⟨fun i => ?_, fun y => ?_⟩
  · rw [← hleg i]
    exact ⟨@Functor.Full.of_comp_faithful_iso _ _ _ _ _ _ _ _ _ (hff i).1 _ (ε i),
      @Functor.Faithful.of_comp_iso _ _ _ _ _ _ _ _ _ (hff i).2 (ε i)⟩
  · obtain ⟨i, x, hx⟩ := hsurj (B.hom.toFunctor.obj y)
    refine ⟨i, x, ⟨?_⟩⟩
    rw [← hleg i]
    exact B.hom.toFunctor.preimageIso ((ε i).app x ≪≫ eqToIso hx)

end HodgeAtoms
