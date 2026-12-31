module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.slice_formula_for_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.identify_slice
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The canonical virtual class restricts to the Behrend–Fantechi class of
the given prestable-curve theory on each constant rank piece. -/
theorem bigJFixed_slice_restriction
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
    (H : ∀ U : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
      (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
      U p q → stableMapUniversalSquareWith Y n β (some U)) :
    let X := stableMapDMRealization Y n β
    let hX : IsSeparatedDMFiniteType X := ⟨T.hM, T.hSep, T.hFT⟩
    let B' : StackOver (Spec (.of ℂ)) := ⟨B,T.b⟩
    ∃ (ι : Type) (_fin : Fintype ι) (A : ConePresentationPartition X ι)
      (hA : ∀ i, IsSeparatedDMFiniteType ((A.piece i).toStackOver X)),
      (∀ i, IsProperMorphismDMStacks (hA i) hX ((A.piece i).inclusionOver X)) ∧
      ∀ i,
        let j := (A.piece i).inclusionOver X
        ∃ (r s : ℕ) (f : StackOver.Hom ((A.piece i).toStackOver X) B')
          (e : (j.left ≫ p : ((A.piece i).toStackOver X).X.toSchPseudofunctor ⟶
            B.toSchPseudofunctor) ≅ f.left ≫ (𝟙 B : StackInGroupoids.Hom B B))
          (E : RelativePerfectObstructionTheory f.left (hA i).1 T.hB_dim.1)
          (W : BehrendFantechiConeWitness (hA i) T.hB_dim f E r s),
          Nonempty (T.pot.Pullback E j.left (𝟙 B) e) ∧
          (Nonempty (GeometricPoint ((A.piece i).toStackOver X).X) →
            (s : ℤ) - r = (d : ℤ) + (tangentFirstChernClass Y.over d).2.2 β) ∧
          let k := (n : ℤ) - 3 + s - r
          openChowRestriction (hA i) hX j (A.isOpen i) k (virtualFundamentalClass Y n β k) =
            behrendFantechiVirtualClass (hA i) T.hB_dim f E W := by
  classical
  intro X hX B'
  obtain ⟨⟨ι,fin,A,hA,hj,r,s,E,W,hp⟩,z,hz,hform⟩ :=
    sliceFormulaForData Y d n β X rfl p q _ _ _ _
      ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ T
  have same := virtualFundamentalClass_eq_of_universal_slice Y d n β p q H z hz
  refine ⟨ι,fin,A,hA,hj,?_⟩
  intro i j
  refine ⟨r i,s i,_,_,E i,W i,(hp i).1,(hp i).2,?_⟩
  intro k
  rw [same, hform ι A hA hj r s E W (fun a => (hp a).1) k]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [openChowRestriction_push_self, dite_eq_left (show (n : ℤ) - 3 + s i - r i = k from rfl)]
    rfl
  · intro a _ ha
    exact openChowRestriction_push_ne hX A hA hj (Ne.symm ha) k _
  · exact fun h => absurd (Finset.mem_univ i) h

end HodgeAtoms
