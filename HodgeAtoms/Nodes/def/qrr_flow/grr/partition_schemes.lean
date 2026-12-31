module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocusIntersection
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericBaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.InertiaDiagram
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A finite family of closed immersions through exactly one of which each connected scheme test factors consists of open immersions. -/
theorem qrrPartitionSchemes {I : Type*} [Finite I] {T : Scheme.{0}}
    (U : I → Scheme.{0}) (p : ∀ i, U i ⟶ T) [∀ i, IsClosedImmersion (p i)]
    (h : ∀ V : Scheme.{0}, ConnectedSpace V → ∀ a : V ⟶ T,
      ∃! i, ∃ b : V ⟶ U i, b ≫ p i = a) (i : I) : IsOpenImmersion (p i) := by
  classical
  have unique (t : T) (j k : I) (hj : t ∈ Set.range (p j)) (hk : t ∈ Set.range (p k)) : j = k := by
    apply (h _ inferInstance (T.fromSpecResidueField t)).unique
    · exact Stacks.AlgebraicGeometry.exists_comp_eq_fromSpecResidueField_of_mem_range _ t hj
    · exact Stacks.AlgebraicGeometry.exists_comp_eq_fromSpecResidueField_of_mem_range _ t hk
  have cover (t : T) : ∃ j, ∃ b : Spec (T.presheaf.stalk t) ⟶ U j,
      b ≫ p j = T.fromSpecStalk t ∧ t ∈ Set.range (p j) := by
    obtain ⟨j,⟨b,e⟩,_⟩ := h _ (Stacks.AlgebraicGeometry.connectedSpace_spec_of_isLocalRing
      (T.presheaf.stalk t)) (T.fromSpecStalk t)
    refine ⟨j,b,e,b (IsLocalRing.closedPoint (T.presheaf.stalk t)),?_⟩
    rw [← Scheme.Hom.comp_apply, e]
    exact T.fromSpecStalk_closedPoint
  apply IsOpenImmersion.iff_isIso_stalkMap.mpr
  refine ⟨⟨(p i).isClosedEmbedding.isEmbedding, ?_⟩, ?_⟩
  · have eq : Set.range (p i) = (⋃ j : {j : I // j ≠ i}, Set.range (p j.val))ᶜ := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · exact fun hi j hj => j.property (unique t j i hj hi)
      · intro hn
        obtain ⟨j,_,_,hj⟩ := cover t
        by_cases e : j = i
        · exact e ▸ hj
        · exact (hn ⟨j,e⟩ hj).elim
    rw [eq]
    exact (isClosed_iUnion_of_finite fun j : {j : I // j ≠ i} => (p j.val).isClosedEmbedding.isClosed_range).isOpen_compl
  · intro x
    obtain ⟨j,b,e,hj⟩ := cover (p i x)
    have : j = i := unique _ j i hj ⟨x,rfl⟩
    subst j
    let c : Spec (T.presheaf.stalk (p i x)) := IsLocalRing.closedPoint (T.presheaf.stalk (p i x))
    have hb : b c = x := by
      apply (p i).isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, e]
      exact T.fromSpecStalk_closedPoint
    have hs : IsIso ((p i).stalkMap (b c) ≫ b.stalkMap c) := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact (congrArg (fun g : Spec (T.presheaf.stalk (p i x)) ⟶ T => IsIso (g.stalkMap c)) e).mpr <|
        Stacks.AlgebraicGeometry.isIso_stalkMap_fromSpecStalk_closedPoint _ _
    have hi : IsIso ((p i).stalkMap (b c)) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨?_, (p i).stalkMap_surjective _⟩
      intro u v he
      apply ((ConcreteCategory.isIso_iff_bijective _).mp hs).injective
      exact congrArg (fun w => (b.stalkMap c).hom w) he
    rwa [hb] at hi

end HodgeAtoms
