module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry IntegralSubstack Order Opposite
attribute [local instance] smallEtaleHasDerivedCategory

/-- The generic points of the reduced inverse image of a point closure
correspond bijectively to the points of the atlas over that point. -/
theorem regularSpecialization_genericFibre {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
    ∃ e : genericPoints V ≃ {x : U // StackPoints.ofScheme t x = ξ},
      ∀ y, (e y).val = i y.val := by
  intro V i
  let f : genericPoints V → {x : U // StackPoints.ofScheme t x = ξ} :=
    fun y => ⟨i y.val, regularSpecialization_genericSupport X hX ξ t ht hts y⟩
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (i.isClosedEmbedding.injective (congrArg (fun u : {x : U // StackPoints.ofScheme t x = ξ} => u.val) h))
  have hs : Function.Surjective f := by
    intro x
    have hx : x.val ∈ Set.range i := by
      unfold i
      rw [range_reducedClosedSubschemeι]
      change StackPoints.ofScheme t x.val ∈ closure {ξ}
      exact subset_closure (Set.mem_singleton_iff.mpr x.property)
    obtain ⟨z, hz⟩ := hx
    obtain ⟨y, hy, hyz⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes z
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    exact etaleAtlas_eq_of_specializes_of_map_eq X hX t ht (i y) x.val
      (hz ▸ hyz.map i.continuous)
      ((f ⟨y, hy⟩).property.trans x.property.symm)
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩

end HodgeAtoms.Stack
