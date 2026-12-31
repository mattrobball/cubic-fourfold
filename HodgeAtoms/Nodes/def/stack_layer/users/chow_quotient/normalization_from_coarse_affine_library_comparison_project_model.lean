module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_algebraic_stack_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_algebraic_stack_map_ess_surj
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverBased

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Project model of a library algebraic stack over `W`: every algebraic stack `𝒳ν` over the
site `B` together with a 1-morphism `ν` to the restriction of `W` is equivalent over `B` to the
restriction of a stack `S` over `Spec K` algebraic with a presentation in `B`, and `ν` is, up to
the equivalence and a 2-isomorphism, the restriction of a morphism of stacks over `Spec K` from
`S` to `W`. This is the object and morphism essential surjectivity of the stack bridge
(`StacksBridge.exists_toCatFiberedInGroupoids_equivalenceOver` and
`StacksBridge.exists_toAlgebraicStackMap_iso`) transported along the equivalence. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model"]
theorem normalization_from_coarse_affine_library_comparison_project_model (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA) :
    ∃ (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
      (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
        (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
      (νproj : StackOver.Hom S (W.W.toStackOver X))
      (e : Bicategory.Equivalence
        (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) 𝒳ν),
      Nonempty (StacksBridge.toAlgebraicStackMap.{u, u} B _ hS hSAlg hAS h𝒳 hA νproj ≅
        e.hom ≫ ν) := by
  obtain ⟨S, hSAlg, hAS, ⟨E⟩⟩ :=
    StacksBridge.exists_toCatFiberedInGroupoids_equivalenceOver.{u, u}
      B (Spec (CommRingCat.of K)) hS 𝒳ν.val 𝒳ν.property
  have hval := StacksBridge.toAlgebraicStack_val.{u, u} B _ hS S hSAlg hAS
  have h2 : (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS).val.val =
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val :=
    congrArg Subtype.val hval
  let EB : Stacks.CategoryTheory.BasedCategory.Equivalence
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS).val.val 𝒳ν.val.val := by
    rw [h2]
    exact (Stacks.CategoryTheory.StacksRepresentableCFG.EquivalenceOver.toBasedEquivalence E)
  let f : StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS ⟶ 𝒳ν :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom EB.functor)
  let g : 𝒳ν ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom EB.inverse)
  let η : 𝟙 (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) ≅ f ≫ g :=
    Bicategory.InducedBicategory.isoMk
      (Bicategory.InducedBicategory.isoMk EB.unitIso.symm)
  let ε : g ≫ f ≅ 𝟙 𝒳ν :=
    Bicategory.InducedBicategory.isoMk
      (Bicategory.InducedBicategory.isoMk EB.counitIso)
  let e : Bicategory.Equivalence
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) 𝒳ν :=
    Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨νproj, hν⟩ :=
    StacksBridge.exists_toAlgebraicStackMap_iso.{u, u} B _ hS hSAlg hAS h𝒳 hA (e.hom ≫ ν)
  exact ⟨S, hSAlg, hAS, νproj, e, hν⟩

end HodgeAtoms.Stack.IntegralSubstack
