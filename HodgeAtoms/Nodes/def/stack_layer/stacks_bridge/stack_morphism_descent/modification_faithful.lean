module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Morphisms in a stack over a base scheme are detected after pullback along a single
étale surjective morphism of schemes: the underlying pseudofunctor is a stack for the
fppf topology, so the descent-data functor along such a cover is fully faithful, hence
faithful. Step of `def.stack_layer.stacks_bridge.stack_morphism_descent.modification`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful"]
theorem eq_of_pullback_map_eq_of_etale_surjective {S : Scheme.{u}} {𝒴 : StackOver S}
    {W T : Scheme.{u}} (q : W ⟶ T) (hqE : Etale q) (hqS : Surjective q)
    {y₁ y₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {φ ψ : y₁ ⟶ y₂}
    (h : (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map φ =
      (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map ψ) : φ = ψ := by
  classical
  haveI : Etale q := hqE
  haveI : Surjective q := hqS
  have hcov : Sieve.generate (Presieve.singleton q) ∈ Scheme.fppfTopology T := by
    have hR_mem : Presieve.singleton q ∈ Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        obtain ⟨w, hw⟩ := q.surjective t
        exact ⟨W, q, Presieve.singleton_self q, w, hw⟩
      · intro Z g hg; cases hg; exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hR_mem
  have hcov' : Sieve.ofArrows (fun _ : PUnit.{u + 1} => W) (fun _ => q) ∈
      Scheme.fppfTopology T := by
    simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using hcov
  haveI := 𝒴.X.toSchPseudofunctor.isEquivalence_toDescentData
    (fun _ : PUnit.{u + 1} => q) hcov'
  haveI : (𝒴.X.toSchPseudofunctor.toDescentData
      (fun _ : PUnit.{u + 1} => q)).Faithful := inferInstance
  apply Functor.Faithful.map_injective
    (F := 𝒴.X.toSchPseudofunctor.toDescentData (fun _ : PUnit.{u + 1} => q))
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact h

end HodgeAtoms.Stack.StacksBridge
