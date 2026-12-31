module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# A generic point of a closed subscheme of codimension one has a one-dimensional local ring
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `U` be a scheme locally of finite type over a field `K`, of pure dimension `k + 1`, and
`j : Z ⟶ U` a closed immersion with `Z` of pure dimension `k`. At the image of a generic point of
an irreducible component of `Z`, the local ring of `U` has Krull dimension one. This is the Stacks
Project dimension formula for schemes locally of finite type over a field: Morphisms Lemma 29.17.5
(Tag 02JB), Lemma 29.53.1 (Tag 02JU) and Lemma 29.53.2 (Tag 0BAE), Section 29.53 (Tag 02JT),
with Topology Lemma 5.11.6 (Tag 02I6) and Properties Lemma 28.10.3 (Tag 02IZ). -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.stalk_dim_one"]
theorem stalk_ringKrullDim_eq_one (K : Type u) [Field K] {U Z : Scheme.{u}}
    (f : U ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (k : ℕ)
    (hU : IsPureDimensional (k + 1) U) (j : Z ⟶ U) [IsClosedImmersion j]
    (hZ : IsPureDimensional k Z) (z : Z)
    (hz : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C) :
    ringKrullDim (U.presheaf.stalk (j z)) = 1 := by
  let : U.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (U ↘ Spec (.of K)) := ‹LocallyOfFiniteType f›
  obtain ⟨C, hC, hzC⟩ := hz
  have hat : topologicalKrullDimAt U (j z) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents K]
    refine le_antisymm (iSup₂_le fun Y hY ↦ iSup_le fun _ ↦ (isPureDimensional_iff.1 hU Y hY).le) ?_
    exact le_iSup₂_of_le (irreducibleComponent (j z)) (irreducibleComponent_mem_irreducibleComponents _)
      (le_iSup_of_le mem_irreducibleComponent (isPureDimensional_iff.1 hU _ (irreducibleComponent_mem_irreducibleComponents _)).ge)
  have hcl : topologicalKrullDim (closure {j z} : Set U) = (k : WithBot ℕ∞) := by
    have hCcl : closure {z} = C := hzC.def
    have hemb : IsEmbedding (fun c : C ↦ j c.1) :=
      j.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
    have hrange : Set.range (fun c : C ↦ j c.1) = closure {j z} := by
      have himg := j.isClosedEmbedding.closure_image_eq ({z} : Set Z)
      rw [Set.image_singleton] at himg
      rw [himg, hCcl]
      ext y; simp
    rw [← hrange, ← hemb.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact isPureDimensional_iff.1 hZ C hC
  have hsum := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K (j z)
  rw [hat, hcl, ringKrullDim_stalk_eq_coheight] at hsum
  rw [ringKrullDim_stalk_eq_coheight]
  generalize Order.coheight (j z) = c at hsum ⊢
  have hc : ((k : ℕ∞) + 1) = c + k := by exact_mod_cast hsum
  cases c with
  | top => simp at hc
  | coe n =>
    have hn : k + 1 = n + k := by exact_mod_cast hc
    have : n = 1 := by omega
    subst this
    rfl

end HodgeAtoms.Stack.IntegralSubstack
