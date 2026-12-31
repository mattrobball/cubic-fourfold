module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
import TauCeti.Topology.KrullDimension.Basic

public section

open Order TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- The preimage of the singleton of a generic point of a T₀ space under a continuous
map from a quasi-sober space is quasi-sober: the generic point of an irreducible
closed subset of the fibre maps to a generic point of the target, hence to the
given generic point. -/
@[blueprint "quasiSober_preimage_singleton_of_genericPoint"]
theorem quasiSober_preimage_singleton_of_genericPoint {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [QuasiSober A] [T0Space B]
    {ψ : A → B} (hψ : Continuous ψ) {b : B} (hb : IsGenericPoint b Set.univ) :
    QuasiSober (ψ ⁻¹' {b}) := by
  refine ⟨fun {S} hSirr hSclosed => ?_⟩
  have hCirr : IsIrreducible (Subtype.val '' S : Set A) :=
    hSirr.image _ continuous_subtypeVal.continuousOn
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hCirr.closure isClosed_closure
  obtain ⟨c, hcS⟩ := hSirr.nonempty
  have hcψ : ψ c.val = b := c.property
  have hζc : ζ ⤳ c.val :=
    specializes_iff_mem_closure.mpr (hζ.def ▸ subset_closure ⟨c, hcS, rfl⟩)
  have hψζ : ψ ζ ⤳ b := hcψ ▸ hζc.map hψ
  have hbζ : IsGenericPoint (ψ ζ) Set.univ := by
    rw [IsGenericPoint]
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ closure ({b} : Set B) := hb.def ▸ Set.mem_univ y
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hψζ))
      isClosed_closure hy
  have hζb : ψ ζ = b := hbζ.eq hb
  refine ⟨⟨ζ, by rw [Set.mem_preimage, Set.mem_singleton_iff]; exact hζb⟩, ?_⟩
  rw [IsGenericPoint, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Set.image_singleton, hζ.def]
  obtain ⟨D, hDclosed, hD⟩ := isClosed_induced_iff.mp hSclosed
  have hCD : Subtype.val '' S ⊆ D := by
    rw [← hD]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hx
  refine Set.Subset.antisymm (fun y hy => ?_) (fun y hy => subset_closure ⟨y, hy, rfl⟩)
  rw [← hD]
  exact closure_minimal hCD hDclosed hy

attribute [local instance] specializationPreorder in
/-- A continuous, surjective, generalizing map between quasi-sober T₀ spaces which
identifies no two distinct comparable points (it is strict on generization chains)
preserves topological Krull dimension: the generalizing property gives one
inequality, and strict monotonicity identifies coheights for the other. -/
@[blueprint "topologicalKrullDim_eq_of_generalizingMap_surjective_antichain"]
theorem topologicalKrullDim_eq_of_generalizingMap_surjective_antichain {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [QuasiSober A] [QuasiSober B]
    [T0Space A] [T0Space B] {f : A → B} (hf : Continuous f)
    (hgen : GeneralizingMap f) (hsurj : Function.Surjective f)
    (hanti : ∀ a b : A, b ⤳ a → f b = f a → b = a) :
    topologicalKrullDim A = topologicalKrullDim B := by
  have hstrict : StrictMono f := by
    intro a b hab
    change b ⤳ a ∧ ¬a ⤳ b at hab
    refine ⟨hab.1.map hf, fun hback => ?_⟩
    have hfab : f b = f a := ((hab.1.map hf).antisymm hback).eq
    have hba : b = a := hanti a b hab.1 hfab
    rw [hba] at hab
    exact hab.2 specializes_rfl
  have hlift : ∀ (a : A) (b : B), f a < b → ∃ a' : A, a < a' ∧ f a' = b := by
    intro a b hb
    obtain ⟨a', haa', hfa'⟩ := hgen hb.le
    refine ⟨a', ⟨haa', fun hback => ?_⟩, hfa'⟩
    have haa'' : a' ⤳ a := haa'
    have hback' : a ⤳ a' := hback
    have haa_eq : a' = a := (haa''.antisymm hback').eq
    exact hb.ne ((congrArg f haa_eq).symm.trans hfa')
  apply le_antisymm
  · rw [TauCeti.topologicalKrullDim_eq_iSup_coheight A,
      TauCeti.topologicalKrullDim_eq_iSup_coheight B]
    refine iSup_le fun a => ?_
    have hle : ((Order.coheight (f a) : ℕ∞) : WithBot ℕ∞) ≤
        ⨆ x : B, ((Order.coheight x : ℕ∞) : WithBot ℕ∞) :=
      le_iSup (fun x : B => ((Order.coheight x : ℕ∞) : WithBot ℕ∞)) (f a)
    exact (WithBot.coe_le_coe.mpr
      (Order.coheight_eq_of_strictMono f hstrict hlift a).le).trans hle
  · exact hgen.topologicalKrullDim_le_of_surjective hf hsurj

end HodgeAtoms.Stack
