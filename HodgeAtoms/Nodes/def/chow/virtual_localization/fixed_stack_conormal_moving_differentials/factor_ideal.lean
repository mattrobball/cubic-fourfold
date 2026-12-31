module

import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let `j` be a closed immersion into an affine scheme `P` and let `K` be an ideal of functions
on `P` such that the closed subscheme of `K + I ^ 2`, for `I` the ideal of `j`, maps through
`j`. Then `I` is contained in `K + I ^ 2`. -/
theorem ker_le_sup_sq_of_factor {P U : Scheme.{u}} [IsAffine P] (j : U ⟶ P)
    [IsClosedImmersion j] (K : Ideal Γ(P, ⊤))
    (h : ∀ (T : Scheme.{u}) [IsAffine T] (x : T ⟶ P), K ≤ RingHom.ker x.appTop.hom →
      Set.range x ⊆ Set.range j → ∃ g : T ⟶ U, g ≫ j = x) :
    j.ker.ideal ⟨⊤, isAffineOpen_top P⟩ ≤ K ⊔ (j.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2 := by
  set I := j.ker.ideal ⟨⊤, isAffineOpen_top P⟩ with hIdef
  set L := K ⊔ I ^ 2 with hLdef
  set x : Spec (CommRingCat.of (Γ(P, ⊤) ⧸ L)) ⟶ P :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L)) ≫ P.isoSpec.inv with hxdef
  have hpt : ∀ a : Γ(P, ⊤), x.appTop.hom a =
      (Scheme.ΓSpecIso (CommRingCat.of (Γ(P, ⊤) ⧸ L))).inv.hom (Ideal.Quotient.mk L a) := by
    intro a
    rw [hxdef, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.isoSpec_inv_appTop,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hxapp0 : ∀ a ∈ L, x.appTop.hom a = 0 := by
    intro a ha
    rw [hpt a, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hkerx : RingHom.ker x.appTop.hom = L := by
    ext a
    simp only [RingHom.mem_ker]
    constructor
    · intro ha
      rw [hpt a] at ha
      have ha' := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Γ(P, ⊤) ⧸ L))).hom.hom ha
      rw [map_zero, CategoryTheory.Iso.inv_hom_id_apply] at ha'
      exact Ideal.Quotient.eq_zero_iff_mem.mp ha'
    · intro ha
      exact hxapp0 a ha
  have hKker : K ≤ RingHom.ker x.appTop.hom := by
    intro a ha
    rw [RingHom.mem_ker]
    exact hxapp0 a (Ideal.mem_sup_left ha)
  have hrange_j : Set.range ⇑j = ↑(j.ker.support) := by
    rw [Scheme.Hom.support_ker]
    exact (j.isClosedEmbedding.isClosed_range.closure_eq).symm
  have hrange_x : Set.range ⇑x ⊆ Set.range ⇑j := by
    rw [hrange_j]
    rintro p ⟨t, rfl⟩
    have hmemL : ⇑x t ∈ P.zeroLocus (U := ⊤) (↑L : Set Γ(P, ⊤)) := by
      rw [Scheme.mem_zeroLocus_iff]
      intro f hf hcon
      have ht : t ∈ x ⁻¹ᵁ P.basicOpen f := hcon
      rw [Scheme.preimage_basicOpen_top] at ht
      have h0 : x.appTop f = 0 := hxapp0 f hf
      rw [h0, Scheme.basicOpen_zero] at ht
      simp at ht
    have hmemI2 : ⇑x t ∈ P.zeroLocus (U := ⊤) (↑(I ^ 2) : Set Γ(P, ⊤)) :=
      P.zeroLocus_mono (fun f hf => Ideal.mem_sup_right hf) hmemL
    have hmemI : ⇑x t ∈ P.zeroLocus (U := ⊤) (↑I : Set Γ(P, ⊤)) := by
      have heq : P.zeroLocus (U := ⊤) (↑(I ^ 2) : Set Γ(P, ⊤)) =
          P.zeroLocus (U := ⊤) (↑I : Set Γ(P, ⊤)) := by
        rw [pow_two, Scheme.zeroLocus_mul, Set.union_self]
      rwa [heq] at hmemI2
    have hsupp := (Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := j.ker) (U := ⟨⊤, isAffineOpen_top P⟩) (x := ⇑x t) (by simp)).mpr hmemI
    exact hsupp
  obtain ⟨g, hg⟩ := h _ x hKker hrange_x
  intro b hb
  have hb0 : j.appTop.hom b = 0 := by
    have hmem : b ∈ RingHom.ker (j.app ⊤).hom := by
      rw [closedImmersion_ker_app_top]
      exact hb
    exact RingHom.mem_ker.mp hmem
  have hx0 : x.appTop.hom b = 0 := by
    have hcomp : x.appTop.hom b = g.appTop.hom (j.appTop.hom b) := by
      rw [← hg, Scheme.Hom.comp_appTop]
      rfl
    rw [hcomp, hb0, map_zero]
  rw [← hkerx]
  exact RingHom.mem_ker.mpr hx0

end HodgeAtoms
