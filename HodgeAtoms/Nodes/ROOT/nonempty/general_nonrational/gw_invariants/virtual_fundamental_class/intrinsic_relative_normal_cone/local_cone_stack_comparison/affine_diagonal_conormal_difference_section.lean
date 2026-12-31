module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry
open Scheme (ker_of_isAffine)
open AlgebraicGeometry.Scheme.IdealSheafData (sectionMk sheafι_app_sectionMk sections_ofIdealTop_top)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For the relative diagonal `d : W ↪ W ×_{Spec R} W` of an affine scheme over an affine
base, the difference of the two pullbacks of a global function lies in the ideal sheaf of `d`,
yielding a global section of the conormal ideal whose image is that difference. -/
@[blueprint "affine_diagonal_conormal_difference_section"]
theorem affineDiagonalConormalDifferenceSection
    (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W] (s : W ⟶ Spec R) :
    ∀ a : Γ(W, ⊤), ∃ z : Γ((pullback.diagonal s).ker.sheaf, ⊤),
      (pullback.diagonal s).ker.sheafι.app ⊤ z =
        (pullback.snd s s).appTop a - (pullback.fst s s).appTop a := by
  intro a
  have key : ∀ (F : pullback s s ⟶ W), pullback.diagonal s ≫ F = 𝟙 W →
      (pullback.diagonal s).appTop.hom (F.appTop.hom a) = a := by
    intro F hF
    have h := congrArg Scheme.Hom.appTop hF
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
    have h2 := congrArg (fun f : Γ(W, ⊤) ⟶ Γ(W, ⊤) => f.hom a) h
    simp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
      RingHom.id_apply] at h2
    exact h2
  have hfst : (pullback.diagonal s).appTop.hom ((pullback.fst s s).appTop.hom a) = a :=
    key (pullback.fst s s) (Limits.pullback.diagonal_fst s)
  have hsnd : (pullback.diagonal s).appTop.hom ((pullback.snd s s).appTop.hom a) = a :=
    key (pullback.snd s s) (Limits.pullback.diagonal_snd s)
  have hmem : (pullback.snd s s).appTop a - (pullback.fst s s).appTop a ∈
      (pullback.diagonal s).ker.sections ⊤ := by
    rw [ker_of_isAffine, sections_ofIdealTop_top, RingHom.mem_ker]
    show (pullback.diagonal s).appTop.hom ((pullback.snd s s).appTop.hom a -
      (pullback.fst s s).appTop.hom a) = (0 : Γ(W, ⊤))
    rw [map_sub, hsnd, hfst, sub_self]
  refine ⟨(pullback.diagonal s).ker.sectionMk _ hmem, ?_⟩
  exact sheafι_app_sectionMk _ _ hmem

end HodgeAtoms.Stack
