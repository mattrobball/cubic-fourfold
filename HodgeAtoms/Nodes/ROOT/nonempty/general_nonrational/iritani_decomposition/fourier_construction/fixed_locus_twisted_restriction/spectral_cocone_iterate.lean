module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Logic.Function.Iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_cocone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.iterate_square

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- A character retract carried along an isomorphism of its summand is a
character retract for the same operator. -/
theorem bigJFixed_spectral_retract_iso {X X' A : C} {d : A ⟶ A}
    {P : Retract X A} (h : bigJFixed_spectral_retract d P) (e : X ≅ X') :
    ∃ P' : Retract X' A, P'.i = e.inv ≫ P.i ∧ P'.r = P.r ≫ e.hom ∧
      bigJFixed_spectral_retract d P' := by
  obtain ⟨h₁, h₂, h₃⟩ := (bigJFixed_spectral_retract_iff d P).1 h
  refine ⟨⟨e.inv ≫ P.i, P.r ≫ e.hom, by
    rw [Category.assoc, P.retract_assoc, e.inv_hom_id]⟩, rfl, rfl,
    (bigJFixed_spectral_retract_iff _ _).2 ⟨?_, ?_, ?_⟩⟩
  · change (e.inv ≫ P.i) ≫ d = 0
    rw [Category.assoc, h₁, comp_zero]
  · change d ≫ P.r ≫ e.hom = 0
    rw [← Category.assoc, h₂, zero_comp]
  · change IsIso (d + (P.r ≫ e.hom) ≫ e.inv ≫ P.i)
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact h₃

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **The absolute triangle with its operator, from the fixed triangle.**
Let a triangle `(pG, tG, mG)` and an arrow `ψ` into its middle term be
given, with operators on the source of `ψ` and on the last two terms of
the triangle that `ψ` and `tG` intertwine and that vanish against `pG` and
`mG`. Given character retracts of the source of `ψ` and, after `kc`
squarings, of the last term, a distinguished triangle on the fixed parts
and a map from its first vertex completing the comparison on the fixed
parts, the cocone of `ψ ≫ tG` carries a retract onto that first vertex,
an operator compatible with the repeated squares of the given ones for
which the retract is the character retract, and the projected map
completes the comparison on the whole triangle. -/
theorem bigJFixed_spectral_cocone_iterate {V G Pt Xc Vf Ptf Af : C}
    {ψ : V ⟶ G} {pG : Xc ⟶ G} {tG : G ⟶ Pt} {mG : Pt ⟶ Xc⟦(1 : ℤ)⟧}
    (hm : Triangle.mk pG tG mG ∈ distTriang C)
    (a : V ⟶ V) (l : G ⟶ G) (u : Pt ⟶ Pt)
    (ha : a ≫ ψ = ψ ≫ l) (hu : tG ≫ u = l ≫ tG) (hpl : pG ≫ l = 0) (hum : u ≫ mG = 0)
    (RV : Retract Vf V) (hV : bigJFixed_spectral_retract a RV)
    (n kc : ℕ) (RP : Retract Ptf Pt)
    (hP : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] u) RP)
    {iV : Vf ⟶ V} (hiV : RV.i = iV)
    {α : Af ⟶ Vf} {γ : Ptf ⟶ Af⟦(1 : ℤ)⟧}
    (fix : Triangle.mk α (iV ≫ (ψ ≫ tG) ≫ RP.r) γ ∈ distTriang C)
    (φf : Af ⟶ Xc) (hφ₁ : α ≫ iV ≫ ψ = φf ≫ pG) (hφ₂ : γ ≫ φf⟦(1 : ℤ)⟧' = RP.i ≫ mG) :
    ∃ (Ua : C) (aa : Ua ⟶ V) (ca : Pt ⟶ Ua⟦(1 : ℤ)⟧) (RA : Retract Af Ua) (ua : Ua ⟶ Ua),
      Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang C ∧
      ua ≫ aa = aa ≫ (fun v : V ⟶ V => v ≫ v)^[n + kc] a ∧
      (fun v : Pt ⟶ Pt => v ≫ v)^[n + kc] u ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧' ∧
      bigJFixed_spectral_retract ua RA ∧
      aa ≫ ψ = (RA.r ≫ φf) ≫ pG ∧ ca ≫ (RA.r ≫ φf)⟦(1 : ℤ)⟧' = mG := by
  subst hiV
  obtain ⟨Ua, aa, ca, abs⟩ := distinguished_cocone_triangle₁ (ψ ≫ tG)
  have hψt : a ≫ ψ ≫ tG = (ψ ≫ tG) ≫ u := by
    rw [← Category.assoc, ha, Category.assoc, Category.assoc, hu]
  have hV' := bigJFixed_spectral_iterate hV (n + kc)
  have hP' : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[n + kc] u) RP := by
    rw [Function.iterate_add_apply]
    exact bigJFixed_spectral_iterate hP n
  obtain ⟨RA, dA, m1, m2, hA, e1, -, -, e4⟩ := bigJFixed_spectral_cocone abs _ _
    (bigJFixed_iterate_square_comm hψt (n + kc)) RV RP hV' hP' fix
  obtain ⟨c1, c2⟩ := bigJFixed_spectral_cocone_map hm abs _ _ _
    (bigJFixed_iterate_square_comm ha (n + kc))
    (bigJFixed_iterate_square_kill_right l pG (n + kc) hpl)
    (bigJFixed_iterate_square_kill u mG (n + kc) hum) RV RP hP' RA dA m1 hA e1 e4 φf hφ₁ hφ₂
  exact ⟨Ua, aa, ca, RA, dA, abs, m1, m2, hA, c1, c2⟩

end HodgeAtoms.Stack
