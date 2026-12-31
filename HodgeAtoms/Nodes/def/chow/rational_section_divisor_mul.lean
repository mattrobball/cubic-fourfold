module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# Two rational sections have divisors differing by a principal cycle

Let `W` be an integral locally Noetherian scheme and `M` an invertible `𝒪_W`-module. Two nonzero
rational sections `e`, `e'` of `M` differ by a nonzero rational function `f` (`e' = f⁻¹ e` in the
convention below), and then `div_M(e') = div_M(e) + div(f)`. This is the well-definedness argument
of [Stacks, Tag 02SJ and the discussion after it](https://stacks.math.columbia.edu/tag/02SJ).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/AlgebraicGeometry/Chow/DivisorOfInvertibleSheaf.lean
(`Stacks.Chow.firstChernClassCapFundamental_eq`), Apache-2.0. Modified: restated on TauCeti's
rational trivializations and Mathlib's algebraic cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (M : W.Modules)
  [SheafOfModules.isInvertible W M]

/-- **Divisors of two rational sections differ by a principal cycle.** For two rank-one
trivializations `e`, `e'` of an invertible module `M` on dense opens of an integral locally
Noetherian scheme, there is a nonzero rational function `f` with
`div_M(e') = div_M(e) + div(f)`. -/
@[blueprint "def.chow.rational_section_divisor_mul"]
theorem rationalSectionDivisor_eq_add_div {U U' : W.Opens}
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set W))
    (e' : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U') PUnit ≅ M.over U')
    (hU' : Dense (U' : Set W)) :
    ∃ f : W.functionFieldˣ,
      rationalSectionDivisor M e' hU' = rationalSectionDivisor M e hU + AlgebraicCycle.div f := by
  have : Nonempty U := hU.nonempty.to_subtype
  -- The transition ratio of a local basis read against `e` and against `e'` does not depend on
  -- the local basis: compare any local basis `t` with `e` itself on their (nonempty) overlap.
  have key : ∀ (V : W.Opens) [Nonempty V]
      (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V),
      trivializationGeneratorRationalUnit M e hU t * trivializationGeneratorRationalUnit M e' hU' e =
        trivializationGeneratorRationalUnit M e' hU' t *
          trivializationGeneratorRationalUnit M e hU e := by
    intro V _ t
    have : Nonempty (V ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
      (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp ‹_›))
    obtain ⟨u, hu, -⟩ := existsUnique_map_trivializationGenerator_eq_smul M t e
      (homOfLE inf_le_left) (homOfLE inf_le_right)
    have h₁ := congrArg (rationalFunction M e hU (V ⊓ U)) hu
    have h₂ := congrArg (rationalFunction M e' hU' (V ⊓ U)) hu
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at h₁ h₂
    ext
    rw [Units.val_mul, Units.val_mul, h₁, h₂]
    ring
  refine ⟨trivializationGeneratorRationalUnit M e hU e *
    (trivializationGeneratorRationalUnit M e' hU' e)⁻¹, ?_⟩
  ext x
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hk := key V t
  have hinv : (trivializationGeneratorRationalUnit M e' hU' t)⁻¹ =
      (trivializationGeneratorRationalUnit M e hU t)⁻¹ *
        (trivializationGeneratorRationalUnit M e hU e *
          (trivializationGeneratorRationalUnit M e' hU' e)⁻¹) := by
    have hd : trivializationGeneratorRationalUnit M e' hU' t =
        trivializationGeneratorRationalUnit M e hU t * trivializationGeneratorRationalUnit M e' hU' e *
          (trivializationGeneratorRationalUnit M e hU e)⁻¹ := by
      rw [hk, mul_inv_cancel_right]
    rw [hd]
    simp only [mul_inv_rev, inv_inv]
    ac_rfl
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply,
    rationalSectionDivisor_apply M e' hU' t hxV, rationalSectionDivisor_apply M e hU t hxV, hinv,
    Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]

end HodgeAtoms.Chow
