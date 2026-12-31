module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.stage
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.BlowUp.Defs

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- `f` is one elementary step from stage `s` to stage `t`: it is over `ℂ`, it is an isomorphism
from the marked open of `s` onto the marked open of `t`, it extends the partial isomorphism from
the base, and it is an isomorphism, a blowdown, or a blowup, with a smooth irreducible proper
center disjoint from the marked open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step"]
def IsFactorStep {X : Over 𝐒} (s t : FactorStage 𝐒 X)
    (f : s.obj.left.PartialIso t.obj.left) : Prop :=
  f.IsOver s.obj.hom t.obj.hom ∧
  s.marked ≤ f.source ∧
  t.marked ≤ f.target ∧
  f.iso.hom ''ᵁ (f.source.ι ⁻¹ᵁ s.marked) = f.target.ι ⁻¹ᵁ t.marked ∧
  t.fromBase = s.fromBase.trans f ∧
  ((∃ e : s.obj.left ≅ t.obj.left,
      f.toRationalMap = e.hom.toRationalMap ∧ e.hom ≫ t.obj.hom = s.obj.hom) ∨
    (∃ (C : t.obj.left.IdealSheafData) (b : s.obj.left ⟶ t.obj.left),
      C.support ≠ ⊤ ∧
      Smooth (C.subschemeι ≫ t.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set t.obj.left) (t.marked : Set t.obj.left) ∧
      f.toRationalMap = b.toRationalMap ∧
      b ≫ t.obj.hom = s.obj.hom ∧
      ∃ e : s.obj.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b) ∨
    (∃ (C : s.obj.left.IdealSheafData) (b : t.obj.left ⟶ s.obj.left),
      C.support ≠ ⊤ ∧
      Smooth (C.subschemeι ≫ s.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set s.obj.left) (s.marked : Set s.obj.left) ∧
      f.symm.toRationalMap = b.toRationalMap ∧
      b ≫ s.obj.hom = t.obj.hom ∧
      ∃ e : t.obj.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b))

end HodgeAtoms
