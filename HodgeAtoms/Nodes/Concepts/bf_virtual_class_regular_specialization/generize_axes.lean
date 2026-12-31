module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointCoheight
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.EmbeddingOverPoint
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.EffectiveSupportClosed
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion

public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- A codimension-one point `x` of the total space of a smooth morphism
admits a generisation `w` in the same fibre, of coheight one, whose image
in an integral scheme is still `g x`, provided no point of the fibre maps
to the generic point. -/
theorem regularSpecialization_generizeAxes {X Y Z : Scheme.{0}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Z]
    (f : X ⟶ Y) (g : X ⟶ Z) [Smooth f] (x : X)
    (hf : coheight (f x) = 1) (hg : coheight (g x) = 1)
    (avoid : ∀ w : X, f w = f x → g w ≠ genericPoint Z) :
    ∃ w : X, w ⤳ x ∧ f w = f x ∧ g w = g x ∧ coheight w = 1 := by
  obtain ⟨η, hηgen, hηspec⟩ :=
    Stacks.AlgebraicGeometry.exists_genericPoint_specializes (f.asFiber x)
  have hgen : ∀ (w : X) (y : Y), f w = y → ∀ t : f.fiber y,
      t ∈ genericPoints ↥(f.fiber y) → f.fiberι y t = w →
      f.asFiber w ∈ genericPoints ↥(f.fiber (f w)) := by
    intro w y hfw t ht hι
    subst hfw
    have hinj := (Stacks.AlgebraicGeometry.Scheme.Hom.isEmbedding_fiberι_and_pullbackSnd_fromSpecStalk f (f w)).1.injective
    have hteq : t = f.asFiber w := hinj (by rw [hι, Scheme.Hom.fiberι_asFiber])
    rwa [hteq] at ht
  set w := f.fiberι (f x) η with hwdef
  have hwf : f w = f x := Stacks.Chow.fiberι_apply_base f (f x) η
  have hwx : w ⤳ x := by
    have h := hηspec.map (f.fiberι (f x)).continuous
    rwa [Scheme.Hom.fiberι_asFiber] at h
  have hwgen : f.asFiber w ∈ genericPoints ↥(f.fiber (f.base w)) :=
    hgen w (f x) hwf η hηgen hwdef.symm
  have hco : coheight w = 1 := by
    have h := Stacks.AlgebraicGeometry.coheight_eq_coheight_base_of_asFiber_mem_genericPoints f hwgen
    rw [show coheight (f.base w) = coheight (f x) from congrArg coheight hwf, hf] at h
    exact h
  have hgw : g w = g x := by
    by_contra hne
    have hle : g x ≤ g w := hwx.map g.continuous
    have hlt : g x < g w := lt_of_le_not_ge hle fun h =>
      hne (Specializes.antisymm (hwx.map g.continuous) h).eq
    have hfin : coheight (g w) < ⊤ :=
      lt_of_le_of_lt (coheight_anti hlt.le) (by simp [hg])
    have hltc := coheight_strictAnti hlt hfin
    rw [hg] at hltc
    have hm : IsMax (g w) := coheight_eq_zero.mp (Order.lt_one_iff.mp hltc)
    exact avoid w hwf
      (Specializes.antisymm (hm (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  exact ⟨w, hwx, hwf, hgw, hco⟩

end HodgeAtoms.Stack
