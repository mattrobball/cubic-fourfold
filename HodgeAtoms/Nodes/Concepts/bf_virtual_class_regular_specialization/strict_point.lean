module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_function
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.intersection_codim
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.CartesianSquare
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLine
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- A strict component through the evaluation point meets the zero
scheme of the other parameter there in a generic point. -/
theorem regularSpecialization_strictPoint {Y A : Scheme.{0}}
    (i : A ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i]
    (g : A.presheaf.obj (op ⊤))
    (ζ : Zp[A, 𝟙 A, g].subscheme)
    (z : A) (hz : z ∉ Set.range Zs[A, g].subschemeι.base)
    (e : cycleComponent Y (i z) ⟶ A)
    (he : e ≫ i = cycleComponentι Y (i z))
    (h₁ : coheight (i z) = 1)
    (h₂ : coheight (i (Zp[A, 𝟙 A, g].subschemeι ζ)) = 2)
    (hc : i (Zp[A, 𝟙 A, g].subschemeι ζ) ∈ closure {i z}) :
    let j := Zp[A, e, g].subschemeι
    ∃ d, d ∈ genericPoints Zp[A, e, g].subscheme ∧ coheight (j d) = 1 ∧
      e (j d) = Zp[A, 𝟙 A, g].subschemeι ζ := by
  intro j
  let B := cycleComponent Y (i z)
  let b := cycleComponentι Y (i z)
  let x := Zp[A, 𝟙 A, g].subschemeι ζ
  have gen : b (genericPoint B) = i z :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
  have eb (t : B) : i (e t) = b t := congrArg (fun f : B ⟶ Y => f t) he
  have mem : i x ∈ Set.range b := by rw [range_cycleComponentι]; exact hc
  obtain ⟨t, ht⟩ := mem
  have et : e t = x := i.isClosedEmbedding.injective ((eb t).trans ht)
  let L := Stacks.AlgebraicGeometry.Scheme.unitModule A
  have ran : Set.range j = e ⁻¹' Set.range Zs[A, g].subschemeι :=
    Stacks.Chow.range_fst_of_isPullback (Stacks.Divisors.isPullback_zeroSchemePullbackMap e L g)
  have hm : t ∈ Set.range j := by
    rw [ran, Set.mem_preimage, et]
    exact ⟨Stacks.Divisors.zeroSchemePullbackMap (𝟙 A) L g ζ,
      (congrArg (fun f => f.base ζ)
        (Stacks.Divisors.isPullback_zeroSchemePullbackMap (𝟙 A) L g).w).symm⟩
  obtain ⟨d, rfl⟩ := hm
  have hn : genericPoint B ∉ Set.range j := by
    rw [ran, Set.mem_preimage, i.isClosedEmbedding.injective ((eb _).trans gen)]
    exact hz
  have h := regularSpecialization_intersectionCodim b j d ((congrArg coheight gen).trans h₁) (by rw [ht]; exact h₂) hn
  exact ⟨d, h.1, h.2, et⟩

end HodgeAtoms.Stack
