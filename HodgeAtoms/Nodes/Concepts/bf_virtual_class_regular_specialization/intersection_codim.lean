module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
import TauCeti.Topology.Sober

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- A point of ambient codimension two on an integral divisor has
codimension one there and is generic on any proper closed subscheme
of the divisor containing it. -/
theorem regularSpecialization_intersectionCodim {D B Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B]
    (i : B ⟶ Y) [IsClosedImmersion i] (j : D ⟶ B) [IsClosedImmersion j]
    (d : D) (hi : coheight (i (genericPoint B)) = 1)
    (hd : coheight (i (j d)) = 2) (hj : genericPoint B ∉ Set.range j) :
    d ∈ genericPoints D ∧ coheight (j d) = 1 := by
  have h := Stacks.Chow.isImmediateSpecialization_of_coheight_eq_one_of_coheight_eq_two hd hi
    ((genericPoint_specializes (j d)).map i.continuous)
  have step (b : B) (hb : b ⤳ j d) : b = genericPoint B ∨ b = j d := by
    exact (h.2.2 (i b) ((genericPoint_specializes b).map i.continuous)
      (hb.map i.continuous)).imp (fun e => i.isClosedEmbedding.injective e) (fun e => i.isClosedEmbedding.injective e)
  refine ⟨TauCeti.mem_genericPoints_iff.mpr ?_,
    (Stacks.Chow.coheight_eq_one_iff_isImmediateSpecialization_genericPoint _).mpr
      ⟨genericPoint_specializes _, fun he => hj ⟨d, he.symm⟩, fun b _ => step b⟩⟩
  intro z hz
  exact j.isClosedEmbedding.injective ((step (j z) (hz.map j.continuous)).resolve_left
    fun he => hj ⟨z, he⟩)

end HodgeAtoms.Stack
