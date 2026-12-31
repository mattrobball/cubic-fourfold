module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_norm
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.reduced_fibre_tensor
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import Mathlib.RingTheory.KrullDimension.Zero

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Products of norms in finite fibres commute with Cartesian base change
along a smooth map at points of equal finite codimension. -/
theorem regularSpecialization_smoothFibreNorm
    {X Y X' Y' : Scheme.{0}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback f p' p g) [Smooth g] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (y : Y') (hne : Order.coheight (g y) ≠ ⊤) (hd : Order.coheight y = Order.coheight (g y)) :
    let K := Y.residueField (g y)
    let M := Y'.residueField y
    letI := (g.residueFieldMap y).hom.toAlgebra
    let I := {x : X // p x = g y}
    let J := {x : X' // p' x = y}
    let L := fun i : I => X.residueField i.val
    let N := fun j : J => X'.residueField j.val
    let q := fun j : J => (⟨f j.val, show p (f j.val) = g y from
      (congrArg (fun r : X' ⟶ Y => r j.val) sq.w).trans (congrArg g j.property)⟩ : I)
    letI := fun i : I => ((Y.residueFieldCongr i.property).inv ≫ p.residueFieldMap i.val).hom.toAlgebra
    letI := fun j : J => ((Y'.residueFieldCongr j.property).inv ≫ p'.residueFieldMap j.val).hom.toAlgebra
    ∀ [Fintype I] [Fintype J] [∀ i : I, FiniteDimensional K (L i)]
      [∀ j : J, FiniteDimensional M (N j)]
      (t : ∀ i, (L i)ˣ) (s : ∀ j, (N j)ˣ),
      (∀ j : J, f.residueFieldMap j.val (t (q j)).val = (s j).val) →
      Units.map (g.residueFieldMap y).hom.toMonoidHom
        (∏ i : I, Units.map (Algebra.norm K : L i →* K) (t i)) =
        ∏ j : J, Units.map (Algebra.norm M : N j →* M) (s j) := by
  intro K M I J L N q fI fJ lfin nfin t s hs
  let km := (g.residueFieldMap y).hom.toAlgebra
  let kl := fun i : I => ((Y.residueFieldCongr i.property).inv ≫ p.residueFieldMap i.val).hom.toAlgebra
  have gener := Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_of_coheight_eq g hne hd
  have hz := (Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ _).mpr gener
  have low : Ring.KrullDimLE 0 ((g.fiber (g y)).presheaf.stalk (g.asFiber y)) :=
    Ring.krullDimLE_iff.mpr (by rw [hz, Nat.cast_zero])
  have sm : Smooth (g.fiberToSpecResidueField (g y)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    infer_instance
  have hr := (g.fiberToSpecResidueField (g y)).isReduced_of_smooth
  have field : IsField ((g.fiber (g y)).presheaf.stalk (g.asFiber y)) :=
    Ring.KrullDimLE.isField_of_isReduced
  have red := regularSpecialization_reducedFibreTensor g y field (∀ i, L i)
  exact @regularSpecialization_fibreNorm X Y X' Y' p p' f g sq y fI fJ lfin nfin red t s hs

end HodgeAtoms
