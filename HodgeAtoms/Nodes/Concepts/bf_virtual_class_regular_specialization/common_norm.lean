module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.branch_unit
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_fibre_norm
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FibreSumTerm

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A smooth Cartesian comparison of the common loci preserves the product
of the norms of all normalized tame units at equal finite codimension. -/
theorem regularSpecialization_commonNorm
    {X X' Z Z' : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral X']
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsNormalScheme X] [IsNormalScheme X']
    {f : Z' ⟶ Z} (i : Z ⟶ X) (i' : Z' ⟶ X') (h : X' ⟶ X) [Smooth h] [IsDominant h]
    (hi : f ≫ i = i' ≫ h) (a b : X.functionFieldˣ)
    {Y Y' : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    {p : Z ⟶ Y} {p' : Z' ⟶ Y'} {g : Y' ⟶ Y} [LocallyQuasiFinite p] [LocallyQuasiFinite p']
    (sq : IsPullback f p' p g) [Smooth g] (y : Y')
    (hne : Order.coheight (g y) ≠ ⊤) (hd : Order.coheight y = Order.coheight (g y)) :
    let I := {z : Z // p z = g y}
    let J := {z : Z' // p' z = y}
    letI := fun z : I => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
    letI := fun z : J => ((Y'.residueFieldCongr z.property).inv ≫ p'.residueFieldMap z.val).hom.toAlgebra
    ∀ [Fintype I] [Fintype J] (t : ∀ z : I, (Z.residueField z.val)ˣ)
      (s : ∀ z : J, (Z'.residueField z.val)ˣ)
      (ht : ∀ z : I, Order.coheight (i z.val) = 1) (hs : ∀ z : J, Order.coheight (i' z.val) = 1),
      (∀ z : I, (t z).val = i.residueFieldMap z.val ((cycleComponentFunctionFieldEquiv (i z.val)).symm
        (tameResidue X (i z.val) (ht z) a b).val)) →
      (∀ z : J, (s z).val = i'.residueFieldMap z.val ((cycleComponentFunctionFieldEquiv (i' z.val)).symm
        (tameResidue X' (i' z.val) (hs z) (Units.map h.functionFieldMap.hom.toMonoidHom a)
          (Units.map h.functionFieldMap.hom.toMonoidHom b)).val)) →
      Units.map (g.residueFieldMap y).hom.toMonoidHom
        (∏ z : I, Units.map (Algebra.norm (Y.residueField (g y)) :
          Z.residueField z.val →* Y.residueField (g y)) (t z)) =
        ∏ z : J, Units.map (Algebra.norm (Y'.residueField y) :
          Z'.residueField z.val →* Y'.residueField y) (s z) := by
  intro I J fI fJ t s ht hs ht' hs'
  have fin {U V : Scheme.{0}} (r : U ⟶ V) [LocallyQuasiFinite r] (v : V) (z : U) (e : r z = v) :
      letI := ((V.residueFieldCongr e).inv ≫ r.residueFieldMap z).hom.toAlgebra
      Module.Finite (V.residueField v) (U.residueField z) := by
    subst v
    exact Stacks.AlgebraicGeometry.module_finite_residueFieldMap r z
  refine @regularSpecialization_smoothFibreNorm Z Y Z' Y' p p' f g sq _ _ _ y hne hd fI fJ
    (fun z => fin p _ _ z.property) (fun z => fin p' _ _ z.property) t s ?_
  intro z
  rw [ht', hs']
  exact regularSpecialization_branchUnit i i' h hi a b z.val _ _

end HodgeAtoms
