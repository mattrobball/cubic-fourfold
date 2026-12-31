module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_exterior
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_gysin_congr
import StacksFrontier.AlgebraicGeometry.Chow.TripleIntersectionProductExterior
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.WeilCohomology
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- In expected dimension, matching two smooth pure schemes over a smooth
base gives the intersection of the two codimension pullbacks. -/
@[blueprint "HodgeAtoms.trrChow_intersection"]
theorem trrChow_intersection {k : Type} [Field k] {X L R : Scheme}
    (s : X ⟶ (fieldChowSituation k).S) [Smooth s] {N : ℕ}
    (hN : Stacks.AlgebraicGeometry.RelativeDimension s N)
    (a : L ⟶ X) [LocallyOfFiniteType a] (b : R ⟶ X) [LocallyOfFiniteType b]
    [Smooth (a ≫ s)] [Smooth (b ≫ s)] [Smooth (pullback.fst a b ≫ (a ≫ s))]
    {D F M : ℕ} (hL : Stacks.AlgebraicGeometry.RelativeDimension (a ≫ s) D)
    (hR : Stacks.AlgebraicGeometry.RelativeDimension (b ≫ s) F)
    (hW : Stacks.AlgebraicGeometry.RelativeDimension (pullback.fst a b ≫ (a ≫ s)) M)
    (hM : (N : ℤ) = ((D + F : ℕ) : ℤ) - M)
    (i j c d : ℤ) (hi : i + c = D) (hj : j + d = F)
    (x : chowGroup (fieldChowSituation k) (a ≫ s) i)
    (y : chowGroup (fieldChowSituation k) (b ≫ s) j) :
    let C := fieldChowSituation k
    let sW := pullback.fst a b ≫ (a ≫ s)
    chowGroupToCodimension sW (i+j-N) (c+d)
        (smoothIntersectionProductBilin C (fieldChowSituation_dimensionFunction_of_isClosed k)
          s hN a b i j x y) =
      codimensionIntersectionProduct k sW c d
        (codimensionGysin sW (a ≫ s) (f := pullback.fst a b) rfl c
          (chowGroupToCodimension (a ≫ s) i c x))
        (codimensionGysin sW (b ≫ s) (f := pullback.snd a b)
          (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) d
          (chowGroupToCodimension (b ≫ s) j d y)) := by
  intro C sW
  let t := pullback.fst (a ≫ s) (b ≫ s) ≫ (a ≫ s)
  let u := fibreProductToExteriorProduct s a b
  let : LocallyOfFiniteType u := locallyOfFiniteType_fibreProductToExteriorProduct s a b
  have hu : u ≫ t = sW := fibreProductToExteriorProduct_comp_structure s a b
  have ht := relativeDimension_prodBase k (a ≫ s) (b ≫ s) hL hR
  rw [Nat.add_comm F D] at ht
  have hg := trrChow_intersection_gysin s hN a b i j x y u hu
    (pullbackDiagonalMapIdIso_hom_comp_fibreProductToExteriorProduct s a b) M (D+F) hW ht hM
  rw [hg, trrChow_gysin sW t hu hW ht (i+j) (c+d) N (by omega) hM,
    trrChow_exterior (a ≫ s) (b ≫ s) hL hR i j c d hi hj x y,
    codimensionGysin_codimensionIntersectionProduct,
    ← codimensionGysin_comp, ← codimensionGysin_comp]
  exact congrArg₂ (fun v w => codimensionIntersectionProduct k sW c d v w)
    (trrChow_gysin_congr rfl (fibreProductToExteriorProduct_fst s a b) _ _ HEq.rfl)
    (trrChow_gysin_congr rfl (fibreProductToExteriorProduct_snd s a b) _ _ HEq.rfl)

end HodgeAtoms
