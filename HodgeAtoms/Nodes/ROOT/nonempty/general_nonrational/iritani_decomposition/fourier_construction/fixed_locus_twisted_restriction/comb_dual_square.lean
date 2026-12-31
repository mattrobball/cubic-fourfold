module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {Q : StackInGroupoids.{0}}

/-- The dual of a comb of restrictions, cut by retracts that the arrows
respect, is the diagonal arrow between the cut direct sums. -/
theorem bigJFixed_comb_dual_square {n : ℕ} {U W X Y : D[Q]} {B Pi F Yi : Fin (n + 1) → D[Q]}
    (res : ∀ i, U ⟶ B i) (f : complexDual U ⟶ X) (g : ∀ i, complexDual (B i) ⟶ Pi i)
    (d : X ⟶ ⨁ Pi)
    (h : ∀ i, complexDualMap (res i) ≫ f ≫ d = g i ≫ biproduct.ι Pi i)
    (P : Retract W U) (R : ∀ i, Retract (F i) (B i)) (s : ∀ i, W ⟶ F i)
    (hs : ∀ i, res i ≫ (R i).r = P.r ≫ s i)
    (L : Retract Y X) (M : Retract (⨁ Yi) (⨁ Pi)) (T : ∀ i, Retract (Yi i) (Pi i))
    (hM : M.i = biproduct.map (fun i => (T i).i))
    (hf : complexDualMap P.r ≫ f ≫ L.r ≫ L.i = complexDualMap P.r ≫ f)
    (hg : ∀ i, complexDualMap (R i).r ≫ g i ≫ (T i).r ≫ (T i).i =
      complexDualMap (R i).r ≫ g i) :
    biproduct.desc (fun i => complexDualMap (s i)) ≫
        (complexDualMap P.r ≫ f ≫ L.r) ≫ L.i ≫ d ≫ M.r =
      biproduct.map (fun i => complexDualMap (R i).r ≫ g i ≫ (T i).r) :=
  bigJFixed_comb_square (fun i => complexDualMap (s i)) (complexDualMap P.r)
    (fun i => complexDualMap (R i).r) (fun i => complexDualMap (res i))
    (fun i => by rw [← complexDualMap_comp, ← complexDualMap_comp, hs]) f g d h L M T hM hf hg

end HodgeAtoms.Stack
