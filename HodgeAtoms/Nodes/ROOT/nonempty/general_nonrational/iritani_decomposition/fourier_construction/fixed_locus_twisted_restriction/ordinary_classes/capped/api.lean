module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The capped source is the character cap power applied to the ordered
Chern word cap. -/
theorem bigJFixed_capped_source_eq {n : ℕ} (X : AffineEquivariantDMStack ℂ 1)
    (vX : equivariantChowTotalModule X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (k : Fin n → ℕ) (m : ℕ) :
    bigJFixed_capped_source X vX L k m =
      (equivariantOpCap X
        (equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator (r := 1)
            (Finsupp.single (ULift.up (0 : Fin 1)) 1))) ^ m)
        (equivariantOpCap X
          (((List.ofFn fun i => List.replicate (k i) i).flatten.reverse.map
            (fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
              Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
                (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
                  equivariantOperationalChowRing X))).prod) vX) := by
  rfl

end HodgeAtoms
