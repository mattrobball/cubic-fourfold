module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


variable {Q : StackInGroupoids.{0}} {n : ℕ} {I : Type*}
    {X U G P : D[Q]} (src : Prop)
    (B Pi Gi : Fin (n+1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i)
    (li : ∀ i, Gi i ⟶ Gi i) (ψi : ∀ i, complexDual (B i) ⟶ Gi i)
    (pi : ∀ i, X ⟶ Gi i) (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧)
    (p : X ⟶ G) (t : G ⟶ P) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin n → I → D[Q]) (res : ∀ i, U ⟶ B i)

/-- The obstruction comparison and the extension under the centre
use the same map on domains for each character. The latter comparison
is needed only under the source hypothesis. -/
def bigJFixed_based_chain : Prop :=
  ∀ ι, ∃ d, bigJFixed_coupled B Pi Gi τ li ψi t l ψ (s ι)
    (List.ofFn fun j => L j ι).reverse res d ∧
    (src → bigJFixed_extension_path (fun A : D[Q] => A.IsGE (-1)) Pi mi
      (pi 0) (ψi 0) p t (complexDualMap (res 0) ≫ ψ) d)

end HodgeAtoms.Stack
