module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

universe u

noncomputable section

/-- For a scheme `X` over `Spec k`, a `k`-module `V`, a sheaf of modules `S` with a map
`inc : S ⟶ 𝒪_X ⊗_k V`, and a homogeneous form `P` of degree `d` on `V`, the global section `σ_P`
of the native sheaf symmetric power `Symᵈ(S∨)`: the constant section of
`Symᵈ((𝒪_X ⊗_k V)∨)` defined by `P`, followed by the induced symmetric-power map of the transpose
of `inc`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section"]
def formSection {X : Scheme.{u}} {k : Type u} [CommRing k]
    (q : X ⟶ Spec (CommRingCat.of k)) (V : Type u) [AddCommGroup V] [Module k V]
    (S : X.Modules)
    (inc : S ⟶ (Scheme.Modules.pullback q).obj (tilde (ModuleCat.of (CommRingCat.of k) V)))
    (d : ℕ) (P : SymmetricAlgebra k (Module.Dual k V))
    (hP : P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V) d) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (SheafOfModules.symmetricPower X.sheaf d).obj (SheafOfModules.dual (R := X.sheaf) S) :=
  let triv : X.Modules := (Scheme.Modules.pullback q).obj
    (tilde (ModuleCat.of (CommRingCat.of k) V))
  let D : X.Modules := (ihom triv).obj (𝟙_ X.Modules)
  let c : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) D.val (op ⊤)).symmetricPower d :=
    ⟨SymmetricAlgebra.mapₛₗ (constantDualSection q V) P,
      TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hP⟩
  let constant : SheafOfModules.unit X.ringCatSheaf ⟶
      (SheafOfModules.symmetricPower X.sheaf d).obj D :=
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm
      (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d D) (op ⊤) c)
  constant ≫ (SheafOfModules.symmetricPower X.sheaf d).map ((pre inc).app (𝟙_ X.Modules))

end

end HodgeAtoms
