module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Unit

public noncomputable section

open CategoryTheory MonoidalCategory Limits MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an ideal sheaf `I` on a scheme `X`, the canonical section of the internal Hom
`Hom(I, O_X)`: it is the `X`-linear functional sending a local section of `I` to itself
inside `O_X`. -/
noncomputable def idealDualSection {X : Scheme.{u}} (I : X.IdealSheafData) :
    (Scheme.Modules.unit X) ⟶ (ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X) :=
  (ihom.adjunction (C := X.Modules) I.sheaf).homEquiv _ _
    ((ρ_ I.sheaf).hom ≫ I.sheafι)

/-- Unfolding of the canonical section of the internal Hom `Hom(I, O_X)`: it is the curry of
`(ρ_ I.sheaf).hom ≫ I.sheafι`. -/
theorem idealDualSection_def {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealDualSection I = curry ((ρ_ I.sheaf).hom ≫ I.sheafι) := by rfl

/-- The map `O_X ⟶ Hom(I, O_X) ⊞ Hom(J, O_X)` whose two components are the canonical
inclusion sections of the ideal sheaves `I` and `J`. -/
noncomputable def expansionSheafMap (X : Scheme.{u}) (I J : X.IdealSheafData) :
    (Scheme.Modules.unit X) ⟶
      ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)) ⊞
        ((ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)) :=
  biprod.lift (idealDualSection I) (idealDualSection J)

/-- Unfolding of the expansion sheaf map as the lift of the two canonical sections. -/
theorem expansionSheafMap_def (X : Scheme.{u}) (I J : X.IdealSheafData) :
    expansionSheafMap X I J = biprod.lift (idealDualSection I) (idealDualSection J) := by
  rfl

/-- The sheaf of modules `K` of the section expansion on a scheme `X` for two ideal sheaves
`I` and `J`: the quotient of `Hom(I, O_X) ⊞ Hom(J, O_X)` by the image of the pair of
canonical inclusion sections. -/
noncomputable def expansionSheaf (X : Scheme.{u}) (I J : X.IdealSheafData) : X.Modules :=
  cokernel (expansionSheafMap X I J)

/-- The expansion sheaf is the cokernel of the expansion sheaf map. -/
theorem expansionSheaf_def (X : Scheme.{u}) (I J : X.IdealSheafData) :
    expansionSheaf X I J = cokernel (expansionSheafMap X I J) := by
  rfl

/-- The expansion sheaf of two finitely presented ideal sheaves is quasi-coherent. -/
instance expansionSheaf_isQuasicoherent (X : Scheme.{u}) (I J : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    (expansionSheaf X I J).IsQuasicoherent := by
  change (cokernel (expansionSheafMap X I J)).IsQuasicoherent
  infer_instance

end HodgeAtoms.Stack
