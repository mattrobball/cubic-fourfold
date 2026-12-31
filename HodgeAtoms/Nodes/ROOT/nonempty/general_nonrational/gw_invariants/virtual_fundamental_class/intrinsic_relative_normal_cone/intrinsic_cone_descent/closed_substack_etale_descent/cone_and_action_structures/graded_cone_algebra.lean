module

public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.DegreeOne
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Cones

universe u

/-! ## (1) Graded cone algebras and their cones -/

/-- A graded cone algebra on a scheme `U`: the library's graded
quasi-coherent `𝒪_U`-algebra `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra U`
(written `QuasiCoherentGradedAlgebra U` in this project) bundled with the
three cone conditions the library algebra does not include: its degree-0
component is `𝒪_U` (the structure-map identification), its degree-1 component
is coherent, and it is locally generated as an algebra by its degree-1
component. -/
structure GradedConeAlgebra (U : Scheme.{u}) where
  /-- The underlying graded quasi-coherent `𝒪_U`-algebra. -/
  B : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra U
  /-- The structure-map identification `B₀ = 𝒪_U`. -/
  zeroComponent : IsIso (TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.one B)
  /-- The degree-1 component is coherent. -/
  oneComponent_coherent : SheafOfModules.IsCoherent.{u} (B.obj.X 1)
  /-- Locally generated as an algebra by `B₁`: the graded algebra is generated in degree one. -/
  generatedInDegreeOne : B.obj.IsGeneratedInDegreeOne

end HodgeAtoms.Cones
