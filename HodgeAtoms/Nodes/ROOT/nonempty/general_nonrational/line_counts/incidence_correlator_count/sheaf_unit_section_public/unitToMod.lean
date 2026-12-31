module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-! Sheaves of modules on a scheme: the map from the structure sheaf given by a global section, and how pullbacks of local trivializations restrict to opens. Shared by the bidegree projection and the incidence class proofs. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Classical

universe u

namespace HodgeAtoms.LineIncidence

/-- The morphism `𝒪_Y ⟶ M` attached to a global section `s` of `M`: this is TauCeti's
`Scheme.Modules.unitHomEquivTop.symm s`. -/
@[expose] def unitToMod {Y : Scheme.{u}} (M : Y.Modules) (s : Γ(M, ⊤)) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ M :=
  (Scheme.Modules.unitHomEquivTop M).symm s

lemma unitToMod_val_app {Y : Scheme.{u}} (M : Y.Modules) (s : Γ(M, ⊤)) (U : Y.Opens)
    (r : Γ(Y, U)) :
    (unitToMod M s).val.app (op U) r = r • M.presheaf.map U.leTop.op s :=
  Scheme.Modules.unitHomEquivTop_symm_val_app M s U r













end HodgeAtoms.LineIncidence
