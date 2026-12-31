module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-!
The action map on the existing relative projective bundle is obtained from the
canonical comparison for the projection pullback, followed by the existing
projective-bundle map induced by the given coherent linearization.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action"]
noncomputable def inducedProjectiveBundleAction {R : Type} [CommRing R]
    {X : Scheme} (p : X ⟶ S[R])
    [ModObj G[R] (Over.mk p)] (E : X.Modules)
    (L : HodgeAtoms.CoherentLinearizationGeneral (G := G[R]) p E) :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := L.isCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    let q := (Over.forget S[R]).map (snd G[R] (Over.mk p))
    pullback E.projectiveBundleπ q ⟶ E.projectiveBundle :=
  inducedProjectiveBundleActionGeneral (G := G[R]) p E L

end HodgeAtoms

end
