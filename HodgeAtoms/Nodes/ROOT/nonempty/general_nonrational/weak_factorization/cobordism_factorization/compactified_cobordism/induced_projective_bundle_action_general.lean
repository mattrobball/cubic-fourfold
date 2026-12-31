module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-!
The action map on the existing relative projective bundle is obtained from the
canonical comparison for the projection pullback, followed by the existing
projective-bundle map induced by the given coherent linearization.
-/
@[blueprint "induced_projective_bundle_action_general"]
noncomputable def inducedProjectiveBundleActionGeneral {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S)
    [ModObj G (Over.mk p)] (E : X.Modules)
    (L : HodgeAtoms.CoherentLinearizationGeneral (G := G) p E) :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := L.isCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    let q := (Over.forget S).map (snd G (Over.mk p))
    pullback E.projectiveBundleπ q ⟶ E.projectiveBundle := by
  letI : E.IsQuasicoherent :=
    (by
      let : SheafOfModules.IsCoherent E := L.isCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
  let q := (Over.forget S).map (snd G (Over.mk p))
  let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
  let qE := (Scheme.Modules.pullback q).obj E
  have hComparison :=
    HodgeAtoms.existsUnique_projectiveBundleBaseChange_chartCanonical
      q E qE (Iso.refl qE)
  let hqE : qE.IsQuasicoherent := Classical.choose hComparison
  letI : qE.IsQuasicoherent := hqE
  let comparison := Classical.choose
    (ExistsUnique.exists (Classical.choose_spec hComparison))
  let iso : (Scheme.Modules.pullback a).obj E ≅ qE := L.pullbackIso
  exact comparison.inv ≫
    AlgebraicGeometry.Scheme.Modules.projectiveBundleMap
      a E qE iso.hom

end HodgeAtoms

end
