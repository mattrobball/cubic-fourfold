module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- An over-base morphism of projective bundles intertwines the lifted actions
when the square with the pullback of the morphism along the projection commutes. -/
@[blueprint "projective_bundle_action_commutation"]
noncomputable def ProjectiveBundleActionCommutation {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] (E F : X.Modules)
    (L : CoherentLinearizationGeneral (G := G) p E)
    (M : CoherentLinearizationGeneral (G := G) p F) :
    letI : SheafOfModules.IsCoherent E := L.isCoherent
    letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    letI : SheafOfModules.IsCoherent F := M.isCoherent
    letI : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
    (f : E.projectiveBundle ⟶ F.projectiveBundle) →
      f ≫ F.projectiveBundleπ = E.projectiveBundleπ → Prop :=
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  letI : SheafOfModules.IsCoherent F := M.isCoherent
  letI : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  fun f h ↦
    let q := (Over.forget S).map (snd G (Over.mk p))
    inducedProjectiveBundleActionGeneral p E L ≫ f =
      pullback.map E.projectiveBundleπ q F.projectiveBundleπ q f (𝟙 _) (𝟙 _)
        (by simpa using h.symm) (by simp) ≫
        inducedProjectiveBundleActionGeneral p F M

end HodgeAtoms
