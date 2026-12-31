module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The character weights occurring at a point of the projective bundle of a linearized sheaf on a
base with trivial torus action: those `b` for which, in some affine chart containing the point,
a degree-one section from the weight-`b` summand does not vanish at the point. -/
@[blueprint "occurring_character_weights"]
def occurringCharacterWeights {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) : Set ℤ :=
  {b | ∃ (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U)),
    (projectiveBundleGluingData E).cover.f U q = pt ∧
    ∃ s : Γ((D.summand b).toSheafOfModules, U),
      SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
        (Scheme.Modules.Hom.app (D.summand b).ι U s) ∉ q.asHomogeneousIdeal.toIdeal}

end HodgeAtoms
