module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- Membership in the occurring character weights: some affine chart point over the given point
on which a section of the weight summand does not vanish. -/
@[blueprint "occurring_character_weights_mem_iff"]
theorem mem_occurringCharacterWeights_iff {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) (b : ℤ) :
    b ∈ occurringCharacterWeights p E L haq D pt ↔
      ∃ (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U)),
        (projectiveBundleGluingData E).cover.f U q = pt ∧
        ∃ s : Γ((D.summand b).toSheafOfModules, U),
          SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
            (Scheme.Modules.Hom.app (D.summand b).ι U s) ∉ q.asHomogeneousIdeal.toIdeal :=
  Iff.rfl

end HodgeAtoms
