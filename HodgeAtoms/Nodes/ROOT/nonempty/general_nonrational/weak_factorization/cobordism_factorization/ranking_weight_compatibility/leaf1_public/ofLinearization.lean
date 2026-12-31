module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_projectors_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_subsheaves_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_character_comodules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

public section

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))


/-- Assemble the weight decomposition of a coherent linearization over a commutative ring `R`. -/
@[irreducible]
noncomputable def CharacterWeightDecomposition.ofLinearization
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) :
    CharacterWeightDecomposition p E L haq :=
  Classical.choice (show Nonempty (CharacterWeightDecomposition p E L haq) from by
    obtain ⟨ρ, κ, hκ, hρ, hres⟩ := normalized_affine_character_comodules p E L haq
    obtain ⟨W, hW⟩ := character_weight_subsheaves_exist p E L haq ρ κ hκ hρ hres
    obtain ⟨P, hsplit, horth, hP⟩ :=
      character_weight_projectors_exist p E L haq ρ κ hκ hρ hres W hW
    exact ⟨{
      summand := W
      projection := P
      inclusion_projection := hsplit
      orthogonal := horth
      direct_sum := character_weight_coproduct_is_iso p E L haq ρ κ hκ hρ hres W hW P
        hsplit horth hP
      on_affines := ⟨ρ, κ, hκ, hρ, hW, hP⟩ }⟩)

end HodgeAtoms
