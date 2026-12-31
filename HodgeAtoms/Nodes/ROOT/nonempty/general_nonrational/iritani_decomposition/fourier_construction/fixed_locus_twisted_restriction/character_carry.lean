module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- A character summand of an operator on `W`, pulled back to a test stack and
carried along an isomorphism of the pulled complex with a complex `T`, is a
character summand of the conjugated operator on `T`, for the scalar of the test stack. -/
theorem bigJFixed_character_carry {S : Scheme.{0}} {W Q : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hQ : IsDeligneMumford Q) (r : StackInGroupoids.Hom Q W)
    (f : StackInGroupoids.Hom W (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (g : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (hg : r.vcomp f = g) (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    {C N : D[W]} {T : D[Q]} (P : Retract N C) (b : C ⟶ C)
    (h : bigJFixed_spectral_retract (b - derivedUnitAction (Z := W) (dmMonomialEndo f χ) C) P)
    (E : (dmStackDerivedPullback r hW hQ).obj C ≅ T) :
    bigJFixed_spectral_retract
      (E.inv ≫ (dmStackDerivedPullback r hW hQ).map b ≫ E.hom -
        derivedUnitAction (Z := Q) (dmMonomialEndo g χ) T)
      ((P.map (dmStackDerivedPullback r hW hQ)).trans E.retract) := by
  have h1 := bigJFixed_character_pull r hW hQ f g hg χ P b h
  have h2 := bigJFixed_spectral_transport _ E.symm _ h1
  have eq : E.symm.hom ≫ ((dmStackDerivedPullback r hW hQ).map b -
      derivedUnitAction (Z := Q) (dmMonomialEndo g χ) ((dmStackDerivedPullback r hW hQ).obj C)) ≫
      E.symm.inv = E.inv ≫ (dmStackDerivedPullback r hW hQ).map b ≫ E.hom -
        derivedUnitAction (Z := Q) (dmMonomialEndo g χ) T := by
    rw [Iso.symm_hom, Iso.symm_inv, Preadditive.sub_comp, Preadditive.comp_sub,
      derivedUnitAction_naturality E.hom, Iso.inv_hom_id_assoc]
  rw [← eq]
  exact h2

end HodgeAtoms.Stack
