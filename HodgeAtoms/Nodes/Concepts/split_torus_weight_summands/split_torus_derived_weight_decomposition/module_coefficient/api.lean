module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- If projection-formula data carries the summand of each character `χ` to multiplication by `m χ`,
then the inclusion of the summand of `χ` in a module followed by the inverse of the projection
formula is the transpose of multiplication by `m χ`. -/
theorem ProjectionFormulaMatches.incl_comp_inv {U M : StackInGroupoids.{u}} {r : ℕ}
    {p : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m) (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl M r χ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H)
        ((λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
          (m χ ▷ (dmModulePullback p hM hU).obj H) ≫ (λ_ ((dmModulePullback p hM hU).obj H)).hom) :=
  h H hH χ

end HodgeAtoms
