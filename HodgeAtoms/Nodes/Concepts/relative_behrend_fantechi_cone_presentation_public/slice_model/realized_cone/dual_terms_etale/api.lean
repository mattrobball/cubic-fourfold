module

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import all HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The component formula for the dual-term comparison: the inverse of the étale pullback
comparison, followed by the pullback of the given dual isomorphism and the monoidal
internal-dual comparison. -/
theorem dualTermIso_hom
    {X M : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (g : StackInGroupoids.Hom M X)
    (M₀ : StackFiniteLocallyFreeModule X)
    (Y : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y.dual) :
    let φ := inducedEtaleRingedToposMorphism g hX hM
    let T := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing M.toSchPseudofunctor) φ
    letI : T.Monoidal := Sheaf.modulePullbackMonoidal
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing M.toSchPseudofunctor) φ
    letI : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀) :=
      stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₀
    (dualTermIso hX hM g M₀ Y hY dualIso).hom =
      CategoryTheory.inv (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀) ≫
        T.map dualIso.hom ≫ monoidalInternalDualComparison T Y := by
  classical
  intro φ T
  simp only [dualTermIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Functor.mapIso_hom]
  rfl

end HodgeAtoms.Stack

