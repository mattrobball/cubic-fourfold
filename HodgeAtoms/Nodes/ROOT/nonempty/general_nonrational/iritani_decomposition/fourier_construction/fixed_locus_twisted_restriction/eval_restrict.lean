module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_linear

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

/-- Restriction of a realized section evaluates on the corresponding
total arrow of the big site. -/
theorem bigJFixed_eval_restrict {Y : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule Y)
    {U V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : V ⟶ U)
    (x : U.V.obj.Elements) (hx : IsInitial x) (y : V.V.obj.Elements)
    (e : M.carrier.val.obj (op (etaleElemToCoGroth U x)) →
      (stackFiniteLocallyFree_toEtale M).val.obj (op U))
    (e' : M.carrier.val.obj (op (etaleElemToCoGroth V y)) →
      (stackFiniteLocallyFree_toEtale M).val.obj (op V))
    (he : ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier U),
      e (s.val x) = stackFiniteLocallyFree_toEtaleSection M (op U) s)
    (he' : ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V),
      e' (s.val y) = stackFiniteLocallyFree_toEtaleSection M (op V) s)
    (z : M.carrier.val.obj (op (etaleElemToCoGroth U x))) :
    let t := etaleSiteHomToCoGroth f y ≫
      etaleElemHomToCoGroth U (hx.to ((NatTrans.mapElements f.φ.hom).obj y))
    (stackFiniteLocallyFree_toEtale M).val.map f.op (e z) = e' (M.carrier.val.map t.op z) := by
  intro t
  obtain ⟨s,rfl⟩ := (bigJFixed_initial_sections (etaleSectionsFunctor M.carrier U) hx).surjective z
  rw [he,← stackFiniteLocallyFree_toEtaleSection_naturality,← he']
  apply congrArg e'
  let a := hx.to ((NatTrans.mapElements f.φ.hom).obj y)
  change M.carrier.val.presheaf.map (etaleSiteHomToCoGroth f y).op
    (s.val ((NatTrans.mapElements f.φ.hom).obj y)) = M.carrier.val.presheaf.map t.op (s.val x)
  have hs := s.property a
  unfold t
  rw [op_comp,CategoryTheory.Functor.map_comp]
  exact congrArg (M.carrier.val.presheaf.map (etaleSiteHomToCoGroth f y).op) hs.symm
end HodgeAtoms.Stack
