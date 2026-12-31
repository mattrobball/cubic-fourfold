module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullbackIdUnitLaw

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Composition for an invertible transition at the identity forces the canonical unit law. -/
@[blueprint "finite_locally_free_transition_id_of_comp"]
theorem finiteLocallyFree_transition_id_of_comp
    {X : Scheme.{u}} (M : FiniteLocallyFreeSheaf X)
    (e : (FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj M ≅ M)
    (h : e.hom = (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) (𝟙 X)).inv.app M ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map e.hom ≫ e.hom) :
    e = (FiniteLocallyFreeSheaf.pullbackId X).app M := by
  have hid : (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) (𝟙 X)).hom.app M =
      (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map ((FiniteLocallyFreeSheaf.pullbackId X).hom.app M) := by
    apply ObjectProperty.hom_ext
    simp only [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackComp_id_id_hom_app, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc]
    rfl
  have hmap : (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map e.hom =
      (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map ((FiniteLocallyFreeSheaf.pullbackId X).hom.app M) := by
    rw [← hid]
    apply (cancel_mono e.hom).mp
    have he := congrArg (fun k => (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) (𝟙 X)).hom.app M ≫ k) h
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at he
    exact he.symm
  apply Iso.ext
  apply (cancel_epi ((FiniteLocallyFreeSheaf.pullbackId X).hom.app
    ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj M))).mp
  exact ((FiniteLocallyFreeSheaf.pullbackId X).hom.naturality e.hom).symm.trans
    ((congrArg (fun k => k ≫ (FiniteLocallyFreeSheaf.pullbackId X).hom.app M) hmap).trans
      ((FiniteLocallyFreeSheaf.pullbackId X).hom.naturality
        ((FiniteLocallyFreeSheaf.pullbackId X).hom.app M)))

end HodgeAtoms.Stack
