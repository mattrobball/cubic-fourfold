module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The components of a paired point: its source object is that of the point, its
lifts are the two factors of the lifts, and its lift isomorphisms are the original
ones, followed by the isomorphism of the doubled lift for the second factor. -/
theorem relativeCechPairLevelMap_components {U G : SchPseudofunctor.{u}} (α : U ⟶ G) (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).obj b}
      (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).obj W) :
    let z := ((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y
    ∃ (e0 : z.fst ≅ y.fst) (e1 : ∀ i, z.snd (i, false) ≅ (y.snd i).fst)
      (e2 : ∀ i, z.snd (i, true) ≅ (y.snd i).snd),
      (∀ i, z.iso.hom (i, false) ≫ (α.app W).toFunctor.map (e1 i).hom =
        e0.hom ≫ y.iso.hom i) ∧
      (∀ i, z.iso.hom (i, true) ≫ (α.app W).toFunctor.map (e2 i).hom =
        e0.hom ≫ y.iso.hom i ≫ (y.snd i).iso.hom) := by
  intro z
  refine ⟨Iso.refl _, fun _ => Iso.refl _, fun _ => Iso.refl _, fun i => ?_, fun i => ?_⟩
  · exact (congrArg (y.iso.hom i ≫ ·) ((α.app W).toFunctor.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (congrArg ((y.iso.hom i ≫ (y.snd i).iso.hom) ≫ ·)
      ((α.app W).toFunctor.map_id _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

end HodgeAtoms.Stack
