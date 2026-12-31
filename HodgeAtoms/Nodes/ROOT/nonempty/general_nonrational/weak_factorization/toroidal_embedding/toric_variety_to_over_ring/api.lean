module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The torus embedding of a toric variety over `Spec ℂ` has the range of the original one. -/
lemma range_embedding_toToricVarietyOver (Yv : ToricVariety) :
    Set.range Yv.toToricVarietyOver.embedding.left = Set.range Yv.embedding.left := by
  let eULift : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin Yv.rank)) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin Yv.rank) :=
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ
        (LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift).toLinearMap
      inv := TauCeti.SplitTorus.ofLinearMap ℂ
        (LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift).symm.toLinearMap
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id] }
  let eX := (Grp.forget (Over 𝐒)).mapIso
    (splitTorusOverSpecIso ℂ (ULift.{0} (Fin Yv.rank)) ≪≫ eULift)
  haveI : IsIso eX.hom.left := ((Over.forget 𝐒).mapIso eX).isIso_hom
  exact (asIso eX.hom.left).hom.homeomorph.bijective.2.range_comp Yv.embedding.left.base

end HodgeAtoms
