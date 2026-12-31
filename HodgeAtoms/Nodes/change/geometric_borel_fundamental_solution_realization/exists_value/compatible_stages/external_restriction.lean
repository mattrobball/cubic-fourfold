module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra

public section

open CategoryTheory

namespace HodgeAtoms

/-- Pulling back the ordered external product through a family of commuting squares
gives the product of the restricted insertions, in the direct sum used for base change. -/
theorem externalCupProduct_restrict_of_square
    {P P' Y Y' : TopCat.{0}} {n : ℕ} (f : P ⟶ P') (g : Fin n → (Y ⟶ Y'))
    (e : Fin n → (P ⟶ Y)) (e' : Fin n → (P' ⟶ Y'))
    (square : ∀ i, f ≫ e' i = e i ≫ g i)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (x' : Fin n → OrdinaryCohomologyRing Y' ℂ)
    (hx : ∀ i, ordinaryCohomologyPullback ℂ (g i).hom (x' i) = x i) :
    DirectSum.lmap (fun j => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) j).map f.op).hom) (externalCupProduct ℂ n e' x') =
      externalCupProduct ℂ n e x := by
  change DirectSum.lmap (fun j => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j).hom) _ = _
  rw [← ordinaryCohomologyPullback_toLinearMap ℂ f]
  change ordinaryCohomologyPullback ℂ f.hom (externalCupProduct ℂ n e' x') = _
  rw [← externalCupProduct_precomp, externalCupProduct_eq_list_prod,
    externalCupProduct_eq_list_prod]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [square i, ordinaryCohomologyPullback_comp_stage, hx i]

end HodgeAtoms
