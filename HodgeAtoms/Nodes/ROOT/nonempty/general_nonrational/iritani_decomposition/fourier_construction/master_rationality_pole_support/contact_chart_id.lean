module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_map
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_comp

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open MarkedCurveSections

theorem contact_chart_id {n : ℕ} (x : (markedCurveStack.{0} n).CoGrothendieck) :
    (familyHom (show x ⟶ x from 𝟙 x).fiber).left.hom ≫
      Limits.pullback.fst (familyOf x.fiber).space.hom.hom
        (AlgSpace.ofScheme.map (show x ⟶ x from 𝟙 x).base).hom = 𝟙 _ := by
  let p := (familyHom (show x ⟶ x from 𝟙 x).fiber).left.hom ≫
    Limits.pullback.fst (familyOf x.fiber).space.hom.hom
      (AlgSpace.ofScheme.map (show x ⟶ x from 𝟙 x).base).hom
  haveI : IsIso p := (markedLift_arrow_cartesian (𝟙 x)).1.isIso_fst_of_isIso
    (by change IsIso (yoneda.map (𝟙 x.base)); infer_instance)
  have e := markedLift_arrow_comp (𝟙 x) (𝟙 x)
  rw [Category.id_comp] at e
  exact (cancel_epi p).mp (e.symm.trans (Category.comp_id p).symm)

end HodgeAtoms.Stack
