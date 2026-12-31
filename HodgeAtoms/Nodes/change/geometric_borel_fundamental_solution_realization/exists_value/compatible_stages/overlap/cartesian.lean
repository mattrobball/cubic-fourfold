module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- The common comparison space over `Q` is the base change of the overlap of the two pairs along
the first mixed space. -/
theorem commonFst_commonToOverlap_isTwoCartesian {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a c : EdidinGrahamStablePair (K := K) t v d) (O : StablePairOverlap a c)
    (q : StackOver.Hom Q (BT t)) :
    IsTwoCartesian (a.commonFst c q).left ((a.commonToOverlap c q).left.vcomp O.chart.left)
      (StackOver.twoFibreProductSnd q a.classifying).left (schemeStackMap O.fst.left) := by
  refine isTwoCartesian_postcomp_left_of_equiv ?_ O.chart_equiv O.chart_fst
  rw [a.commonToOverlap_left c q]
  exact twoFibreProduct_commonFst_isTwoCartesian q.left a.classifying.left c.classifying.left

/-- The common comparison space over `Q` is the base change of the overlap of the two pairs along
the second mixed space. -/
theorem commonSnd_commonToOverlap_isTwoCartesian {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a c : EdidinGrahamStablePair (K := K) t v d) (O : StablePairOverlap a c)
    (q : StackOver.Hom Q (BT t)) :
    IsTwoCartesian (a.commonSnd c q).left ((a.commonToOverlap c q).left.vcomp O.chart.left)
      (StackOver.twoFibreProductSnd q c.classifying).left (schemeStackMap O.snd.left) := by
  refine isTwoCartesian_postcomp_left_of_equiv ?_ O.chart_equiv O.chart_snd
  rw [a.commonToOverlap_left c q]
  exact twoFibreProduct_commonSnd_isTwoCartesian q.left a.classifying.left c.classifying.left

end HodgeAtoms.Stack
