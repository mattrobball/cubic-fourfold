module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.stack_common_overlap_naturality
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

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

/-- An equivariant map of stacks induces a map of the common comparison spaces compatible with the
two mixed maps and with the maps to the overlap. -/
theorem exists_common_map_along {t : ℕ} {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d)
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) Y.val)
    (f : A.action ⟶ D.action) :
    let G := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
    let qX := stackActionQuotientForget G X A
    let qY := stackActionQuotientForget G Y D
    ∃ F : StackOver.Hom (a.common c qX) (a.common c qY),
      Nonempty ((F.left ≫ (a.commonFst c qY).left :
          (a.common c qX).X.toSchPseudofunctor ⟶ (a.mixed qY).X.toSchPseudofunctor) ≅
        (a.commonFst c qX).left ≫ (stackActionMixedQuotientMapAlong G X A a.classifying Y D f).left) ∧
      Nonempty ((F.left ≫ (a.commonSnd c qY).left :
          (a.common c qX).X.toSchPseudofunctor ⟶ (c.mixed qY).X.toSchPseudofunctor) ≅
        (a.commonSnd c qX).left ≫ (stackActionMixedQuotientMapAlong G X A c.classifying Y D f).left) ∧
      Nonempty ((F.left ≫ (a.commonToOverlap c qY).left :
          (a.common c qX).X.toSchPseudofunctor ⟶
            (StackOver.twoFibreProduct a.classifying c.classifying).X.toSchPseudofunctor) ≅
        (a.commonToOverlap c qX).left) := by
  intro G qX qY
  let u := stackActionQuotientMap G X Y A D f
  have hEx : ∃ θ0,
      stackActionMixedQuotientMapAlong G X A a.classifying Y D f =
        StackOver.twoFibreProductBaseChange qX qY a.classifying u θ0 ∧
      stackActionMixedQuotientMapAlong G X A c.classifying Y D f =
        StackOver.twoFibreProductBaseChange qX qY c.classifying u θ0 :=
    ⟨_, rfl, rfl⟩
  obtain ⟨θ0, ha, hc⟩ := hEx
  obtain ⟨F, h1, h2, h3⟩ := exists_twoFibreProductBaseChange_common_map qX qY
    a.classifying c.classifying u θ0
    (a.commonToOverlap c qX) (a.commonToOverlap c qY)
    (a.commonToOverlap_left c qX) (a.commonToOverlap_left c qY)
  refine ⟨F, ?_, ?_, h3⟩
  · rw [ha]
    exact h1
  · rw [hc]
    exact h2

end HodgeAtoms.Stack
