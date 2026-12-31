module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.stable_map_product
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.slice_iso
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Pointwise comparisons of ordinary stable maps on the principal cover
over the marked test bases give a natural isomorphism on the whole cover. -/
theorem mixedPrincipalNatural
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {P : StackInGroupoids.{0}} (U : Over Base)
    (p : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X)
    (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ (stableMapDMRealization Y n β).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) ≅ b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell (stableMapDMRealization Y n β).toBase (schemeStackMap U.hom) p b e) :
    letI := degreeStableMapProperty_isClosed Y n β
    let D := P.toSchPseudofunctor
    let F := (degreeStableMapProperty Y n β).fullsubcategory
    ∀ (f g : D ⟶ sliceExtension F),
      let P := map f ⋙ sliceExtensionTotalComparison F
      let Q := map g ⋙ sliceExtensionTotalComparison F
      ∀ (hp : ∀ x, (P.obj x).base.left = x.base) (hq : ∀ x, (Q.obj x).base.left = x.base),
        (∀ x, ∃ e : P.obj x ≅ Q.obj x,
          e.hom.base.left = eqToHom ((hp x).trans (hq x).symm)) → Nonempty (f ≅ g) := by
  intro D F f g L R hp hq point
  have h : ∀ x, ∃ e : (map f).obj x ≅ (map g).obj x, e.hom.base = 𝟙 x.base := by
    intro x
    obtain ⟨i, hi⟩ := point x
    exact slice_family_iso_at (P := D) (F := F) f g x i hi
  have dm := stableMapDMRealization_dm Y n β
  have hprod := iso_of_pointwise_on_stableMap_product Y n β (Z := stableMapDMRealization Y n β)
    dm.1 dm.2.1 U p b e sq
  have htarget : (stableMapDMRealization Y n β).X.toSchPseudofunctor = sliceExtension F := rfl
  rw [htarget] at hprod
  exact hprod f g h

end HodgeAtoms.Stack
