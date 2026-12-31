module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_value
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_common_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

/-!
# Comparing the values of a conormal surjection through a common point
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Tot(" a ")" => Pseudofunctor.CoGrothendieck.map a

/-- Let `Q₀` be a conormal surjection of `i` for the pullback of `N` along `t`, and let two charts of `i`
contain a common point `x`. For every arrow `l₀` to the image of `x` under `t`, the pullbacks along `l₀` of the
values of `Q₀` on the two charts are equal. -/
theorem StackConormalSurjection.value_eq_along {F X Q : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {i : StackInGroupoids.Hom F X} (hi : Stack.IsClosedImmersion i)
    (N : StackFiniteLocallyFreeModule Q)
    (Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N))
    {x : F.toSchPseudofunctor.CoGrothendieck} {y : X.toSchPseudofunctor.CoGrothendieck}
    (ιx : Tot(i).obj x ⟶ y) {k : x.base ⟶ y.base} (hk : ιx.base = k)
    [AlgebraicGeometry.IsClosedImmersion k] (A₁ A : ClosedBaseChangeChart i)
    (hA₁ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (α : x ⟶ A₁.u) (β : y ⟶ schemePointObject A₁.t) (hα : Tot(i).map α ≫ A₁.arrow = ιx ≫ β)
    (sqα : IsPullback k (show x.base ⟶ A₁.u.base from α.base)
      (show y.base ⟶ A₁.T from β.base) A₁.immersion)
    (s : x ⟶ A.u) (s' : y ⟶ schemePointObject A.t) (hs : Tot(i).map s ≫ A.arrow = ιx ≫ s')
    (sqs : IsPullback k (show x.base ⟶ A.u.base from s.base)
      (show y.base ⟶ A.T from s'.base) A.immersion)
    {z : Q.toSchPseudofunctor.CoGrothendieck} (l₀ : z ⟶ Tot(t).obj x) {T : Scheme.{u}}
    {k' : z.base ⟶ T} [AlgebraicGeometry.IsClosedImmersion k'] {w : T ⟶ y.base}
    (sqw : IsPullback k' (show z.base ⟶ x.base from l₀.base) w k) {ρ₁ : T ⟶ A₁.T} {ρ : T ⟶ A.T}
    (hρ₁ : ρ₁ = w ≫ (show y.base ⟶ A₁.T from β.base)) (hρ : ρ = w ≫ (show y.base ⟶ A.T from s'.base))
    (sqα' : IsPullback k' (show z.base ⟶ A₁.u.base from (l₀ ≫ Tot(t).map α).base) ρ₁ A₁.immersion)
    (sqs' : IsPullback k' (show z.base ⟶ A.u.base from (l₀ ≫ Tot(t).map s).base) ρ A.immersion) :
    conormalValue N (l₀ ≫ Tot(t).map α) sqα' (Q₀.map A₁ hA₁) =
      conormalValue N (l₀ ≫ Tot(t).map s) sqs' (Q₀.map A hA) := by
  have hN := HodgeAtoms.StackConormalSurjection.pullback_eq_of_common_point hi Q₀ ιx hk A₁ A hA₁ hA α β hα sqα
    s s' hs sqs
  rw [stackFiniteLocallyFree_trans_pullback, stackFiniteLocallyFree_trans_pullback] at hN
  have hN' : conormalValue N (Tot(t).map α) sqα (Q₀.map A₁ hA₁) =
      conormalValue N (Tot(t).map s) sqs (Q₀.map A hA) :=
    (conormalValue_eq N (Tot(t).map α) sqα (Q₀.map A₁ hA₁)).trans
      (hN.trans (conormalValue_eq N (Tot(t).map s) sqs (Q₀.map A hA)).symm)
  exact conormalValue_eq_of_comp N l₀ (Tot(t).map α) (Tot(t).map s) sqα sqs sqw hN'
    (l₀ ≫ Tot(t).map α) rfl (l₀ ≫ Tot(t).map s) rfl hρ₁ hρ sqα' sqs'

end HodgeAtoms
