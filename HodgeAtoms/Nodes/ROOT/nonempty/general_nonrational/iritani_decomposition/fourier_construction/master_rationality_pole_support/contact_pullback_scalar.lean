module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_pullback_scalar {Q Y : StackInGroupoids.{0}} (b : StackInGroupoids.Hom Q Y)
    (L : StackFiniteLocallyFreeModule Q) (N : StackFiniteLocallyFreeModule Y)
    (e : L.carrier ≅ (stackFiniteLocallyFree_pullback b N).carrier)
    {E : Type} [Field E] (x : Q.toSchPseudofunctor.obj ⟨op (pt E)⟩) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨pt E,x⟩
    ∀ (a : y ⟶ y) (r : E),
      (∀ w, N.carrier.val.map ((M b).map a).op w = ((Scheme.ΓSpecIso (.of E)).inv.hom r) • w) →
      ∀ v, L.carrier.val.map a.op v = specSectionScalar (Q := Q) x r • v := by
  intro y a r h v
  have inj : Function.Injective (e.hom.val.app (op y)) := by
    apply Function.LeftInverse.injective (g := e.inv.val.app (op y))
    intro w
    exact congrArg (fun f => f.val.app (op y) w) e.hom_inv_id
  rw [specSectionScalar_apply]
  apply inj
  have hn := ConcreteCategory.congr_hom (e.hom.val.naturality a.op) v
  exact hn.trans ((h (e.hom.val.app (op y) v)).trans
    ((e.hom.val.app (op y)).hom.map_smul ((Scheme.ΓSpecIso (.of E)).inv.hom r) v).symm)

end HodgeAtoms.Stack
