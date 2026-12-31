module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion of stacks is fully faithful over every scheme. -/
theorem representableOpenImmersion_fibre_fullyFaithful {V P : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom V P)
    (hj : representableOpenImmersion P.toSchPseudofunctor V.toSchPseudofunctor j)
    (T : Scheme.{u}) :
    (j.app ⟨op T⟩).toFunctor.Faithful ∧ (j.app ⟨op T⟩).toFunctor.Full := by
  refine representedMono_fibrewise_fullyFaithful j (fun T t => ?_) T
  obtain ⟨R, U, e, hU⟩ := hj.2.2 T t
  refine ⟨R, ?_⟩
  let g : U ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have : IsOpenImmersion g := hU
  have hg : yoneda.map g = e.inv ≫ R.toBase := yoneda.map_preimage _
  have hR : R.toBase = e.hom ≫ yoneda.map g := by rw [hg, Iso.hom_inv_id_assoc]
  rw [hR]
  exact mono_comp _ _

end HodgeAtoms.Stack
