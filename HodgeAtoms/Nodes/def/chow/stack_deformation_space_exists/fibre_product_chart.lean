module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A 2-commutative square whose horizontal morphisms are equivalences, with commutativity given by
an isomorphism of morphisms, is 2-Cartesian. -/
private theorem isTwoCartesian_of_equiv_iso {A B C D : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D}
    (ht : t.IsFiberwiseEquiv) (hb : b.IsFiberwiseEquiv)
    (e : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t.vcomp r) (l.vcomp b)) : IsTwoCartesian t l r b := by
  refine isTwoCartesian_of_isFiberwiseEquiv ht hb e.hom.as fun U => ?_
  rw [← Pseudofunctor.StrongTrans.isoApp_hom]
  infer_instance

/-- Let `q : P ⟶ D` and `r : P ⟶ V` form a 2-Cartesian square over `ν : D ⟶ L` and `v : V ⟶ L`, and
let `v` be isomorphic to `p ≫ s`. Then `P` is also the base change of `D ×_L C ⟶ C` along
`p : V ⟶ C`. -/
theorem exists_twoFibreProduct_chart {D L C V P : StackInGroupoids.{u}}
    {q : StackInGroupoids.Hom P D} {r : StackInGroupoids.Hom P V}
    {ν : StackInGroupoids.Hom D L} {v : StackInGroupoids.Hom V L}
    (h : IsTwoCartesian q r ν v) (s : StackInGroupoids.Hom C L) (p : StackInGroupoids.Hom V C)
    (η : Iso (C := (V.toSchPseudofunctor ⟶ L.toSchPseudofunctor)) v (p ≫ s)) :
    ∃ j : StackInGroupoids.Hom P (twoFibreProductStack ν s),
      IsTwoCartesian j r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν s) p := by
  obtain ⟨cell, hc⟩ := h.exists_lift_isEquivalence
  let e : StackInGroupoids.Hom P (twoFibreProductStack ν v) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν v q r cell
  have he : e.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 fun U => hc (op U)
  let i : StackInGroupoids.Hom V V := 𝟙 V.toSchPseudofunctor
  have hi : i.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff i).2 fun U =>
    inferInstanceAs ((𝟭 (V.toSchPseudofunctor.obj ⟨op U⟩)).IsEquivalence)
  let r' : P.toSchPseudofunctor ⟶ V.toSchPseudofunctor := r
  have h1 : IsTwoCartesian e r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν v) i :=
    isTwoCartesian_of_equiv_iso he hi
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ν v q r cell ≪≫ (ρ_ r').symm)
  let p' : V.toSchPseudofunctor ⟶ C.toSchPseudofunctor := p
  exact ⟨_, isTwoCartesian_of_iso_bottom (λ_ p')
    (isTwoCartesian_paste_left (twoFibreProduct_changeOfBase_isTwoCartesian ν v s p η) h1 rfl rfl)⟩

end HodgeAtoms.Stack
