module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat

import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.commonMixedMap
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A chosen projection from an equivalent presentation of the apex
can replace the first leg using its comparison isomorphism. -/
theorem bigJFixed_precompose {A' A B C D : StackInGroupoids.{u}}
    {e : StackInGroupoids.Hom A' A} (he : e.IsFiberwiseEquiv)
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    {t : StackInGroupoids.Hom A' B}
    (i : (e ≫ top : A'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ t)
    (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian t (e.vcomp left) right bottom := by
  let one : StackInGroupoids.Hom C C := 𝟙 C.toSchPseudofunctor
  have hid : one.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    fun _ => by change (𝟭 _).IsEquivalence; infer_instance
  let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (e.vcomp left)).symm
  have h₁ : IsTwoCartesian e (e.vcomp left) left one :=
    isTwoCartesian_of_isFiberwiseEquiv he hid c.hom.as fun V =>
      ⟨c.inv.as.app V, congrArg (fun z => z.as.app V) c.hom_inv_id,
        congrArg (fun z => z.as.app V) c.inv_hom_id⟩
  exact isTwoCartesian_of_iso_top_bot i (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) bottom)
    (isTwoCartesian_paste_left h h₁ rfl rfl)

/-- Two families pulled back from one stack admit a single map on
any presentation of their overlap, Cartesian for both given projections. -/
theorem bigJFixed_two_squares {S : Scheme.{u}} {X Z W N A B V : StackOver S}
    (q : StackOver.Hom X Z)
    (g : StackOver.Hom W X) (h : StackOver.Hom N X)
    (f : StackOver.Hom A Z) (c : StackOver.Hom B Z)
    (a : StackOver.Hom W A) (b : StackOver.Hom N B)
    (l : StackOver.Hom V W) (r : StackOver.Hom V N)
    (hw : IsTwoCartesian g.left a.left q.left f.left)
    (hn : IsTwoCartesian h.left b.left q.left c.left)
    (hv : IsTwoCartesian l.left r.left g.left h.left) :
    ∃ p : StackOver.Hom V (StackOver.twoFibreProduct f c),
      IsTwoCartesian l.left p.left a.left (StackOver.twoFibreProductFst f c).left ∧
      IsTwoCartesian r.left p.left b.left (StackOver.twoFibreProductSnd f c).left := by
  obtain ⟨i, hi⟩ := hw.exists_lift_isEquivalence
  obtain ⟨j, hj⟩ := hn.exists_lift_isEquivalence
  obtain ⟨k, hk⟩ := hv.exists_lift_isEquivalence
  obtain ⟨d, s, t, _, _, hs, ht, _⟩ := exists_commonMixedMap g h f c q.left a b i j hi hj
  let E := StackOver.twoFibreProductLiftWithCells g h l r k
  have he : E.1.left.IsFiberwiseEquiv := by
    dsimp only [E]
    rw [StackOver.twoFibreProductLiftWithCells_left g h l r k]
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => hk (op T)
  let p : StackOver.Hom V (StackOver.twoFibreProduct f c) := @CategoryStruct.comp
    (Over (schemeStack S)) _ V.toOver (StackOver.twoFibreProduct g h).toOver
      (StackOver.twoFibreProduct f c).toOver E.1 d
  refine ⟨p, ?_, ?_⟩
  · exact bigJFixed_precompose he E.2.1
      (isTwoCartesian_of_lift_isEquivalence (StackOver.twoFibreProductFst g h).left d.left
        a.left (StackOver.twoFibreProductFst f c).left s hs)
  · exact bigJFixed_precompose he E.2.2
      (isTwoCartesian_of_lift_isEquivalence (StackOver.twoFibreProductSnd g h).left d.left
        b.left (StackOver.twoFibreProductSnd f c).left t ht)

end HodgeAtoms
