module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientSquare
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.pullback_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)

local notation "BG" => quotientSlice G.X (Over.mk (𝟙 S))
local notation "BT" => quotientStackOver G.X (Over.mk (𝟙 S))
local notation "A" => trivialCoherentAction (yonedaGrp.obj G) F.val

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the trivial-action quotient has a section
with trivial torsor, Cartesian over the trivialization map to BG. -/
theorem bigJFixed_trivial_section {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F A (𝟙 _) desc) :
    let p := (trivialActionQuotientProjection G F desc hd).left
    let q := (stackActionQuotientForget G F A).left
    let X := StackOver.ofSlice F.val F.property.1 F.property.2
    ∃ (t : StackInGroupoids.Hom (schemeStack S) (BT).X)
      (j : StackInGroupoids.Hom X.X (stackActionQuotient G F A).X),
      (∀ (U : Scheme.{u}) (x : U ⟶ S),
        ∃ e : (sliceExtensionTotalComparison BG).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj BG).map e.hom = eqToHom h) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from j.vcomp p) ≅ Pseudofunctor.StrongTrans.id _) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor from j.vcomp q) ≅ X.toBase.vcomp t) ∧
      IsTwoCartesian X.toBase j t q := by
  intro p q X
  obtain ⟨_, t, _, ht⟩ := stackActionQuotient_unit_isTwoCartesian G F A
  have he : t.vcomp (BT).toBase = Pseudofunctor.StrongTrans.id _ := by
    apply schemeStackHom_eq_of_obj_eq
    intro U x
    let z := (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩
    obtain ⟨e, h, hh⟩ := ht U x
    have hb : ((trivialTorsorFunctor G).obj (Over.mk x)).base = Over.mk x :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) _
    let f : z.val.base ⟶ Over.mk x := e.hom.base ≫ eqToHom hb
    have hf : f.left = eqToHom z.property := by
      change (Over.forget S).map (e.hom.base ≫ eqToHom hb) = _
      rw [Functor.map_comp, eqToHom_map]
      change (totalProj BG).map e.hom ≫ _ = _
      rw [hh, eqToHom_trans]
    have hw := Over.w f
    rw [hf] at hw
    have hz {V : Scheme.{u}} (w : (totalProj BG).Fiber V) :
        eqToHom w.property ≫ SliceExtension.g w = w.val.base.hom := by
      obtain ⟨w, rfl⟩ := w
      exact Category.id_comp _
    change SliceExtension.g z = x
    apply (cancel_epi (eqToHom z.property)).mp
    exact (hz z).trans hw.symm
  obtain ⟨j, hj, hq, hc⟩ := exists_section_of_twoCartesian
    (trivialActionQuotientSquare G F hd) t (eqToIso he)
  exact ⟨t, j, ht, hj, hq, hc⟩

end HodgeAtoms
