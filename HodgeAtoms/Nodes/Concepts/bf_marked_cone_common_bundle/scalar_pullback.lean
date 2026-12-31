module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_tests
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chosen_scalar
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

open Pseudofunctor.CoGrothendieck

local notation "baseOf(" Z ")" => ((AsSmall.down : C(Z) ⥤ _) ⋙
  Pseudofunctor.CoGrothendieck.forget (MarkedConeSlice.F Z) ⋙ Over.forget S)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar identifications of the chosen flat realizations respect
an isomorphism of underlying schemes inducing the given ring map. -/
theorem markedScalarPullback {x : C(W)} {z : C(Z)} (V : Over x) (D : Over z)
    (f : (baseOf(Z)).obj D.left ⟶ (baseOf(W)).obj V.left)
    (g : (baseOf(W)).obj V.left ⟶ (baseOf(Z)).obj D.left) (hg : g ≫ f = 𝟙 _)
    (b : O(W).obj.obj (op V.left) ⟶ O(Z).obj.obj (op D.left))
    (hb : b ≫ eqToHom (CategoryTheory.Functor.congr_obj
        (markedRingUnderlying Z.F Z.hF Z.site) (op D.left)) =
        eqToHom (CategoryTheory.Functor.congr_obj (markedRingUnderlying W.F W.hF W.site) (op V.left)) ≫
          (Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1}).map f.op)
    (s : O(W).obj.obj (op V.left)) :
    let r := @flatSlice_vectorModuleRealization _ Z.F (fun T => Z.hF (op T)) Z.site z
    let t := @flatSlice_vectorModuleRealization _ W.F (fun T => W.hF (op T)) W.site x
    g.appTop.hom (r.choose.hom.app (op D) (b.hom s)).down =
      (t.choose.hom.app (op V) s).down := by
  intro r t
  let h := CategoryTheory.Functor.congr_obj (markedRingUnderlying W.F W.hF W.site) (op V.left)
  let k := CategoryTheory.Functor.congr_obj (markedRingUnderlying Z.F Z.hF Z.site) (op D.left)
  let u := ((eqToHom h).hom s).down
  have ht := @flatSlice_chosen_ringIso_value _ W.F (fun T => W.hF (op T)) W.site x V u h s rfl
  have hr := @flatSlice_chosen_ringIso_value _ Z.F (fun T => Z.hF (op T)) Z.site z D
    (f.appTop.hom u) k (b.hom s) (ConcreteCategory.congr_hom hb s)
  refine (congrArg g.appTop.hom hr).trans (Eq.trans ?_ ht.symm)
  have e := congrArg (fun m => Scheme.Γ.map m.op) hg
  rw [op_comp, CategoryTheory.Functor.map_comp, op_id, CategoryTheory.Functor.map_id] at e
  exact ConcreteCategory.congr_hom e u

end HodgeAtoms.Stack
