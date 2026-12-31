module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.pullback_affine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.qc_qs.api
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.RegularImmersion.BaseChange
import StacksFrontier.Algebra.Category.Ring.PushoutTensorComparison
import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
import TauCeti.AlgebraicGeometry.Scheme.HomExt

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

/-- Passing down the opens of a lifted map preserves containment over the base. -/
private theorem down_le_preimage {X S : Scheme.{u}} (f : X ⟶ S)
    {U : (schemeULift S).Opens} {V : (schemeULift X).Opens}
    (h : V ≤ schemeULiftMap f ⁻¹ᵁ U) :
    (uliftOpensFunctor ↥X).obj V ≤ f ⁻¹ᵁ (uliftOpensFunctor ↥S).obj U := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨schemeULiftMap f x, h hx, rfl⟩

/-- On the underlying opens, the map of sections with restriction is the lift
of the corresponding map on the original scheme. -/
private theorem lift_appLE {X S : Scheme.{u}} (f : X ⟶ S)
    (U : (schemeULift S).Opens) (V : (schemeULift X).Opens)
    (h : V ≤ schemeULiftMap f ⁻¹ᵁ U) :
    (schemeULiftMap f).appLE U V h = HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
      (f.appLE ((uliftOpensFunctor ↥S).obj U) ((uliftOpensFunctor ↥X).obj V)
        (down_le_preimage f h)) := by
  let F := HodgeAtoms.commRingUniverseLift.{u + 1, u}
  let D := uliftOpensFunctor ↥X
  let A := (uliftOpensFunctor ↥S).obj U
  let B := schemeULiftMap f ⁻¹ᵁ U
  let e : D.obj B ≤ f ⁻¹ᵁ A := down_le_preimage f (U := U) le_rfl
  change (F.map (f.app A) ≫ F.map (X.presheaf.map (homOfLE e).op)) ≫
    F.map (X.presheaf.map (D.map (homOfLE h)).op) =
    F.map (f.app A ≫ X.presheaf.map (homOfLE (down_le_preimage f h)).op)
  rw [← F.map_comp, ← F.map_comp, Category.assoc, ← X.presheaf.map_comp]
  rfl

/-- The universe lift respects composition of scheme morphisms. -/
theorem schemeULiftMap_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    schemeULiftMap (f ≫ g) = schemeULiftMap f ≫ schemeULiftMap g := by
  apply Scheme.Hom.ext_of_appLE (by ext x; rfl)
  intro U e x
  let V := schemeULiftMap g ⁻¹ᵁ U
  let W := (schemeULiftMap f ≫ schemeULiftMap g) ⁻¹ᵁ U
  have h : W ≤ schemeULiftMap f ⁻¹ᵁ V := le_rfl
  have eq : (schemeULiftMap f ≫ schemeULiftMap g).app U =
      (schemeULiftMap g).appLE U V le_rfl ≫ (schemeULiftMap f).appLE V W h := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_eq_app]
  rw [eq, lift_appLE, lift_appLE, lift_appLE, ← Functor.map_comp, Scheme.Hom.appLE_comp_appLE]

/-- Test a lifted rectangle on sections by descending all four opens. -/
private theorem lifted_rectangle_pushout
    {X Y P S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} {a : P ⟶ X} {b : P ⟶ Y}
    (sq : IsPullback a b f g)
    (U : (schemeULift S).Opens) (V : (schemeULift X).Opens) (W : (schemeULift Y).Opens)
    (hv : V ≤ schemeULiftMap f ⁻¹ᵁ U) (hw : W ≤ schemeULiftMap g ⁻¹ᵁ U)
    (hU : IsAffineOpen ((uliftOpensFunctor ↥S).obj U))
    (hV : IsAffineOpen ((uliftOpensFunctor ↥X).obj V))
    (hW : IsAffineOpen ((uliftOpensFunctor ↥Y).obj W)) :
    let Q := schemeULiftMap a ⁻¹ᵁ V ⊓ schemeULiftMap b ⁻¹ᵁ W
    IsAffineOpen Q ∧ IsPushout ((schemeULiftMap f).appLE U V hv)
      ((schemeULiftMap g).appLE U W hw)
      ((schemeULiftMap a).appLE V Q inf_le_left) ((schemeULiftMap b).appLE W Q inf_le_right) := by
  intro Q
  have hQ : (uliftOpensFunctor ↥P).obj Q =
      a ⁻¹ᵁ (uliftOpensFunctor ↥X).obj V ⊓ b ⁻¹ᵁ (uliftOpensFunctor ↥Y).obj W := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
      exact ⟨⟨schemeULiftMap a y, hy, rfl⟩, ⟨schemeULiftMap b y, hz, rfl⟩⟩
    · rintro ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩
      refine ⟨ULift.up x, ⟨?_, ?_⟩, rfl⟩
      · change (y : ULift.{u + 1} ↥X).down = a x at ey
        change ULift.up (a x) ∈ V
        rw [← ey]
        exact hy
      · change (z : ULift.{u + 1} ↥Y).down = b x at ez
        change ULift.up (b x) ∈ W
        rw [← ez]
        exact hz
  constructor
  · have hd : IsAffineOpen ((uliftOpensFunctor ↥P).obj Q) := by
      rw [hQ]
      exact Stacks.AlgebraicGeometry.isAffineOpen_inf_preimage_of_isPullback sq hU hV hW
        (down_le_preimage f hv) (down_le_preimage g hw)
    have eq : (uliftOpensEquiv ↥P).inverse.obj ((uliftOpensFunctor ↥P).obj Q) = Q :=
      le_antisymm (((uliftOpensEquiv ↥P).unitIso.app Q).inv.le)
        (((uliftOpensEquiv ↥P).unitIso.app Q).hom.le)
    exact isAffineOpen_uliftOpensEquiv_inverse hd (heq_of_eq eq.symm)
  · have hs := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_affineOpens
      sq hU hV hW (down_le_preimage f hv) (down_le_preimage g hw) hQ
    rw [lift_appLE, lift_appLE, lift_appLE, lift_appLE]
    exact Stacks.CommRingCat.isPushout_ulift.{u, u + 1} hs

/-- The universe lift of schemes preserves Cartesian squares. -/
theorem schemeULiftMap_isPullback
    {X Y P S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} {a : P ⟶ X} {b : P ⟶ Y}
    (sq : IsPullback a b f g) :
    IsPullback (schemeULiftMap a) (schemeULiftMap b) (schemeULiftMap f) (schemeULiftMap g) := by
  refine isPullback_of_affine_section_pushouts ?_ ?_
  · rw [← schemeULiftMap_comp, ← schemeULiftMap_comp, sq.w]
  intro x
  let x₁ := pullback.fst (schemeULiftMap f) (schemeULiftMap g) x
  let x₂ := pullback.snd (schemeULiftMap f) (schemeULiftMap g) x
  have eq : f (ULift.down x₁) = g (ULift.down x₂) :=
    congrArg (fun k : pullback (schemeULiftMap f) (schemeULiftMap g) ⟶ schemeULift S =>
      ULift.down (k x)) pullback.condition
  obtain ⟨U, hx, -⟩ := Stacks.CartierAffineLocal.exists_affineOpens_le (X := S)
    (x := f (ULift.down x₁)) ⊤ trivial
  obtain ⟨V, hy, hv⟩ := Stacks.CartierAffineLocal.exists_affineOpens_le
    (x := ULift.down x₁) (f ⁻¹ᵁ U.val) hx
  obtain ⟨W, hz, hw⟩ := Stacks.CartierAffineLocal.exists_affineOpens_le
    (x := ULift.down x₂) (g ⁻¹ᵁ U.val) (show g (ULift.down x₂) ∈ U.val from eq ▸ hx)
  let up (T : Scheme.{u}) : T.Opens → (schemeULift T).Opens := (uliftOpensEquiv ↥T).inverse.obj
  have down (T : Scheme.{u}) (A : T.Opens) :
      (uliftOpensFunctor ↥T).obj (up T A) = A :=
    le_antisymm ((uliftOpensEquiv ↥T).counitIso.app A).hom.le
      ((uliftOpensEquiv ↥T).counitIso.app A).inv.le
  have le {T : Scheme.{u}} (k : T ⟶ S) {A : T.Opens} (h : A ≤ k ⁻¹ᵁ U.val) :
      up T A ≤ schemeULiftMap k ⁻¹ᵁ up S U.val := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨k t, h ht, rfl⟩
  refine ⟨up S U.val, up X V.val, up Y W.val, le f hv, le g hw,
    isAffineOpen_uliftOpensEquiv_inverse U.property HEq.rfl, isAffineOpen_uliftOpensEquiv_inverse V.property HEq.rfl,
    isAffineOpen_uliftOpensEquiv_inverse W.property HEq.rfl,
    ⟨⟨ULift.down x₁, hy, rfl⟩, ⟨ULift.down x₂, hz, rfl⟩⟩, ?_⟩
  exact lifted_rectangle_pushout sq _ _ _ (le f hv) (le g hw)
    (by rw [down]; exact U.property) (by rw [down]; exact V.property) (by rw [down]; exact W.property)

end HodgeAtoms.SchemeEtaleZariski
