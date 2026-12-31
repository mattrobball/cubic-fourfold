module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_line

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The cotangent line at the mark `t` on a stable-map stack. -/
local notation "line(" Y "," n "," β "," h "," t ")" =>
  stableMapPsiPowerCotangentModule Y n β h (chosenStableMapMarkedCotangentPresentation Y n β h) t

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
  {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The gluing maps of the curves over a cut, in terms of the curves of the stable maps. -/
theorem OneNodeCutGluing.curve_maps (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    let X := Pseudofunctor.CoGrothendieck.map x.left
    let X' := Pseudofunctor.CoGrothendieck.map y.left
    let Z := Pseudofunctor.CoGrothendieck.map g.left
    ∃ (L : X ⋙ stableMapCurve Y n₁ β₁ ⟶ Z ⋙ stableMapCurve Y k β)
      (R : X' ⋙ stableMapCurve Y n₂ β₂ ⟶ Z ⋙ stableMapCurve Y k β),
      ((∀ z, L.app z ≫ stableMapCurveBase (Z.obj z) = stableMapCurveBase (X.obj z)) ∧
        ∀ z, R.app z ≫ stableMapCurveBase (Z.obj z) = stableMapCurveBase (X'.obj z)) ∧
      ((∀ z, IsClosedImmersion (L.app z)) ∧ ∀ z, IsClosedImmersion (R.app z)) ∧
      (∀ z, IsPushout (stableMapCurveMark i₁ (X.obj z)).1 (stableMapCurveMark i₂ (X'.obj z)).1
        (L.app z) (R.app z)) ∧
      (∀ (t : {t // t ≠ i₁}) (z), (stableMapCurveMark t.1 (X.obj z)).1 ≫ L.app z =
        (stableMapCurveMark (e (.inl t)) (Z.obj z)).1) ∧
      ∀ (t : {t // t ≠ i₂}) (z), (stableMapCurveMark t.1 (X'.obj z)).1 ≫ R.app z =
        (stableMapCurveMark (e (.inr t)) (Z.obj z)).1 :=
  exists_glued_curve_maps (Pseudofunctor.CoGrothendieck.map x.left)
    (Pseudofunctor.CoGrothendieck.map y.left) (Pseudofunctor.CoGrothendieck.map g.left)
    (stableMapFamily Y n₁ β₁) (stableMapFamily Y n₂ β₂) (stableMapFamily Y k β) G.glue G.baseLeft
    G.baseRight G.left_comm G.right_comm (fun z => z.base)
    (fun z => stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map x.left).obj z))
    (fun z => stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map y.left).obj z))
    (fun z => stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g.left).obj z))

/-- At a mark of the first piece the cotangent line of the glued curve is that of the piece. -/
theorem OneNodeCutGluing.line_left (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (hQ : IsDeligneMumford Q.X) (hX : IsDeligneMumford M(Y,n₁,β₁).X)
    (hM : IsDeligneMumford M(Y,k,β).X) (t : {t // t ≠ i₁}) :
    Nonempty (rationalSectionPullbackTarget g.left hQ hM (line(Y,k,β,hM,(e (.inl t)))) ≅
      rationalSectionPullbackTarget x.left hQ hX (line(Y,n₁,β₁,hX,t.1))) := by
  obtain ⟨L, R, ⟨oL, oR⟩, ⟨cL, cR⟩, po, mL, mR⟩ := G.curve_maps
  exact stableMapCurve_line_iso hQ x.left y.left g.left _ _ L R oL oR cL cR i₁ i₂ po t.1 t.2 _ (mL t)

/-- At a mark of the second piece the cotangent line of the glued curve is that of the piece. -/
theorem OneNodeCutGluing.line_right (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (hQ : IsDeligneMumford Q.X) (hX : IsDeligneMumford M(Y,n₂,β₂).X)
    (hM : IsDeligneMumford M(Y,k,β).X) (t : {t // t ≠ i₂}) :
    Nonempty (rationalSectionPullbackTarget g.left hQ hM (line(Y,k,β,hM,(e (.inr t)))) ≅
      rationalSectionPullbackTarget y.left hQ hX (line(Y,n₂,β₂,hX,t.1))) := by
  obtain ⟨L, R, ⟨oL, oR⟩, ⟨cL, cR⟩, po, mL, mR⟩ := G.curve_maps
  exact stableMapCurve_line_iso hQ y.left x.left g.left _ _ R L oR oL cR cL i₂ i₁ (fun z => (po z).flip) t.1 t.2 _ (mR t)

end HodgeAtoms
