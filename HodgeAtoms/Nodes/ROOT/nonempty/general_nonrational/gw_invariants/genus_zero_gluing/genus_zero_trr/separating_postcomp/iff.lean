module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- The node on a glued curve, carried along an isomorphism of the glued curve. -/
theorem node_eq_of_curve_iso {S B X X' C : Scheme.{0}} {P D D' : Over S} (β : P ≅ D) (a : D ≅ D') (q : D.left = B)
    (q' : D'.left = B) (ha : a.hom.left = eqToHom (q.trans q'.symm)) {p : B ⟶ X} {m : P.left ⟶ C} {l : C ⟶ X} (c : X ⟶ X')
    (h : p = (eqToHom q.symm ≫ β.inv.left) ≫ m ≫ l) :
    p ≫ c = (eqToHom q'.symm ≫ (β ≪≫ a).inv.left) ≫ m ≫ l ≫ c := by
  have hi : a.hom.left ≫ a.inv.left = 𝟙 _ := congrArg (·.left) a.hom_inv_id
  have e : eqToHom q'.symm ≫ a.inv.left = eqToHom q.symm := by
    rw [ha] at hi
    rw [← cancel_epi (eqToHom q), ← Category.assoc, eqToHom_trans, hi, eqToHom_trans, eqToHom_refl]
  change _ = (eqToHom q'.symm ≫ a.inv.left ≫ β.inv.left) ≫ _
  rw [h, ← Category.assoc (eqToHom q'.symm), e]
  simp only [Category.assoc]

/-- If an isomorphism of schemes over a base is an identification of equal schemes, so is its inverse. -/
theorem over_inv_left_eqToHom {S : Scheme.{0}} {X Z : Over S} (a : X ≅ Z) (q : X.left = Z.left)
    (h : a.hom.left = eqToHom q) : a.inv.left = eqToHom q.symm := by
  have hi : a.hom.left ≫ a.inv.left = 𝟙 _ := congrArg (·.left) a.hom_inv_id
  rw [h] at hi
  rw [← cancel_epi (eqToHom q), hi, eqToHom_trans, eqToHom_refl]

/-- An isomorphism of schemes cancels between a map into its target and a map that factors through it. -/
theorem comp_inv_comp_eq_of_hom_comp {P X X' Y Z : Scheme.{0}} (l : P ⟶ X') (c : X ≅ X') (m : X ⟶ Y) (j : Y ⟶ Z)
    (M : X' ⟶ Z) (h : c.hom ≫ M = m ≫ j) : (l ≫ c.inv ≫ m) ≫ j = l ≫ M := by
  rw [Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc]

/-- **Separating nodes and closed subvarieties.** A point of the curve of a stable map to `Y` is a node that
separates the first mark from the next two marks if and only if it is so for the composite stable map to `A`. -/
theorem separating_iff_of_isCurvePostcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over)
    [IsClosedImmersion j.left] {s : ℕ} {β : H₂(Y)} {d : H₂(A)}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    {hY : IsDeligneMumford M(Y,(s + 3),β).X} {hA : IsDeligneMumford M(A,(s + 3),d).X}
    (V : StableMapMarkedCotangentPresentation Y (s + 3) β hY)
    (W : StableMapMarkedCotangentPresentation A (s + 3) d hA) (b : StackInGroupoids.Hom V.U W.U)
    (h : IsCurvePostcomp j V W b) (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
    (ν : StackInGroupoids.Hom (schemeOverStack (Over.mk k)).X V.U) :
    Sep(Y,s,e,β,V,k,ν) ↔ Sep(A,s,e,d,W,k,(ν.vcomp b)) := by
  have := degreeStableMapProperty_isClosed Y (s + 3) β
  have := degreeStableMapProperty_isClosed A (s + 3) d
  obtain ⟨A₁, h₁⟩ := exists_presentation_sections_iff V
  obtain ⟨A₂, h₂⟩ := exists_presentation_sections_iff W
  obtain ⟨c, a, ha, hb, hm, hv, hp⟩ := h.exists_curve_iso A₁ h₁ A₂ h₂ (Spec (.of K))
    ((ν.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
  have hi : a.hom.left ≫ a.inv.left = 𝟙 _ := congrArg (·.left) a.hom_inv_id
  have hi' : a.inv.left ≫ a.hom.left = 𝟙 _ := congrArg (·.left) a.inv_hom_id
  have str := (stableMap_str _).trans ((Over.w a.hom).symm.trans
    ((congrArg (· ≫ _) ha).trans (congrArg (_ ≫ ·) (stableMap_str _).symm)))
  rw [← Category.assoc, eqToHom_trans, cancel_epi] at str
  constructor
  · rintro ⟨I, δ₁, δ₂, x, y, g, G, hG⟩
    obtain ⟨hr, P₁, P₂, gl, s₁, s₂, hn⟩ := hG.exists_glued A₁ h₁
    obtain ⟨v₁, v₂, w₁, w₂, gl', e₁, e₂, el, eb⟩ := gl.exists_change_target _ c a hb hm
    have r₁ := (stable_iff_of_map_eq j P₁ v₁ w₁ (by
      rw [e₁, hv, ← Category.assoc, ← Category.assoc, Category.assoc gl.left, gl.left_map, Category.assoc])).2 s₁
    have r₂ := (stable_iff_of_map_eq j P₂ v₂ w₂ (by
      rw [e₂, hv, ← Category.assoc, ← Category.assoc, Category.assoc gl.right, gl.right_map, Category.assoc])).2 s₂
    refine ⟨I, exists_isNode_of_glued W A₂ h₂ (ν.vcomp b) (str.symm.trans hr) _ _ r₁ r₂ gl' ?_⟩
    rw [el, eb]
    exact hp.symm.trans (node_eq_of_curve_iso gl.baseLeft a (stableMapFamily_base _) (stableMapFamily_base _) ha c.hom hn)
  · rintro ⟨I, δ₁, δ₂, x, y, g, G, hG⟩
    obtain ⟨hr, P₁, P₂, gl, s₁, s₂, hn⟩ := hG.exists_glued A₂ h₂
    have ha' := over_inv_left_eqToHom a _ ha
    obtain ⟨v₁, v₂, w₁, w₂, gl', e₁, e₂, el, eb⟩ := gl.exists_change_target _ c.symm a.symm
      ((Iso.inv_comp_eq c).2 (((congrArg (· ≫ a.inv.left) hb).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hi).trans (Category.comp_id _)))).symm.trans (Category.assoc _ _ _)))
      (fun i => (Iso.comp_inv_eq c).2 ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) hi').symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hm i)).symm.trans (Category.assoc _ _ _).symm)))))
    have hv' := hv.trans (Category.assoc _ _ _).symm
    have r₁ := (stable_iff_of_comp_eq j P₁ v₁ w₁ ((congrArg (· ≫ j.left) e₁).trans
      ((comp_inv_comp_eq_of_hom_comp gl.left c _ j.left _ hv').trans gl.left_map))).2 s₁
    have r₂ := (stable_iff_of_comp_eq j P₂ v₂ w₂ ((congrArg (· ≫ j.left) e₂).trans
      ((comp_inv_comp_eq_of_hom_comp gl.right c _ j.left _ hv').trans gl.right_map))).2 s₂
    refine ⟨I, exists_isNode_of_glued V A₁ h₁ ν (str.trans hr) _ _ r₁ r₂ gl' ?_⟩
    rw [el, eb]
    refine Eq.trans ?_ (node_eq_of_curve_iso gl.baseLeft a.symm (stableMapFamily_base _) (stableMapFamily_base _) ha' c.inv hn)
    exact ((Iso.comp_inv_eq c).2 hp.symm).symm

end HodgeAtoms
