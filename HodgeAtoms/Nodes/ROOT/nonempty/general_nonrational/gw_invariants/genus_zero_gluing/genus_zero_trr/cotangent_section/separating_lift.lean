module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.cut_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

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
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- A geometric object lifts to the separating substack exactly when it is isomorphic
to a gluing with the required marking partition. -/
theorem separatingNode_lift_iff {A : SmoothProjectiveComplexVariety} {s : ℕ} {d : H₂(A)}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    {hA : IsDeligneMumford M(A,(s + 3),d).X}
    (W : StableMapMarkedCotangentPresentation A (s + 3) d hA)
    (ρ : StackOver.Hom U(W,M(A,(s + 3),d)) M(A,(s + 3),d)) (hρ : ρ.left = W.π)
    {S : StackOver S₀} (i : StackOver.Hom S U(W,M(A,(s + 3),d)))
    (sep : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d))),
      (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
        Cell((schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)); w.left.vcomp i.left, μ.left)) ↔
          Sep(A,s,e,d,W,k,μ.left))
    (K : Type) [Field K] [IsAlgClosed K]
    (m : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) :
    let T := Spec (.of K)
    let v := cmp(i,ρ;S,M(A,(s + 3),d))
    (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ m)) ↔
      ∃ (k : T ⟶ S₀) (I : Finset (Fin s)) (δ₁ δ₂ : H₂(A))
        (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(A,(I.card + 2),δ₁))
        (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(A,(Iᶜ.card + 3),δ₂))
        (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(A,(s + 3),d))
        (_ : OneNodeCutGluing A (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
        Nonempty (val(g.left,T,idt(T,k)) ≅ m) := by
  intro T v
  have pv (y : S.X.toSchPseudofunctor.obj ⟨op T⟩) :
      val(v.left,T,y) = val(W.π,T,val(i.left,T,y)) := by
    change val(ρ.left,T,val(i.left,T,y)) = _
    rw [hρ]
  constructor
  · rintro ⟨y, ⟨h⟩⟩
    let k := S.str y
    obtain ⟨w, ⟨q⟩⟩ := exists_schemeOverStack_hom_of_str (Q := S) y k rfl
    let μ := cmp(w,i;(schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)))
    obtain ⟨I, a, b, x, y', g, G, n⟩ := (sep K k μ).mp ⟨w, ⟨Iso.refl _⟩⟩
    obtain ⟨c⟩ := n.nonempty_iso
    let h₁ := @asIso _ _ _ _ ((c.hom.as.app ⟨op T⟩).toNatTrans.app idt(T,k))
      ((M(A,(s + 3),d).X.isGroupoid _).all_isIso _)
    exact ⟨k, I, a, b, x, y', g, G, ⟨h₁.symm ≪≫
      (W.π.app ⟨op T⟩).toFunctor.mapIso ((i.left.app ⟨op T⟩).toFunctor.mapIso q) ≪≫
      eqToIso (pv y).symm ≪≫ h⟩⟩
  · rintro ⟨k, I, a, b, x, y, g, G, ⟨h⟩⟩
    obtain ⟨ν, n⟩ := G.exists_isNode W
    obtain ⟨c⟩ := n.nonempty_iso
    have hb : ν.vcomp (W.π.vcomp M(A,(s + 3),d).toBase) = (schemeOverStack (Over.mk k)).toBase := by
      refine Eq.trans ?_ (Over.w g)
      exact hom_schemeStack_eq_of_iso
        ((Bicategory.associator (B := SchPseudofunctor.{0}) ν W.π M(A,(s + 3),d).toBase).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c M(A,(s + 3),d).toBase)
    let μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d)) := Over.homMk ν hb
    obtain ⟨w, ⟨p⟩⟩ := (sep K k μ).mpr ⟨I, a, b, x, y, g, G, n⟩
    let h₁ := @asIso _ _ _ _ ((p.hom.as.app ⟨op T⟩).toNatTrans.app idt(T,k))
      ((W.U.isGroupoid _).all_isIso _)
    let h₂ := @asIso _ _ _ _ ((c.hom.as.app ⟨op T⟩).toNatTrans.app idt(T,k))
      ((M(A,(s + 3),d).X.isGroupoid _).all_isIso _)
    exact ⟨val(w.left,T,idt(T,k)), ⟨eqToIso (pv _) ≪≫
      (W.π.app ⟨op T⟩).toFunctor.mapIso h₁ ≪≫ h₂ ≪≫ h⟩⟩

end HodgeAtoms
