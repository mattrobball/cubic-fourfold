module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "Der" X:max => DerivedCategory (DifferentialStackModules X)


theorem traceKernel_chart_descent_paste
    {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B E F H J K L N O : C}
    (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ F) (d : F ⟶ H) (e : H ⟶ J)
    (i : J ⟶ K) (q : A ⟶ K) (l : F ⟶ L) (r : L ⟶ N) (s : N ⟶ O) (j : O ⟶ J)
    {X Y Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ : D}
    (t : X ⟶ Y) (t' : Y ⟶ G.obj A)
    (f : X ⟶ Z₁) (g : Z₁ ⟶ Z₂) (h : Z₂ ⟶ Z₃) (k : Z₃ ⟶ Z₄) (p : Z₄ ⟶ Z₅)
    (u : Z₅ ⟶ Z₆) (v : Z₆ ⟶ G.obj L)
    (z : Z₅ ⟶ Z₇) (w : Z₇ ⟶ Z₈) (y : Z₈ ⟶ Z₉) (x : Z₉ ⟶ G.obj O)
    (hd : a ≫ b ≫ c ≫ d ≫ e ≫ i = q)
    (hc : l ≫ r ≫ s ≫ j = d ≫ e)
    (ha : t ≫ t' ≫ G.map (a ≫ b ≫ c ≫ l) = (f ≫ g ≫ h ≫ k ≫ p) ≫ u ≫ v)
    (hb : u ≫ v ≫ G.map (r ≫ s) = z ≫ w ≫ y ≫ x) :
    t ≫ t' ≫ G.map q = (f ≫ g ≫ h ≫ k ≫ p ≫ z ≫ w ≫ y) ≫ x ≫ G.map (j ≫ i) := by
  have hq : q = (a ≫ b ≫ c ≫ l) ≫ (r ≫ s) ≫ j ≫ i := by
    rw [← hd, ← Category.assoc d, ← hc]
    simp only [Category.assoc]
  rw [hq, G.map_comp, G.map_comp (r ≫ s), ← Category.assoc t', ← Category.assoc t, ha]
  simp only [Category.assoc, reassoc_of% hb]


end HodgeAtoms.Stack
