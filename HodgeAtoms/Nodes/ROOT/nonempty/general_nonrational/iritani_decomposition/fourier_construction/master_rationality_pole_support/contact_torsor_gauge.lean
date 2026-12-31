module

public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public section
open CategoryTheory AlgebraicGeometry
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Unique changes of mark along torsor arrows compose in the order
appropriate for a left action. -/
theorem contact_torsor_gauge {S : Scheme.{0}} (G : Grp (Over S))
    {C : Type 1} [Category.{0} C]
    (R : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) :
    let E := R ⋙ torsorTotalSpace G
    let U := R ⋙ Pseudofunctor.CoGrothendieck.forget _
    let π := Functor.whiskerLeft R (torsorTotalProjection G)
    let Sec := fun x : C => {s : U.obj x ⟶ (E.obj x).X // s ≫ π.app x = 𝟙 _}
    ∃ g : ∀ {x y : C}, (x ⟶ y) → Sec x → Sec y → (U.obj x ⟶ G.X),
      (∀ {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y) (m : U.obj x ⟶ G.X),
        g k s t = m ↔ m • (s.val ≫ (E.map k).hom) = U.map k ≫ t.val) ∧
      (∀ {x y z : C} (k : x ⟶ y) (l : y ⟶ z) (s : Sec x) (t : Sec y) (u : Sec z),
        g (k ≫ l) s u = (U.map k ≫ g l t u) * g k s t) ∧
      (∀ {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y),
        s.val ≫ (E.map k).hom = U.map k ≫ t.val → g k s t = 1) ∧
      ∀ {x : C} (s t : Sec x) (m : U.obj x ⟶ G.X), m • s.val = t.val → g (𝟙 x) s t = m := by
  intro E U π Sec
  have h : ∀ {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y),
      ∃! m : U.obj x ⟶ G.X, m • (s.val ≫ (E.map k).hom) = U.map k ≫ t.val := by
    intro x y k s t
    have ht : @IsFppfGTorsor S G.X (U.obj y) (E.obj y).X _ (E.obj y).mod (π.app y) := (R.obj y).fiber.isTorsor
    apply IsFppfGTorsor.existsUnique_smul_eq (G := G.X) (E := (E.obj y).X) (π.app y)
    have hn : (E.map k).hom ≫ π.app y = π.app x ≫ U.map k := π.naturality k
    rw [Category.assoc, hn, ← Category.assoc, s.property, Category.id_comp,
      Category.assoc, t.property, Category.comp_id]
  let g := fun {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y) => (h k s t).choose
  have hg {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y) :
      g k s t • (s.val ≫ (E.map k).hom) = U.map k ≫ t.val := (h k s t).choose_spec.1
  have iff' {x y : C} (k : x ⟶ y) (s : Sec x) (t : Sec y) (m : U.obj x ⟶ G.X) :
      g k s t = m ↔ m • (s.val ≫ (E.map k).hom) = U.map k ≫ t.val :=
    ⟨fun e => e ▸ hg k s t, fun e => (h k s t).unique (hg k s t) e⟩
  refine ⟨g, @iff', ?_, ?_, ?_⟩
  · intro x y z k l s t u
    apply (iff' _ _ _ _).mpr
    rw [mul_smul, E.map_comp, U.map_comp]
    change (U.map k ≫ g l t u) • (g k s t • (s.val ≫ (E.map k).hom ≫ (E.map l).hom)) = _
    rw [← Category.assoc, ← IsModHom.map_smul, hg, Category.assoc, ← ModObj.comp_smul, hg,
      Category.assoc]
  · intro x y k s t e
    exact (iff' _ _ _ _).mpr ((one_smul _ _).trans e)
  · intro x s t m e
    apply (iff' _ _ _ _).mpr
    rw [E.map_id, U.map_id, Category.id_comp]
    change m • (s.val ≫ 𝟙 _) = _
    rwa [Category.comp_id]

/-- A label matching the sections also matches their evaluations. -/
theorem contact_torsor_gauge_eval {S : Scheme.{0}} (G : Grp (Over S))
    {U V : Over S} {P Q X : Mod (Over S) G.X}
    (k : U ⟶ V) (d : P ⟶ Q) (v : P ⟶ X) (w : Q ⟶ X) (h : d ≫ w = v)
    (s : U ⟶ P.X) (t : V ⟶ Q.X) (m : U ⟶ G.X)
    (hm : m • (s ≫ d.hom) = k ≫ t) :
    m • (s ≫ v.hom) = k ≫ t ≫ w.hom := by
  subst v
  change m • (s ≫ d.hom ≫ w.hom) = _
  rw [← Category.assoc, ← IsModHom.map_smul, hm, Category.assoc]

end HodgeAtoms.Stack
