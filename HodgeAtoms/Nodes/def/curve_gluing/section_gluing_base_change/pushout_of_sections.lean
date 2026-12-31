module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue.pushout_base_change

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A section of a glued piece, followed by the comparison of two glueings and a projection. -/
theorem section_comp_glue {C : Type*} [Category C] {T A B D E F Z : C} {s : T ⟶ A} {a' : A ⟶ B}
    {e : B ⟶ D} {p : D ⟶ E} {aT : A ⟶ D} {f : A ⟶ F} {a : F ⟶ E} {g : T ⟶ Z} {m : Z ⟶ F}
    (h1 : a' ≫ e = aT) (h2 : aT ≫ p = f ≫ a) (h3 : s ≫ f = g ≫ m) :
    (s ≫ a') ≫ e ≫ p = g ≫ m ≫ a := by
  rw [Category.assoc, ← Category.assoc a', h1, h2, ← Category.assoc, h3, Category.assoc]

/-- A section of a glued piece, followed by the comparison of two glueings, stays a section. -/
theorem section_comp_glue_base {C : Type*} [Category C] {T A B D : C} {s : T ⟶ A} {a' : A ⟶ B}
    {e : B ⟶ D} {p : D ⟶ T} {aT : A ⟶ D} {q : A ⟶ T}
    (h1 : a' ≫ e = aT) (h2 : aT ≫ p = q) (h3 : s ≫ q = 𝟙 T) :
    (s ≫ a') ≫ e ≫ p = 𝟙 T := by
  rw [Category.assoc, ← Category.assoc a', h1, h2, h3]

/-- Two schemes over `S` glued along closed sections: the glueing commutes with every base change. -/
theorem isPushout_sections_baseChange {S T X Y P XT YT PT : Scheme.{u}} {s : S ⟶ X} {t : S ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion s] [IsClosedImmersion t] [IsClosedImmersion a]
    [IsClosedImmersion b] (h : IsPushout s t a b) (π : P ⟶ S) (g : T ⟶ S)
    (hs : s ≫ a ≫ π = 𝟙 S)
    {xf : XT ⟶ X} {xs : XT ⟶ T} (hX : IsPullback xf xs (a ≫ π) g)
    {yf : YT ⟶ Y} {ys : YT ⟶ T} (hY : IsPullback yf ys (b ≫ π) g)
    {pf : PT ⟶ P} {ps : PT ⟶ T} (hP : IsPullback pf ps π g)
    {sT : T ⟶ XT} {tT : T ⟶ YT} {aT : XT ⟶ PT} {bT : YT ⟶ PT}
    (hsf : sT ≫ xf = g ≫ s) (hss : sT ≫ xs = 𝟙 T)
    (htf : tT ≫ yf = g ≫ t) (hts : tT ≫ ys = 𝟙 T)
    (haf : aT ≫ pf = xf ≫ a) (has : aT ≫ ps = xs)
    (hbf : bT ≫ pf = yf ≫ b) (hbs : bT ≫ ps = ys) : IsPushout sT tT aT bT := by
  have hiso : IsIso (s ≫ a ≫ π) := by rw [hs]; infer_instance
  have hZ : IsPullback g (𝟙 T) (s ≫ a ≫ π) g :=
    IsPullback.of_vert_isIso ⟨by rw [hs, Category.comp_id, Category.id_comp]⟩
  exact Stack.isPushout_baseChange_of_flat h π g hZ hX hY hP hsf hss htf hts haf has hbf hbs

end HodgeAtoms
