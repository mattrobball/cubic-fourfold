module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A chart of an expansion over an old marked family. The scheme model may
be defined over a larger chart of the base and then restricted along g. -/
def expansionLocal {S T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (d : yoneda.obj S ⟶ A.space.left.obj)
    (t : T ⟶ S) (X : MarkedCurveFamily T (n+1))
    (r : X.space.left.obj ⟶ A.space.left.obj) : Prop :=
  ∃ (U : Scheme.{u}) (Q : PointedPrestableFamily U n) (δ : U ⟶ Q.total)
    (F : PrestableMap Q.toBase (n+1)) (g : T ⟶ U)
    (p : yoneda.obj Q.total ⟶ A.space.left.obj)
    (a : X ≅ MarkedCurveFamily.ofPointed (F.curve.pullback g)),
    δ ≫ Q.toBase = 𝟙 U ∧ GenusZero Q.toBase ∧ GenusZero F.curve.toBase ∧
    F.IsStableMap ∧ F.curve.marking 0 ≫ F.map = δ ∧
    (∀ j : Fin n, F.curve.marking j.succ ≫ F.map = Q.marking j) ∧
    IsForgottenMarkFiberContraction F
      (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w ∧
    IsPullback (yoneda.map (pullback.fst Q.toBase g) ≫ p)
      (yoneda.map (pullback.snd Q.toBase g)) A.space.hom.hom (yoneda.map t) ∧
    (∀ j, yoneda.map (g ≫ Q.marking j) ≫ p = yoneda.map t ≫ (A.marking j).hom) ∧
    yoneda.map (g ≫ δ) ≫ p = yoneda.map t ≫ d ∧
    a.hom.1.left.hom ≫ yoneda.map (F.pullback g).map ≫
      yoneda.map (pullback.fst Q.toBase g) ≫ p = r

/-- On a covering sieve every restriction has an expansion chart over A. -/
def expansionAtlas {S T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (d : yoneda.obj S ⟶ A.space.left.obj)
    (t : T ⟶ S) (X : MarkedCurveFamily T (n+1))
    (r : X.space.left.obj ⟶ A.space.left.obj) : Prop :=
  ∃ R : Sieve T, R ∈ Scheme.fppfTopology T ∧
    ∀ (V : Scheme.{u}) (f : V ⟶ T), R f →
      expansionLocal A d (f ≫ t) (X.pullback f)
        (pullback.fst X.space.hom.hom (yoneda.map f) ≫ r)

variable {S T : Scheme.{u}} {n : ℕ}
    {A : MarkedCurveFamily S n} {d : yoneda.obj S ⟶ A.space.left.obj}
    {t : T ⟶ S} {X : MarkedCurveFamily T (n+1)}
    {r : X.space.left.obj ⟶ A.space.left.obj}

set_option backward.isDefEq.respectTransparency false in
theorem expansionAtlas_pullback (h : expansionAtlas A d t X r)
    {V : Scheme.{u}} (f : V ⟶ T) :
    expansionAtlas A d (f ≫ t) (X.pullback f)
      (pullback.fst X.space.hom.hom (yoneda.map f) ≫ r) := by
  obtain ⟨R, hR, hc⟩ := h
  refine ⟨R.pullback f, GrothendieckTopology.pullback_stable (J := Scheme.fppfTopology)
    f hR, ?_⟩
  intro W b hb
  rw [← Category.assoc b f t]
  obtain ⟨U,Q,δ,F,g,p,a,hδ,hQ,hF,hs,h₀,hm,hc',hp,hj,hd,hr⟩ := hc W (b ≫ f) hb
  let e : X.pullback (b ≫ f) ≅ (X.pullback f).pullback b :=
    (MarkedCurveFamily.pullbackCompIso f b (n+1)).app X
  refine ⟨U,Q,δ,F,g,p,e.symm ≪≫ a,hδ,hQ,hF,hs,h₀,hm,hc',hp,hj,hd,?_⟩
  change (e.inv.1.left.hom ≫ a.hom.1.left.hom) ≫ _ = _
  rw [Category.assoc, hr, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ r)
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem expansionAtlas_postcomp (h : expansionAtlas A d t X r)
    {V : Scheme.{u}} (f : S ⟶ V) (B : MarkedCurveFamily V n)
    (d' : yoneda.obj V ⟶ B.space.left.obj) (w : A.space.left.obj ⟶ B.space.left.obj)
    (hw : IsPullback w A.space.hom.hom B.space.hom.hom (yoneda.map f))
    (hm : ∀ j, (A.marking j).hom ≫ w = yoneda.map f ≫ (B.marking j).hom)
    (hd : d ≫ w = yoneda.map f ≫ d') :
    expansionAtlas B d' (t ≫ f) X (r ≫ w) := by
  obtain ⟨R, hR, hc⟩ := h
  refine ⟨R,hR,?_⟩
  intro W b hb
  obtain ⟨U,Q,δ,F,g,p,a,hδ,hQ,hF,hs,h₀,hj,hc',hp,hk,he,hr⟩ := hc W b hb
  rw [← Category.assoc b t f]
  refine ⟨U,Q,δ,F,g,p ≫ w,a,hδ,hQ,hF,hs,h₀,hj,hc',?_,?_,?_,?_⟩
  · rw [← Category.assoc, Functor.map_comp]
    exact hp.paste_horiz hw
  · intro j
    rw [← Category.assoc, hk, Category.assoc, hm, yoneda.map_comp (b ≫ t) f, Category.assoc]
  · rw [← Category.assoc, he, Category.assoc, hd, yoneda.map_comp (b ≫ t) f, Category.assoc]
  · simpa only [Category.assoc] using congrArg (· ≫ w) hr

end HodgeAtoms.Stack
