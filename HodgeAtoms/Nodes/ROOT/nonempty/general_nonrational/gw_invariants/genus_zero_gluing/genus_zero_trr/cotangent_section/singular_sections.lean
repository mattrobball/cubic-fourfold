module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
open CategoryTheory.Pseudofunctor (CoGrothendieck)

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

local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- If every geometric fibre outside a closed substack has at most one singular point, singular geometric sections over the same geometric point of a chart of its complement coincide. -/
theorem subsingleton_singular_sections
    {A : SmoothProjectiveComplexVariety} {s : ℕ} {d : H₂(A)}
    (hA : IsSeparatedDMFiniteType M(A,(s + 3),d)) (W : StableMapMarkedCotangentPresentation A (s + 3) d hA.1)
    (R : ClosedSubstack M(A,(s + 3),d).X)
    (hone : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ¬ R.objects.prop _ x → ∀ p q : (stableMapCurve A (s + 3) d).obj (CoGrothendieck.mk (Spec (.of K)) x),
        p ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus →
        q ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus → p = q)
    {B : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack B) (R.openComplement M(A,(s + 3),d)).1.X)
    {C : Scheme.{0}} {f : C ⟶ B} [PrestableFamily f]
    {a : StackInGroupoids.Hom (schemeStack C) W.U}
    (sq : IsTwoCartesian a (schemeStackMap f) W.π (t.vcomp (R.openComplement M(A,(s + 3),d)).2.left))
    (K : Type) [Field K] [IsAlgClosed K] (u w : Spec (.of K) ⟶ C)
    (h : u ≫ f = w ≫ f) (hu : ∀ z, u z ∉ f.smoothLocus) (hw : ∀ z, w z ∉ f.smoothLocus) :
    u = w := by
  have := degreeStableMapProperty_isClosed A (s + 3) d
  obtain ⟨D, -⟩ := exists_presentation_sections_iff W
  let X := M(A,(s + 3),d)
  let p := t.vcomp (R.openComplement X).2.left
  let m := schemePointObject p
  let x := schemePointObject a
  let F := stableMapCurve A (s + 3) d
  obtain ⟨c, rfl, hc⟩ := sq.exists_terminal_arrow
  let ψ : C ⟶ F.obj m := (D.point x).1 ≫ F.map c
  have iso : IsIso ψ := D.isIso_point_of_isTerminal c hc
  have hψ : ψ ≫ stableMapCurveBase m = c.base := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (stableMapCurve_isPullback c).w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.base) (D.point x).2).trans (Category.id_comp _))
  let T := Spec (.of K)
  let r : T ⟶ B := u ≫ c.base
  let y := (X.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj m.fiber
  have out : ¬ R.objects.prop ⟨op T⟩ y := (schemePointObject t).fiber.property K r
  let n : X.X.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let γ : n ⟶ m := ⟨r, 𝟙 _⟩
  have pb := stableMapCurve_isPullback γ
  have s₀ : IsPullback ψ c.base (stableMapCurveBase m) (𝟙 m.base) :=
    IsPullback.of_horiz_isIso ⟨by rw [hψ, Category.comp_id]⟩
  have := (stableMapPointedFamily m).prestableFamily
  have := (stableMapPointedFamily n).prestableFamily
  have h₀ := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback s₀ (.inl inferInstance)
  have h₁ := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback pb (.inl inferInstance)
  have aux (v : T ⟶ C) (hv : v ≫ c.base = r) (ns : ∀ z, v z ∉ c.base.smoothLocus) :
      ∃ k : T ⟶ F.obj n, k ≫ stableMapCurveBase n = 𝟙 T ∧ k ≫ F.map γ = v ≫ ψ ∧
        k (IsLocalRing.closedPoint K) ∉ (stableMapCurveBase n).smoothLocus := by
    have e : (v ≫ ψ) ≫ stableMapCurveBase m = 𝟙 T ≫ γ.base := by
      rw [Category.assoc, hψ, hv, Category.id_comp]
    let k := pb.lift (v ≫ ψ) (𝟙 T) e
    have hk : k ≫ F.map γ = v ≫ ψ := pb.lift_fst _ _ _
    refine ⟨k, pb.lift_snd _ _ _, hk, ?_⟩
    have hn := ns (IsLocalRing.closedPoint K)
    rw [h₁]
    rw [h₀] at hn
    change (k ≫ F.map γ) (IsLocalRing.closedPoint K) ∉ (stableMapCurveBase m).smoothLocus
    rw [hk]
    exact hn
  obtain ⟨a₁, ha₁, e₁, s₁⟩ := aux u rfl hu
  obtain ⟨a₂, ha₂, e₂, s₂⟩ := aux w h.symm hw
  have E := eq_of_apply_closedPoint_eq_of_comp_eq_id ha₁ ha₂ (hone K y out _ _ s₁ s₂)
  exact (cancel_mono ψ).mp (e₁.symm.trans ((congrArg (· ≫ F.map γ) E).trans e₂))

end HodgeAtoms
