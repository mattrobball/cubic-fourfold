module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares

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

/-- **The separating nodes are open and closed among the nodes.** Let `N` be the nodes of the universal curve over
the stable maps. The nodes that separate the first mark from the next two marks form an open and closed substack
of `N`. -/
theorem exists_separatingNodes {A : SmoothProjectiveComplexVariety} {s : ℕ} {d : H₂(A)}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    {hA : IsDeligneMumford M(A,(s + 3),d).X} (W : StableMapMarkedCotangentPresentation A (s + 3) d hA)
    (hU : IsSeparatedDMFiniteType U(W,M(A,(s + 3),d)))
    (ρ : StackOver.Hom U(W,M(A,(s + 3),d)) M(A,(s + 3),d)) (hρ : ρ.left = W.π)
    {N : StackOver S₀} (hN : IsSeparatedDMFiniteType N) (i : StackOver.Hom N U(W,M(A,(s + 3),d)))
    (_ : HodgeAtoms.Stack.IsClosedImmersion i.left) (chart : NodalSchemeChart ρ.left)
    (et : IsRepresentableWith (HoldsViaSome @Etale) chart.toBase)
    (sj : IsRepresentableWith (HoldsViaSome @Surjective) chart.toBase)
    {L : Scheme.{0}} (l : L ⟶ chart.curve) (_ : AlgebraicGeometry.IsClosedImmersion l)
    (u : StackInGroupoids.Hom (schemeStack L) N.X) (sq : IsTwoCartesian u (schemeStackMap l) i.left chart.toCurve)
    (fp : LocallyOfFinitePresentation chart.family)
    (sing : Set.range l = (show Set chart.curve from @Scheme.Hom.smoothLocus _ _ chart.family fp)ᶜ) :
    ∃ (S : StackOver S₀) (_ : IsSeparatedDMFiniteType S) (σ : StackOver.Hom S N),
      HodgeAtoms.Stack.IsClosedImmersion σ.left ∧
      representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
        (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d))),
        (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
          Cell((schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d));
            w.left.vcomp cmp(σ,i;S,U(W,M(A,(s + 3),d))).left, μ.left)) ↔ Sep(A,s,e,d,W,k,μ.left) := by
  have := degreeStableMapProperty_isClosed A (s + 3) d
  obtain ⟨B, hB⟩ := exists_presentation_sections_iff W
  have sq' : IsTwoCartesian chart.toCurve (schemeStackMap chart.family) W.π chart.toBase :=
    Eq.mp (congrArg (fun f : StackInGroupoids.Hom W.U M(A,(s + 3),d).X =>
      IsTwoCartesian chart.toCurve (schemeStackMap chart.family) f chart.toBase) hρ)
      (isTwoCartesian_of_squareAt chart.cartesian)
  have := chart.prestable
  have : Flat chart.family :=
    ((atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField _).1
      PrestableFamily.atWorstNodalOfRelativeDimensionOne).1
  -- a geometric point of the universal curve lies in `N` exactly when it is not a smooth point of its curve
  have link (K : Type) [Field K] [IsAlgClosed K] (o : W.U.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) :=
    B.exists_lift_iff_notMem_smoothLocus sq' fp et sj sq sing K o (IsLocalRing.closedPoint K)
  obtain ⟨S, hS, σ, cl, op', h⟩ := exists_substack_of_nodes W hU e hN i
    (fun K _ _ r μ n => exists_isNode_of_notMem_smoothLocus W B hB μ (IsLocalRing.closedPoint K) ((link K _).1 n))
    (fun K _ _ r μ I ⟨_, _, _, _, _, _, hG⟩ => (link K _).2 (hG.notMem_smoothLocus B hB (IsLocalRing.closedPoint K)))
  refine ⟨S, hS, σ, cl, op', fun K _ _ k μ => Iff.trans ⟨?_, ?_⟩ (h K k μ)⟩
  · rintro ⟨w, ⟨c⟩⟩
    exact ⟨val(w.left,(Spec (.of K)),idt((Spec (.of K)),k)),
      ⟨@asIso _ _ _ _ ((c.hom.as.app ⟨op (Spec (.of K))⟩).toNatTrans.app idt((Spec (.of K)),k))
        ((W.U.isGroupoid _).all_isIso _)⟩⟩
  · rintro ⟨y, q⟩
    exact exists_schemeOverStack_lift cmp(σ,i;S,U(W,M(A,(s + 3),d))) μ y q

end HodgeAtoms
