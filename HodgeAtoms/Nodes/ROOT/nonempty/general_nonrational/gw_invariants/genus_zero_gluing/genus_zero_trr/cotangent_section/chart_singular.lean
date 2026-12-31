module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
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

/-- On a scheme chart of the universal curve, every point of the inverse image of the separating substack is a singular point of the family. -/
theorem separatingNodes_chart_singular
    {A : SmoothProjectiveComplexVariety} {s : ℕ} {d : H₂(A)}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (hA : IsSeparatedDMFiniteType M(A,(s + 3),d)) (W : StableMapMarkedCotangentPresentation A (s + 3) d hA.1)
    {S : StackOver S₀} (i : StackOver.Hom S U(W,M(A,(s + 3),d)))
    (sep : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d))),
      (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
        Cell((schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)); w.left.vcomp i.left, μ.left)) ↔
          Sep(A,s,e,d,W,k,μ.left))
    {B C Q : Scheme.{0}} {f : C ⟶ B} [PrestableFamily f]
    {a : StackInGroupoids.Hom (schemeStack C) W.U}
    {t : StackInGroupoids.Hom (schemeStack B) M(A,(s + 3),d).X}
    (sq : IsTwoCartesian a (schemeStackMap f) W.π t)
    {l : Q ⟶ C} {q : StackInGroupoids.Hom (schemeStack Q) S.X}
    (sq' : IsTwoCartesian q (schemeStackMap l) i.left a) :
    ∀ z : Q, l z ∉ f.smoothLocus := by
  have := degreeStableMapProperty_isClosed A (s + 3) d
  obtain ⟨D, hd⟩ := exists_presentation_sections_iff W
  obtain ⟨c, rfl, hc⟩ := sq.exists_terminal_arrow
  intro z
  let K := AlgebraicClosure (Q.residueField z)
  let T := Spec (.of K)
  let g : T ⟶ Q := Spec.map (CommRingCat.ofHom (algebraMap (Q.residueField z) K)) ≫
    Q.fromSpecResidueField z
  let s₀ : T := IsLocalRing.closedPoint K
  have hz : g s₀ = z := Q.fromSpecResidueField_apply z _
  obtain ⟨n, ⟨en⟩⟩ := (IsTwoCartesian_essImage_iff sq' T ⟨⟨g ≫ l⟩⟩).mpr ⟨⟨⟨g⟩⟩, ⟨Iso.refl _⟩⟩
  let k := S.str n
  obtain ⟨w, ⟨ew⟩⟩ := exists_schemeOverStack_hom_of_str (Q := S) n k rfl
  let μ := cmp(w,i;(schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)))
  obtain ⟨I, d₁, d₂, x, y, h, G, node⟩ := (sep K k μ).mp ⟨w, ⟨Iso.refl _⟩⟩
  let o := val(μ.left,T,⟨⟨𝟙 T⟩⟩)
  obtain ⟨δ, hδ⟩ := exists_schemePointObject_arrow_of_iso a o (g ≫ l)
    ⟨(i.left.app ⟨op T⟩).toFunctor.mapIso ew ≪≫ en⟩
  have bad := node.notMem_smoothLocus D hd s₀
  intro hsm
  apply bad
  refine (D.mem_smoothLocus_iff c hc δ s₀).mpr ?_
  rw [hδ]
  change l (g s₀) ∈ c.base.smoothLocus
  rwa [hz]

end HodgeAtoms
