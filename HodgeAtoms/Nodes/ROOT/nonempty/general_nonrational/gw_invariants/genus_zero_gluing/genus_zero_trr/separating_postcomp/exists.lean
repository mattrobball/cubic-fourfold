module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_transport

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

/-- **The universal curve of the stable maps to a closed subvariety.** Composition with a closed immersion of the
targets gives a Cartesian square of universal curves, whose upper map keeps the curve and the point. -/
theorem exists_isCurvePostcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) [IsClosedImmersion j.left]
    {n : ℕ} {β : H₂(Y)} {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d)) (hg : QrrFlowGRRPostcomp j g)
    {hY : IsDeligneMumford M(Y,n,β).X} {hA : IsDeligneMumford M(A,n,d).X}
    (V : StableMapMarkedCotangentPresentation Y n β hY) (W : StableMapMarkedCotangentPresentation A n d hA)
    (π : StackOver.Hom U(V,M(Y,n,β)) M(Y,n,β)) (hπ : π.left = V.π)
    (ρ : StackOver.Hom U(W,M(A,n,d)) M(A,n,d)) (hρ : ρ.left = W.π) :
    ∃ b : StackOver.Hom U(V,M(Y,n,β)) U(W,M(A,n,d)),
      IsTwoCartesian b.left π.left ρ.left g.left ∧ IsCurvePostcomp j V W b.left := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let _ := degreeStableMapProperty_isClosed A n d
  obtain ⟨l, iso, nat, hl, hk, ht⟩ := exists_curve_iso_of_postcomp j g hg
  obtain ⟨A₁, e₁, p₁⟩ := exists_presentation_sections V
  obtain ⟨A₂, e₂, p₂⟩ := exists_presentation_sections W
  obtain ⟨b, c, cart, hp, -⟩ := exists_cartesian_of_stable_curve_maps g l iso nat hl hk V W A₁ e₁ A₂ e₂
  obtain ⟨b', rfl⟩ := exists_stackOver_hom_of_cell g V.π W.π b c
  refine ⟨b', ?_, ?_⟩
  · rw [hπ, hρ]
    exact cart
  · exact isCurvePostcomp_of_points j g l iso nat hl hk ht (stableMapFamily_base_hom_of_postcomp j g hg) V W A₁ p₁ A₂ p₂
      b'.left c hp

end HodgeAtoms
