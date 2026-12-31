module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api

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

/-- **The cotangent line of a composite stable map.** Composition with a closed immersion of the targets pulls the
cotangent line at each mark back to the cotangent line at the same mark. -/
theorem psiCotangentModule_postcomp_iso {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over)
    [IsClosedImmersion j.left] {n : ℕ} {β : H₂(Y)} {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d))
    (hg : QrrFlowGRRPostcomp j g) (hY : IsDeligneMumford M(Y,n,β).X) (hA : IsDeligneMumford M(A,n,d).X) (t : Fin n) :
    Nonempty (rationalSectionPullbackTarget g.left hY hA (stableMapPsiPowerCotangentModule A n d hA
        (chosenStableMapMarkedCotangentPresentation A n d hA) t) ≅
      stableMapPsiPowerCotangentModule Y n β hY (chosenStableMapMarkedCotangentPresentation Y n β hY) t) := by
  obtain ⟨l, iso, nat, hl, hk, -⟩ := exists_curve_iso_of_postcomp j g hg
  generalize chosenStableMapMarkedCotangentPresentation Y n β hY = V
  generalize chosenStableMapMarkedCotangentPresentation A n d hA = W
  obtain ⟨A₁, e₁, -⟩ := exists_presentation_sections V
  obtain ⟨A₂, e₂, -⟩ := exists_presentation_sections W
  obtain ⟨b, c, cart, -, hσ⟩ := exists_cartesian_of_stable_curve_maps g l iso nat hl hk V W A₁ e₁ A₂ e₂
  obtain ⟨e⟩ := hσ t
  rw [stableMapPsiPowerCotangentModule_def (p := V)]
  exact section_pullback_cotangent W t hY V.hU g.left V.π b cart (V.σ t) e

end HodgeAtoms
