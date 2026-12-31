module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- The pullback of the universal curve to a scheme over the stack of stable maps is a scheme. -/
theorem exists_scheme_universalCurve {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    (hM : IsDeligneMumford M(Y,k,β).X) (W : StableMapMarkedCotangentPresentation Y k β hM)
    (ρ : StackOver.Hom ⟨W.U, W.π.vcomp M(Y,k,β).toBase⟩ M(Y,k,β)) (hρ : ρ.left = W.π)
    (P : Over S₀) (q : StackOver.Hom (schemeOverStack P) M(Y,k,β)) :
    ∃ (Q : Over S₀) (u : StackOver.Hom (schemeOverStack Q) ⟨W.U, W.π.vcomp M(Y,k,β).toBase⟩)
      (v : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)), IsTwoCartesian u.left v.left ρ.left q.left := by
  obtain ⟨C,f,a,_,sq⟩ := qrrMarkedSchemeModel W P.left q.left
  let Q := Over.mk (f ≫ P.hom)
  let v : StackOver.Hom (schemeOverStack Q) (schemeOverStack P) :=
    schemeOverStackMap (Over.homMk f rfl)
  have hv : v.left = schemeStackMap f := schemeOverStackMap_left (Over.homMk f rfl : Q ⟶ P)
  have cart : IsTwoCartesian a v.left ρ.left q.left := by
    rw [hv, hρ]
    exact sq
  obtain ⟨u,hu⟩ := exists_over_hom ρ v q a (nonempty_iso_of_isTwoCartesian cart)
  exact ⟨Q,u,v,hu.symm ▸ cart⟩

end HodgeAtoms.Stack
