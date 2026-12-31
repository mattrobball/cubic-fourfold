module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.scaled_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Polynomial (aeval)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The affine line over the complex numbers. -/
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
/-- The affine line over the complex numbers, as a scheme over its base. -/
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
/-- A ring map, in the category of rings. -/
local notation "of(" f ")" => CommRingCat.ofHom f
set_option quotPrecheck false in
local notation "Mod(" T ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))

/-- On a chart where the function is a multiple of an equation for the
mark, the differential along the marking vanishes exactly when the
coefficient vanishes on the base. The compared arrow may use any
trivializations of the two modules. -/
theorem crossChart_zero {C S N : Scheme.{0}} (p : C ⟶ S) [PrestableFamily p] {μ : S ⟶ C}
    (hμ : μ ≫ p = 𝟙 S) [AlgebraicGeometry.IsClosedImmersion μ] (hsm : ∀ s, μ s ∈ p.smoothLocus) (j : N ⟶ C)
    [IsOpenImmersion j] (σ : S ⟶ N) (hσ : σ ≫ j = μ) (u : Γ(N, ⊤))
    (hu : ∀ {T : Scheme.{0}} (z : T ⟶ N), z.appTop u = 0 ↔ z ≫ j ≫ p ≫ σ = z) (r : S ⟶ S₀) (a : N ⟶ 𝔸)
    (ha₀ : a ≫ a₀ = (j ≫ p) ≫ r) (c : Γ(S, ⊤))
    (ha : a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) = (j ≫ p).appTop c * u)
    {D} (hD : DmRelativeDifferentialOnSections (dm S₀) (dm 𝔸) (dm S) (dm N) (sm a₀) (sm (j ≫ p)) (sm a) D)
    {L M : Mod(S)} (f : L ⟶ M)
    (hf : Nonempty (Arrow.mk f ≅ Arrow.mk ((dmModulePullback (sm σ) (dm N) (dm S)).map D))) :
    f = 0 ↔ c = 0 := by
  have h := scaled_differential_zero_iff p hμ hsm j σ hσ u hu r a ha₀ c ha hD (𝟙 S)
  rw [forgettingCartier_scheme_pull σ (𝟙 S) D _ ⟨Iso.refl _⟩, Category.id_comp] at h
  obtain ⟨e⟩ := hf
  have w := (forgettingCartier_arrow_tests
    (Functor.rightUnitor (dmModulePullback (sm σ) (dm N) (dm S))) D f ⟨e.symm⟩).2.2
  exact w.symm.trans h
end HodgeAtoms
