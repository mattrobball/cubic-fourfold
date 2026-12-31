module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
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
/-- On an affine open, the ideal of a reduced closed subscheme is the radical of a principal ideal if both give the same geometric points. -/
theorem ideal_eq_radical_of_geometric_test
    {B Q : Scheme.{0}} (l : Q ⟶ B) [AlgebraicGeometry.IsClosedImmersion l] [IsReduced Q]
    (U : B.affineOpens) (a : Γ(B, U.val))
    (test : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ B)
      (hg : ⊤ ≤ g ⁻¹ᵁ U.val), (∃ z : Spec (.of K) ⟶ Q, z ≫ l = g) ↔
        (g.appLE U.val ⊤ hg).hom a = 0) :
    l.ker.ideal U = (Ideal.span {a}).radical := by
  have red : (l.ker.ideal U).IsRadical := by
    rw [Scheme.Hom.ker_apply]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    rw [RingHom.mem_ker, map_pow] at hn
    exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
  suffices e : PrimeSpectrum.zeroLocus (l.ker.ideal U : Set Γ(B, U.val)) =
      PrimeSpectrum.zeroLocus (Ideal.span {a} : Ideal Γ(B, U.val)) by
    exact red.radical.symm.trans ((PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _).symm.trans
      ((congrArg PrimeSpectrum.vanishingIdeal e).trans (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _)))
  ext p
  let R := Γ(B, U.val)
  let K := AlgebraicClosure p.asIdeal.ResidueField
  let α := algebraMap R p.asIdeal.ResidueField
  let β := algebraMap p.asIdeal.ResidueField K
  let φ : Γ(B, U.val) ⟶ CommRingCat.of K := CommRingCat.ofHom (β.comp α)
  let g := Spec.map φ ≫ U.2.fromSpec
  have hg : ⊤ ≤ g ⁻¹ᵁ U.val := by
    unfold g
    rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]
    exact le_rfl
  have h₀ : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.val := U.2.fromSpec_preimage_self.ge
  have e : g.appLE U.val ⊤ hg = φ ≫ (Scheme.ΓSpecIso _).inv := by
    unfold g
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) U.2.fromSpec U.val ⊤ ⊤ h₀ le_top,
      U.2.fromSpec_appLE_self h₀, Scheme.ΓSpecIso_inv_naturality]
    refine congrArg (_ ≫ ·) ?_
    simp only [Scheme.Hom.appLE]
    exact (congrArg (_ ≫ ·) ((Spec _).presheaf.map_id _)).trans (Category.comp_id _)
  have ker : RingHom.ker (g.appLE U.val ⊤ hg).hom = p.asIdeal := by
    rw [e]
    ext x
    rw [RingHom.mem_ker]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (β (α x)) = 0 ↔ _
    rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1,
      map_eq_zero_iff β β.injective]
    exact (RingHom.mem_ker.symm.trans (by rw [show RingHom.ker α = p.asIdeal from
      Ideal.ker_algebraMap_residueField p.asIdeal]))
  change l.ker.ideal U ≤ p.asIdeal ↔ Ideal.span {a} ≤ p.asIdeal
  rw [← ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, ← test K g hg]
  constructor
  · intro h
    have hk := l.ker.le_ker_of_forall_exists g (fun _ => ⟨U, ⊤, hg, trivial, h⟩)
    exact ⟨AlgebraicGeometry.IsClosedImmersion.lift l g hk, AlgebraicGeometry.IsClosedImmersion.lift_fac l g hk⟩
  · rintro ⟨z, hz⟩
    exact l.ker.ideal_le_ker_appLE (show l.ker ≤ g.ker from hz ▸ Scheme.Hom.le_ker_comp z l) U hg

end HodgeAtoms
