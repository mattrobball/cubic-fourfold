module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.diagonal_conormal_pullback_difference
import TauCeti.RingTheory.Derivation.Localization

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

/-- On an affine scheme, two sections of a sheaf of modules agree once they agree on every
basic open of a global function contained in the open. -/
private lemma affineSection_ext {W : Scheme.{u}} [IsAffine W] {M : W.Modules} {U : W.Opens}
    {s t : Γ(M, U)}
    (h : ∀ (g : Γ(W, ⊤)) (hg : W.basicOpen g ≤ U),
      M.presheaf.map (homOfLE hg).op s = M.presheaf.map (homOfLE hg).op t) : s = t := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen W)) hx
  exact ⟨_, hgU, hxg, h g hgU⟩

/-- On an affine scheme over `Spec R`, a derivation of the structure sheaf is determined by its
values on global functions. -/
private lemma affineDerivation_ext (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W]
    [W.Over (Spec R)] {M : W.Modules} {d₁ d₂ : M.Derivation R}
    (h : ∀ a : Γ(W, ⊤), d₁.d (X := Opposite.op ⊤) a = d₂.d (X := Opposite.op ⊤) a) :
    d₁ = d₂ := by
  ext U s
  refine affineSection_ext (U := U.unop) fun g hg ↦ ?_
  erw [← d₁.d_map, ← d₂.d_map]
  have : IsLocalization.Away g Γ(W, W.basicOpen g) :=
    (isAffineOpen_top W).isLocalization_basicOpen g
  refine congrFun (IsLocalization.eq_of_leibniz (.powers g)
    (T := Γ(W, W.basicOpen g)) (δ₁ := fun t ↦ d₁.d t)
    (δ₂ := fun t ↦ d₂.d t) (fun x y ↦ d₁.d_mul x y) (fun x y ↦ d₂.d_mul x y) fun a ↦ ?_) _
  erw [d₁.d_map (homOfLE le_top).op a, d₂.d_map (homOfLE le_top).op a, h]

/-- On an affine scheme over `Spec R`, two morphisms out of the relative differentials agree
once they agree on the differentials of global functions. -/
private lemma affineDifferentials_hom_ext (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W]
    [W.Over (Spec R)] {M : W.Modules} {φ ψ : W.relativeDifferentials R ⟶ M}
    (h : ∀ a : Γ(W, ⊤), φ.app ⊤ ((W.universalDerivation R).d a) =
      ψ.app ⊤ ((W.universalDerivation R).d a)) : φ = ψ := by
  refine (W.relativeDifferentialsHomEquiv R M).injective ?_
  rw [Scheme.relativeDifferentialsHomEquiv_apply, Scheme.relativeDifferentialsHomEquiv_apply]
  exact affineDerivation_ext R fun a ↦ h a

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the conormal of the relative diagonal gives the sectionwise difference. -/
@[blueprint "affine_relative_diagonal_difference"]
theorem affineRelativeDiagonalDifference
    (R : CommRingCat.{u}) {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j]
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁) :
    letI : W.Over (Spec R) := ⟨s⟩
    let D := W.relativeDifferentials R
    let diagonal := pullback.diagonal s
    let pair := pullback.lift f₀ f₁ hs
    let t := j ≫ f₀
    let square : j ≫ pair = t ≫ diagonal := by
      apply pullback.hom_ext
      · simp [diagonal, pair, t, Category.assoc]
      · simpa [diagonal, pair, t, Category.assoc] using hf.symm
    ∃! Δ : (PB j).obj ((PB f₀).obj D) ⟶ j.conormal.obj,
      ∃ eDiagonal : D ≅ diagonal.conormal.obj,
      (∀ a : Γ(W, ⊤), ∃ z : Γ(diagonal.ker.sheaf, ⊤),
        diagonal.ker.sheafι.app ⊤ z =
          (pullback.snd s s).appTop a - (pullback.fst s s).appTop a ∧
        eDiagonal.hom.app ⊤ ((W.universalDerivation R).d a) =
          Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.inv ⊤
            (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z)) ∧
      Δ =
        (PB j).map ((PB f₀).map eDiagonal.hom) ≫
          (PBComp j f₀).hom.app diagonal.conormal.obj ≫
          conormalSquareMap square ∧
      ∀ a : Γ(W, ⊤), ∃ z : Γ(j.ker.sheaf, ⊤),
        j.ker.sheafι.app ⊤ z = f₁.appTop a - f₀.appTop a ∧
        Δ.app (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f₀).obj D) ⊤
            (f₀.pullbackSectionsLE D ⊤ ⊤ (by simp) ((W.universalDerivation R).d a))) =
          Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤)
            (j.pullbackSections j.ker.sheaf ⊤ z) := by
  let : W.Over (Spec R) := ⟨s⟩
  intro D diagonal pair t square
  obtain ⟨e, he⟩ := affineDiagonalConormalIso_exists R s
  refine ⟨_, ⟨e, he, rfl, diagonalConormalPullback_difference R s f₀ f₁ j hs hf e he⟩, ?_⟩
  rintro Δ ⟨e', he', rfl, -⟩
  have hee : e'.hom = e.hom := affineDifferentials_hom_ext R fun a ↦ by
    obtain ⟨z, hz, hez⟩ := he a
    obtain ⟨z', hz', hez'⟩ := he' a
    rw [hez, hez', Scheme.IdealSheafData.sheafι_app_injective _ _ (hz'.trans hz.symm)]
  rw [hee]

end HodgeAtoms.Stack
