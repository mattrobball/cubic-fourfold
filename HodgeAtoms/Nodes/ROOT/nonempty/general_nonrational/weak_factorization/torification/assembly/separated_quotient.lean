module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.end_over_valuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.chart_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.scaled_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Separatedness of the target of a relatively affine action

Let the rank-one torus act on a normal variety with an affine invariant morphism to `Q`, a scheme
locally of finite type whose functions are the invariant functions. If the open set of points
without a limit at infinity is not empty and has a (separated) geometric quotient, then `Q` is
separated.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

variable {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b]
  [LocallyOfFiniteType b] [QuasiCompact b]
  (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
  (Q : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType Q.hom] (q : Over.mk b ⟶ Q)

/-- Let the rank-one torus act on a normal variety `B`, and let `q : B ⟶ Q` be an affine invariant
morphism to a scheme locally of finite type whose functions are the invariant functions. If the open
set of points without a limit at infinity is not empty and has a geometric quotient, then `Q` is
separated. -/
theorem isSeparated_of_geometricQuotient_of_no_limit [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 true U)
    (hne : (U : Set B).Nonempty)
    (stable : let := action b
      ∀ (u : Kˣ) (y : closedPoints B), y.val ∈ U → (u • y).val ∈ U)
    {P : Scheme} (y : P ⟶ Spec (CommRingCat.of K)) (pi : Over.mk (U.ι ≫ b) ⟶ Over.mk y)
    (geometric : (quotients b normal).2.2.1 U stable y pi) : IsSeparated Q.hom := by
  have hN : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have hgeo := (quotients_geometric_iff b normal U stable y pi).mp geometric
  have hysep : IsSeparated y := hgeo.2.1
  have hpinv := hgeo.2.2.2.2.choose
  let actU := openAction b U stable
  let actU' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (U.ι ≫ b))
  have hpinv' : actU'.smul ≫ pi = snd 𝔾 _ ≫ pi := by
    change ((gmHom).hom.hom ▷ _ ≫ actU.smul) ≫ pi = _
    rw [Category.assoc, hpinv, whiskerRight_snd_assoc]
  refine IsSeparated.of_valuativeCriterion Q.hom ?_
  intro S
  constructor
  rintro ⟨l₁, hl₁, hl₁'⟩ ⟨l₂, hl₂, hl₂'⟩
  ext : 1
  dsimp at *
  -- a point of `U` over the generic point, with values in an algebraically closed field
  let k₀ : Spec (CommRingCat.of S.K) := IsLocalRing.closedPoint S.K
  obtain ⟨x, hxU, hx⟩ := exists_mem_no_limit_over b normal Q q hinv hsec hU hne stable (S.i₁ k₀)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι ≫ q.left) (g := S.i₁)
    ⟨x, hxU⟩ k₀ hx
  let Z := Limits.pullback (U.ι ≫ q.left) S.i₁
  let F := AlgebraicClosure (Z.residueField z)
  let Φ : Spec (CommRingCat.of F) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) F)) ≫ Z.fromSpecResidueField z
  let Φ₀ : Spec (CommRingCat.of F) ⟶ U.toScheme := Φ ≫ Limits.pullback.fst _ _
  let κ : CommRingCat.of S.K ⟶ CommRingCat.of F :=
    Spec.preimage (Φ ≫ Limits.pullback.snd (U.ι ≫ q.left) S.i₁)
  have hκ : Φ₀ ≫ U.ι ≫ q.left = Spec.map κ ≫ S.i₁ := by
    rw [Spec.map_preimage]
    exact (Category.assoc Φ _ _).trans
      ((congrArg (Φ ≫ ·) Limits.pullback.condition).trans (Category.assoc _ _ _).symm)
  let : Algebra K F := (Spec.preimage (Φ₀ ≫ U.ι ≫ b)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap K F)) = Φ₀ ≫ U.ι ≫ b := Spec.map_preimage _
  let φ : (Spec (CommRingCat.of F)).asOver 𝐒 ⟶ Over.mk (U.ι ≫ b) := Over.homMk Φ₀ halg.symm
  let ρ₀ : S.R →+* F := κ.hom.comp (algebraMap S.R S.K)
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing ρ₀
  let ρ : S.R →+* O := ρ₀.codRestrict O hO
  have hρ : IsLocalHom ρ := hloc
  let j : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom O.subtype)
  let m : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of S.R) := Spec.map (CommRingCat.ofHom ρ)
  have hjm : j ≫ m = Spec.map κ ≫ Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  let c : Spec (CommRingCat.of O) := IsLocalRing.closedPoint O
  let c₀ : Spec (CommRingCat.of S.R) := IsLocalRing.closedPoint S.R
  have hmc : m c = c₀ := IsLocalRing.comap_closedPoint ρ
  -- translates extending over the valuation ring
  have key : ∀ l : Spec (CommRingCat.of S.R) ⟶ Q.left,
      Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l = S.i₁ → l ≫ Q.hom = S.i₂ →
      ∃ ψ : Spec (CommRingCat.of O) ⟶ U.toScheme, q.left (ψ c).1 = l c₀ ∧
        (ψ ≫ pi.left) ≫ y = m ≫ S.i₂ ∧ j ≫ ψ ≫ pi.left = Φ₀ ≫ pi.left := by
    intro l hl hl'
    obtain ⟨T, hT, hy, -⟩ := exists_isAffineOpen_mem_and_subset
      (show l c₀ ∈ (⊤ : Q.left.Opens) from trivial)
    have htop : l ⁻¹ᵁ T = ⊤ := (IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ T)).mp hy
    have hlr : Set.range l ⊆ Set.range T.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact htop.ge (show w ∈ (⊤ : (Spec (CommRingCat.of S.R)).Opens) from trivial)
    let g : Spec (CommRingCat.of O) ⟶ T.toScheme := m ≫ IsOpenImmersion.lift T.ι l hlr
    have hgT : g ≫ T.ι = m ≫ l := by
      rw [Category.assoc, IsOpenImmersion.lift_fac]
    have hg : Spec.map (CommRingCat.ofHom O.subtype) ≫ g ≫ T.ι = φ.left ≫ U.ι ≫ q.left := by
      change j ≫ g ≫ T.ι = Φ₀ ≫ U.ι ≫ q.left
      rw [hgT, ← Category.assoc, hjm, Category.assoc, hl, hκ]
    obtain ⟨t, ψ, hψ, hψt⟩ := exists_translate_extension_of_no_limit b normal Q q hinv hsec hU
      stable T hT O φ g hg
    have hψt' : j ≫ ψ = (t • φ).left := hψt
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have h1 := congrArg (fun k : Spec (CommRingCat.of O) ⟶ Q.left => k c) (hψ.trans hgT)
      refine Eq.trans h1 ?_
      change l (m c) = l c₀
      rw [hmc]
    · have h1 : pi.left ≫ y = U.ι ≫ b := Over.w pi
      have h2 : q.left ≫ Q.hom = b := Over.w q
      rw [Category.assoc, h1, ← h2, ← Category.assoc U.ι, ← Category.assoc, hψ, hgT, Category.assoc,
        hl']
    · have h1 : (t • φ) ≫ pi = φ ≫ pi := by
        rw [Hom.smul_def, Category.assoc]
        exact (congrArg (lift t φ ≫ ·) hpinv').trans (lift_snd_assoc _ _ _)
      rw [← Category.assoc, hψt']
      exact congrArg Over.Hom.left h1
  obtain ⟨χ₁, h₁, h₁', h₁''⟩ := key l₁ hl₁ hl₁'
  obtain ⟨χ₂, h₂, h₂', h₂''⟩ := key l₂ hl₂ hl₂'
  have hjdom : IsDominant j := isDominant_specMap_of_injective O.subtype Subtype.val_injective
  have hψ : χ₁ ≫ pi.left = χ₂ ≫ pi.left :=
    ext_of_isDominant_of_isSeparated y (h₁'.trans h₂'.symm) j (h₁''.trans h₂''.symm)
  -- both morphisms map to one affine open
  obtain ⟨T, hT, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show l₁ c₀ ∈ (⊤ : Q.left.Opens) from trivial)
  have hsat := geometricQuotient_preimage_image_eq b normal U stable y pi geometric (q.left ⁻¹ᵁ T)
    (stable_preimage_of_invariant b Q q hinv T)
  have hy₂ : l₂ c₀ ∈ T := by
    have h3 : χ₂ c ∈ pi.left ⁻¹' (pi.left '' {x : U.toScheme | x.val ∈ q.left ⁻¹ᵁ T}) := by
      refine ⟨χ₁ c, ?_, congrArg (fun k : Spec (CommRingCat.of O) ⟶ P => k c) hψ⟩
      change q.left (χ₁ c).1 ∈ T
      rw [h₁]
      exact hy
    rw [hsat] at h3
    have h4 : q.left (χ₂ c).1 ∈ T := h3
    rwa [h₂] at h4
  have hlift : ∀ l : Spec (CommRingCat.of S.R) ⟶ Q.left, l c₀ ∈ T →
      Set.range l ⊆ Set.range T.ι := by
    intro l hl
    have htop : l ⁻¹ᵁ T = ⊤ := (IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ T)).mp hl
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact htop.ge (show w ∈ (⊤ : (Spec (CommRingCat.of S.R)).Opens) from trivial)
  have hTa : IsAffine T.toScheme := hT
  have h3 : IsOpenImmersion.lift T.ι l₁ (hlift l₁ hy) =
      IsOpenImmersion.lift T.ι l₂ (hlift l₂ hy₂) := by
    refine eq_of_comp_eq_of_injective (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)))
      (appTop_specMap_injective _ (IsFractionRing.injective S.R S.K)) ?_
    rw [← cancel_mono T.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, hl₁, hl₂]
  rw [← IsOpenImmersion.lift_fac T.ι l₁ (hlift l₁ hy), h3, IsOpenImmersion.lift_fac]

end HodgeAtoms
