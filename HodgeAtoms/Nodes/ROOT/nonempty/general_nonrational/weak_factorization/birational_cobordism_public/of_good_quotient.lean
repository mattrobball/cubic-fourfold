module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.representative_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open

/-!
# Birational cobordisms from good quotients

A normal variety with an effective action of the rank-one torus, an affine good quotient and
nonempty opens of points without a limit at each end is a birational cobordism between the two
geometric quotients of these opens.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- Let the rank-one split torus act effectively on a normal variety `V` over an algebraically
closed field of characteristic zero with an affine good quotient `q : V ⟶ Q`, `Q` separated, and
suppose that the opens `U₁` and `U₂` of points without a limit at the two ends are not empty. Then
`V` is a birational cobordism with these opens between their geometric quotients. The quotient
morphisms are affine, and the quotients are separated over `Q`. -/
theorem exists_birationalCobordism_of_affineGoodQuotient [IsAlgClosed K] [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (effective : ∀ u : Kˣ, (translation v u).hom = 𝟙 (Over.mk v) → u = 1)
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q)
    (hq : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ q = snd 𝔾 (Over.mk v) ≫ q)
    (hgood : affineGoodQuotient 𝔾 (Over.mk v) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) q hq) {U₁ U₂ : V.Opens}
    (hU₁ : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 false U₁)
    (hU₂ : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 true U₂)
    (hne₁ : (U₁ : Set V).Nonempty) (hne₂ : (U₂ : Set V).Nonempty) :
    ∃ (X₁ X₂ : Scheme) (x₁ : X₁ ⟶ Spec (CommRingCat.of K)) (x₂ : X₂ ⟶ Spec (CommRingCat.of K))
      (_ : IsIntegral X₁) (_ : IsSeparated x₁) (_ : LocallyOfFiniteType x₁) (_ : QuasiCompact x₁)
      (_ : IsIntegral X₂) (_ : IsSeparated x₂) (_ : LocallyOfFiniteType x₂) (_ : QuasiCompact x₂)
      (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
      (cob : BirationalCobordism v normal x₁ x₂ φ hφ)
      (r₁ : Over.mk cob.qminus ⟶ Q) (r₂ : Over.mk cob.qplus ⟶ Q),
      cob.sourceOpen = U₁ ∧ cob.targetOpen = U₂ ∧
      IsAffineHom cob.piMinus.left ∧ IsAffineHom cob.piPlus.left ∧
      IsSeparated r₁.left ∧ IsSeparated r₂.left ∧
      cob.piMinus ≫ r₁ =
        (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v) ≫ q ∧
      cob.piPlus ≫ r₂ =
        (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v) ≫ q ∧
      (∃ (act' : ModObj 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)))
        (hp' : act'.smul ≫ cob.piMinus = snd 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) ≫ cob.piMinus),
        affineGoodQuotient 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) (Over.mk cob.qminus)
          act' cob.piMinus hp' ∧
        let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
        IsModHom 𝔾 (Over.homMk cob.sourceOpen.ι rfl :
          Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v)) ∧
      (∃ (act' : ModObj 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)))
        (hp' : act'.smul ≫ cob.piPlus = snd 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) ≫ cob.piPlus),
        affineGoodQuotient 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) (Over.mk cob.qplus)
          act' cob.piPlus hp' ∧
        let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
        IsModHom 𝔾 (Over.homMk cob.targetOpen.ι rfl :
          Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v)) ∧
      (∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)), d < 0 →
        (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
          (translation v u).hom.left.appLE _ _ hle h =
            V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
        V.basicOpen h ≤ cob.sourceOpen →
          ∃ D, IsAffineOpen D ∧ cob.piMinus.left ⁻¹ᵁ D = cob.sourceOpen.ι ⁻¹ᵁ V.basicOpen h) ∧
      (∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)), 0 < d →
        (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
          (translation v u).hom.left.appLE _ _ hle h =
            V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
        V.basicOpen h ≤ cob.targetOpen →
          ∃ D, IsAffineOpen D ∧ cob.piPlus.left ⁻¹ᵁ D = cob.targetOpen.ι ⁻¹ᵁ V.basicOpen h) := by
  have stable₁ := OrbitLimits.representative_stable v normal false U₁ hU₁
  have stable₂ := OrbitLimits.representative_stable v normal true U₂ hU₂
  obtain ⟨Y₁, y₁, p₁, r₁, hgeo₁, haff₁, hsep₁, hpr₁, hG₁, hD₁⟩ :=
    exists_geometricQuotient_of_no_limit v normal Q q hq hgood false hU₁ hne₁ stable₁
  obtain ⟨Y₂, y₂, p₂, r₂, hgeo₂, haff₂, hsep₂, hpr₂, hG₂, hD₂⟩ :=
    exists_geometricQuotient_of_no_limit v normal Q q hq hgood true hU₂ hne₂ stable₂
  have hopen₁ := geometricQuotient_stable_image_isOpen v normal U₁ stable₁ y₁ p₁ hgeo₁ U₂ stable₂
  have hopen₂ := geometricQuotient_stable_image_isOpen v normal U₂ stable₂ y₂ p₂ hgeo₂ U₁ stable₁
  let O₁ : Y₁.Opens := ⟨p₁.left '' {x : U₁.toScheme | x.val ∈ U₂}, hopen₁⟩
  let O₂ : Y₂.Opens := ⟨p₂.left '' {x : U₂.toScheme | x.val ∈ U₁}, hopen₂⟩
  have hf₁ : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ p₁.left) ⊆ Set.range O₁.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_left z,
      (congrArg (· ∈ U₂) (V.homOfLE_apply (inf_le_left : U₁ ⊓ U₂ ≤ U₁) z)).mpr z.2.2, rfl⟩
  have hf₂ : Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ p₂.left) ⊆ Set.range O₂.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_right z,
      (congrArg (· ∈ U₁) (V.homOfLE_apply (inf_le_right : U₁ ⊓ U₂ ≤ U₂) z)).mpr z.2.1, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_overlap_iso v normal U₁ U₂ stable₁ stable₂ y₁ y₂ p₁ p₂ hgeo₁ hgeo₂
    O₁ rfl O₂ rfl (IsOpenImmersion.lift O₁.ι _ hf₁) (IsOpenImmersion.lift_fac _ _ _)
    (IsOpenImmersion.lift O₂.ι _ hf₂) (IsOpenImmersion.lift_fac _ _ _)
  let overlap := (quotients v normal).2.2.2 U₁ U₂ hne₁ hne₂ stable₁ stable₂ y₁ y₂ p₁ p₂ hgeo₁ hgeo₂
    hopen₁ hopen₂ θ hθ
  have hg₁ := (quotients_geometric_iff v normal U₁ stable₁ y₁ p₁).1 hgeo₁
  have hg₂ := (quotients_geometric_iff v normal U₂ stable₂ y₂ p₂).1 hgeo₂
  have i₁ : IsIntegral Y₁ := hg₁.1
  have i₂ : IsSeparated y₁ := hg₁.2.1
  have i₃ : LocallyOfFiniteType y₁ := hg₁.2.2.1
  have i₄ : QuasiCompact y₁ := hg₁.2.2.2.1
  have i₅ : IsIntegral Y₂ := hg₂.1
  have i₆ : IsSeparated y₂ := hg₂.2.1
  have i₇ : LocallyOfFiniteType y₂ := hg₂.2.2.1
  have i₈ : QuasiCompact y₂ := hg₂.2.2.2.1
  have hover : overlap.1.IsOver y₁ y₂ := overlap.2.property.2.2.2.1
  let cob : BirationalCobordism v normal y₁ y₂ overlap.1 hover :=
    { effective := effective
      sourceOpen := U₁
      targetOpen := U₂
      sourceOpen_nonempty := hne₁
      targetOpen_nonempty := hne₂
      sourceOpen_invariant := stable₁
      targetOpen_invariant := stable₂
      sourceOpen_represents_no_limit := hU₁
      targetOpen_represents_no_limit := hU₂
      Qminus := Y₁
      qminus := y₁
      piMinus := p₁
      geometricMinus := hgeo₁
      Qplus := Y₂
      qplus := y₂
      piPlus := p₂
      geometricPlus := hgeo₂
      overlapOpenMinus := hopen₁
      overlapOpenPlus := hopen₂
      theta := θ
      theta_compatible := hθ
      kappa1 := Iso.refl Y₁
      kappa1_over := Category.id_comp _
      kappa2 := Iso.refl Y₂
      kappa2_over := Category.id_comp _
      endpoint_compatibility := by
        intros
        exact (Scheme.RationalMap.comp_id _).trans (Scheme.RationalMap.id_comp _).symm }
  exact ⟨Y₁, Y₂, y₁, y₂, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, overlap.1, hover, cob, r₁, r₂, rfl, rfl,
    haff₁, haff₂, hsep₁, hsep₂, hpr₁, hpr₂, hG₁, hG₂,
    fun O hO d h hd => hD₁ O hO d h (by simpa using hd),
    fun O hO d h hd => hD₂ O hO d h (by simpa using hd)⟩

end HodgeAtoms
