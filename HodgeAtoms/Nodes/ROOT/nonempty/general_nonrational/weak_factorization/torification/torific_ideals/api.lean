module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.Concepts.AkmwToroidalGmAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry

/-!
# Properties of the torific ideals and of the torific blow-up
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- The `c`-torific ideal is equivariant, and its stalk at a closed point outside the union of the
nonclosed orbits is the local ideal of the character `c`. -/
theorem torificIdeals_character_ideal
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE : quasiElementary b normal)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      have : IsIntegral (Over.mk b).left := ‹_›
      have : IsSeparated (Over.mk b).hom := ‹_›
      have : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      have : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (c : ℤ) :
    let J : B.IdealSheafData :=
      (torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c
    J.comap (γ[𝐆, Over.mk b]).left = J.comap (snd 𝐆 (Over.mk b)).left ∧
      ∀ p : closedPoints B,
        p.val ∉ ⋃ (q : closedPoints B)
          (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
          Set.range (ClosedPointAction.orbit b q).left →
        J.stalkIdeal p.val = torificStalkCharacterIdeal b p c :=
  have h := (Classical.choose_spec
    (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists).2
  ⟨h.1, fun p hp => (h.2 p hp).trans (torificStalkCharacterIdeal_eq_span b p c).symm⟩

/-- The torific ideal is the product of the `c j`-torific ideals, and the torific blow-up is a
normalized blow-up of it. -/
theorem torificIdeals_blowup
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE : quasiElementary b normal)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      have : IsIntegral (Over.mk b).left := ‹_›
      have : IsSeparated (Over.mk b).hom := ‹_›
      have : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      have : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (n : ℕ) (c : Fin n → ℤ) (hc : (torificIdeals K).2.2.1 B b n c) :
    let data := (torificIdeals K).2.2.2 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good
      hloc n c hc
    data.1 = ∏ j,
        (torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j) ∧
      IsNormalizedBlowUp data.1 data.2.2 := by
  intro data
  have h1 : data.1 = ∏ j,
      (torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j) := rfl
  have h2 : IsIntegral data.1.blowUp := by
    rw [h1]
    exact blowup_prod_is_integral B _ fun j =>
      c_torific_ideal_nonzero b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j)
  exact ⟨h1, isNormalizedBlowUp_normalization b data.1⟩

end HodgeAtoms
