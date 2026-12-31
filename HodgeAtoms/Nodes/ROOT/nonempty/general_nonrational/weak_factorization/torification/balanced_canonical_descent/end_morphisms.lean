module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.end_blow_up

/-!
# The two end morphisms of a blown-up cobordism

Every equivariant cobordism structure on the normalized blow-up of the pullback of an ideal `J` on
the good quotient induces on the two ends the normalized blow-ups along the pullbacks of `J`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- Let `B` be a normal birational cobordism over `ℂ` with affine good quotient `Q`, let `J` be an
ideal on `Q` and `f : B' ⟶ B` a normalized blow-up of the pullback of `J`. Let `s_±` be the
morphisms from the end quotients of `B` to `Q`. For every action on `B'` for which `f` is
equivariant and every cobordism structure on `B'` whose ends are the preimages of the ends of `B`,
there are unique induced morphisms between the end quotients, and they are normalized blow-ups of
the pullbacks of `J` along `s_±`. -/
theorem IsNormalizedBlowUp.exists_end_morphisms
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (J : Q.left.IdealSheafData) (sminus : cob.Qminus ⟶ Q.left) (splus : cob.Qplus ⟶ Q.left)
    (hsminus : cob.piMinus.left ≫ sminus = cob.sourceOpen.ι ≫ pi.left)
    (hsplus : cob.piPlus.left ≫ splus = cob.targetOpen.ι ≫ pi.left)
    {B' : Scheme} {f : B' ⟶ B} (hf : IsNormalizedBlowUp (J.comap pi.left) f) :
    ∀ (_hInt : AlgebraicGeometry.IsIntegral B') (_hSep : IsSeparated (f ≫ b))
        (_hLft : LocallyOfFiniteType (f ≫ b)) (_hQc : QuasiCompact (f ≫ b))
        (normalTor : ∀ x : B', IsIntegrallyClosed (B'.presheaf.stalk x))
        (actTor : ModObj 𝐆 (Over.mk (f ≫ b))),
        letI := actTor
        IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) →
        ∀ (X₁t X₂t : Scheme) (x₁t : X₁t ⟶ 𝐒) (x₂t : X₂t ⟶ 𝐒)
          (_ : AlgebraicGeometry.IsIntegral X₁t) (_ : IsSeparated x₁t)
          (_ : LocallyOfFiniteType x₁t) (_ : QuasiCompact x₁t)
          (_ : AlgebraicGeometry.IsIntegral X₂t) (_ : IsSeparated x₂t)
          (_ : LocallyOfFiniteType x₂t) (_ : QuasiCompact x₂t)
          (φt : X₁t.PartialIso X₂t) (hφt : φt.IsOver x₁t x₂t)
          (cobT : BirationalCobordism (f ≫ b) normalTor x₁t x₂t φt hφt)
          (hsource : cobT.sourceOpen = f ⁻¹ᵁ cob.sourceOpen)
          (htarget : cobT.targetOpen = f ⁻¹ᵁ cob.targetOpen),
          ∃ (fminus : cobT.Qminus ⟶ cob.Qminus) (fplus : cobT.Qplus ⟶ cob.Qplus),
            (∀ g : cobT.Qminus ⟶ cob.Qminus,
              cobT.piMinus.left ≫ g =
                  B'.homOfLE hsource.le ≫ (f ∣_ cob.sourceOpen) ≫ cob.piMinus.left ↔
                g = fminus) ∧
            (∀ g : cobT.Qplus ⟶ cob.Qplus,
              cobT.piPlus.left ≫ g =
                  B'.homOfLE htarget.le ≫ (f ∣_ cob.targetOpen) ≫ cob.piPlus.left ↔
                g = fplus) ∧
            IsNormalizedBlowUp (J.comap sminus) fminus ∧
              IsNormalizedBlowUp (J.comap splus) fplus := by
  intro _ _ _ _ normalTor actTor hmod Y₁ Y₂ y₁ y₂ _ _ _ _ _ _ _ _ χ hχ cobT hsource htarget
  have h₁ := hf.exists_end_isNormalizedBlowUp b normal Q pi hpi hpi_good J normalTor hmod false
    cob.sourceOpen_represents_no_limit cob.sourceOpen_invariant cob.qminus cob.piMinus
    cob.geometricMinus cobT.sourceOpen_represents_no_limit hsource cobT.sourceOpen_invariant
    cobT.qminus cobT.piMinus cobT.geometricMinus sminus hsminus
  have h₂ := hf.exists_end_isNormalizedBlowUp b normal Q pi hpi hpi_good J normalTor hmod true
    cob.targetOpen_represents_no_limit cob.targetOpen_invariant cob.qplus cob.piPlus
    cob.geometricPlus cobT.targetOpen_represents_no_limit htarget cobT.targetOpen_invariant
    cobT.qplus cobT.piPlus cobT.geometricPlus splus hsplus
  exact h₁.elim fun f₁ h₁ => h₂.elim fun f₂ h₂ => ⟨f₁, f₂, h₁.1, h₂.1, h₁.2, h₂.2⟩

end HodgeAtoms
