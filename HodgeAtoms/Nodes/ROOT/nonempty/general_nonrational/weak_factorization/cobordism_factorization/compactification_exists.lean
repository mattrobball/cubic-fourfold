module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.resolved_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_compactification

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- For complete nonsingular `X₁`, `X₂` over `ℂ`, a projective birational morphism
`φ : X₁ → X₂`, and an open `U ⊆ X₁` on which `φ` is an isomorphism, there is a
birational cobordism `B` for `φ` carried by a normal `G`-scheme `V` together with
compactified-cobordism data for `B`, respecting `U`; `V` is smooth over `ℂ`, and the
overlap `B₋ ∩ B₊` contains a marked open over `U` satisfying the marked-open condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists"]
theorem compactificationExists
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (f : X₁ ⟶ X₂) (hf_over : f ≫ x₂ = x₁) [IsGrothendieckProjective f]
    (hf_rational : f.toRationalMap = φ.toRationalMap)
    (U : X₁.Opens) (hU : U ≤ φ.toPartialMap.domain) :
    ∃ (V : Scheme) (v : V ⟶ S) (hInt : IsIntegral V) (hSep : IsSeparated v)
      (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v) (_hSmooth : Smooth v)
      (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
      (hMod : ModObj G (Over.mk v)),
      ∃ (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ),
        ∃ (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B),
          let overlap :=
            (@quotients ℂ _ _ V v hInt hSep hFT hQC normal hMod).2.2.2
              B.sourceOpen B.targetOpen B.sourceOpen_nonempty B.targetOpen_nonempty
              B.sourceOpen_invariant B.targetOpen_invariant
              B.qminus B.qplus B.piMinus B.piPlus
              B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
              B.theta B.theta_compatible
          (@respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁ overlap.1 B.kappa1 B.kappa1_over U) ∧
          letI : IsIntegral V := hInt
          letI : IsSeparated v := hSep
          letI : LocallyOfFiniteType v := hFT
          letI : QuasiCompact v := hQC
          letI : ModObj G (Over.mk v) := hMod
          ∃ UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens,
            markedOpenCondition v normal x₁ x₂ φ hφ B U UB := by
  subst hf_over
  obtain ⟨Z, z, hInt, hProp, hSmooth, normal, hMod, O, hOint, hOqc, normalO, hrest⟩ :=
    exists_resolved_twoEnds (f ≫ x₂) x₂ φ hφ f rfl hf_rational
  obtain ⟨L, actL, P, w, actP, k, hkHom, hkOpen, p, hpaff, hp, s, hsp, hscl, hs, c, hc, h0, hO,
    hdis, m, hmHom, hmOpen, hm, hq0, hgood, H, hcomp, π₂, hπ₂inv, hπ0, hπ1, M, hM, ⟨lin⟩,
    hover⟩ := hrest
  have hxi : ∀ e : Bool, AlgebraicGeometry.IsIntegral
      (Bool.rec (motive := fun _ => Scheme) X₁ X₂ e) := by
    intro e; cases e
    · exact ‹AlgebraicGeometry.IsIntegral X₁›
    · exact ‹AlgebraicGeometry.IsIntegral X₂›
  have hxp : ∀ e : Bool, IsProper (Bool.rec (motive := fun e =>
      Bool.rec (motive := fun _ => Scheme) X₁ X₂ e ⟶ S) (f ≫ x₂) x₂ e) := by
    intro e; cases e
    · exact inferInstanceAs (IsProper (f ≫ x₂))
    · exact inferInstanceAs (IsProper x₂)
  have : Smooth z := hSmooth
  exact exists_compactification_of_twoEnds z normal O normalO
    (fun e => Bool.rec (motive := fun _ => Scheme) X₁ X₂ e)
    (fun e => Bool.rec (motive := fun e => Bool.rec (motive := fun _ => Scheme) X₁ X₂ e ⟶ S)
      (f ≫ x₂) x₂ e)
    (hxi := hxi) (hxp := hxp) L (actL := actL) P w (actP := actP) k (hkHom := hkHom)
    (hkOpen := hkOpen) p (hpaff := hpaff) hp s hsp hscl hs c hc h0 hO hdis m (hmHom := hmHom)
    (hmOpen := hmOpen) hm hq0 hgood H φ hφ f rfl hf_rational hcomp π₂ hπ₂inv hπ0 hπ1 M hM lin
    hover U hU

end HodgeAtoms

end
