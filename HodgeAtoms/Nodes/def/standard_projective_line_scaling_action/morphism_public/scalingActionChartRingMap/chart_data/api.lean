module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left k
  (TauCeti.SplitTorus.characterGroup index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{u} ℤ
local notation "𝒜" => homogeneousSubmodule (Fin 2) ℤᵘ
local notation "A" => MvPolynomial (Fin 2) ℤᵘ

local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → A) (fun i => isHomogeneous_X _ i) (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover
local notation "q" => (pullback.snd (T).hom (P).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
local notation "𝒱" => (𝒰).pullback₁ q

/-- On chart `i`, the scaling map is Spec of the chart ring map followed by the
chart inclusion, and that ring map evaluates a degree-zero fraction by sending
`X i` to `1` and every other variable to the torus weight times the chart ratio. -/
theorem scalingActionChartData (i : Fin 2) :
    scalingActionChartMap (k := k) (index := index) i =
      ((𝒱).X i).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) ≫
        (𝒰).f i
    ∧ ∀ (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • 1)),
      scalingActionChartRingMap (k := k) (index := index) i
          (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
        eval₂Hom ((Int.castRingHom Γ((𝒱).X i, ⊤)).comp ULift.ringEquiv.toRingHom)
          (fun j => if j = i then 1 else
            ((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)) *
            ((𝒰).pullbackHom q i).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
                (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                  (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))))) p := by
  constructor
  · rfl
  · intro n p hp
    have hlift : ∀ {R : Type u} [CommRing R] (f : A →+* R) (hf : f (X i) = 1)
        (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • 1)),
        ((IsLocalization.Away.lift (X i : A) (g := f) (by simp [hf]) :
            Localization.Away (X i : A) →+* R).comp
          (algebraMap (HomogeneousLocalization.Away 𝒜 (X i : A)) (Localization.Away (X i : A)) :
            HomogeneousLocalization.Away 𝒜 (X i : A) →+* Localization.Away (X i : A)))
          (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = f p := by
      intro R _ f hf n p hp
      rw [RingHom.comp_apply]
      change IsLocalization.lift _ (Localization.mk p (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : A))) = _
      rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [hf]
    unfold scalingActionChartRingMap
    exact hlift _ (by simp) n p hp

end HodgeAtoms
