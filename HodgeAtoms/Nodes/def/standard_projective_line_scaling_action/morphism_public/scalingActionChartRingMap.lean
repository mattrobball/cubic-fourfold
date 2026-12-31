module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Algebra.Proj.BaseChange

/-!
# The standard scaling action on the projective line

The construction uses the two standard Proj charts, pulled back to the product with
the rank-one split torus on a singleton index type. The normalized homogeneous
coordinates are `[1:a t]` and `[a⁻¹ s:1]`. Projective space is the existing base change of Proj.
-/

@[expose] public section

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

/-- The action's local map: on chart `i`, the `i`-th homogeneous coordinate is one,
and the other coordinate is multiplied by `a` for `i=0` and by `a⁻¹` for `i=1`. -/
@[blueprint "def.standard_projective_line_scaling_action.chart_ring_map"]
noncomputable def scalingActionChartRingMap (i : Fin 2) :
    HomogeneousLocalization.Away 𝒜 (X i) →+* Γ((𝒱).X i, ⊤) := by
  classical
  let Y := (𝒱).X i
  let r : HomogeneousLocalization.Away 𝒜 (X i) :=
    HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
      (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))
  let t : Γ(Y, ⊤) :=
    ((𝒰).pullbackHom q i).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom r)
  let a : Γ(Y, ⊤) :=
    ((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1))
  let f : A →+* Γ(Y, ⊤) :=
    eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
      (fun j => if j = i then 1 else a * t)
  let g : HomogeneousLocalization.Away 𝒜 (X i) →+* Γ(Y, ⊤) :=
    ((IsLocalization.Away.lift (g := f) (X i) (by simp [f])) :
      Localization.Away (X i : A) →+* Γ(Y, ⊤)).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 (X i)) (Localization.Away (X i : A)))
  exact g

/-- The local scaling morphism obtained by applying Spec to the explicit chart ring map. -/
@[blueprint "def.standard_projective_line_scaling_action.chart_map"]
noncomputable def scalingActionChartMap (i : Fin 2) : (𝒱).X i ⟶ Proj 𝒜 :=
  ((𝒱).X i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) ≫
    Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one






end HodgeAtoms
