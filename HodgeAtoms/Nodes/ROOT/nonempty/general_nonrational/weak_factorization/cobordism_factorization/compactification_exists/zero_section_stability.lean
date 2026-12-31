module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.stalk_ideal_spread
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.Composite.Transition
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.scaling_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.flat_stalk_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.shear

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The coordinate ideal `(t)` on `𝔸(PUnit; Y)` pulls back to zero along the
zero section `homOfVector f 0`: the coordinate map is evaluation at `0`.
(Copied from `zero_section.lean`, where it is private.) -/
private theorem tIdeal_comap_zeroSection {Y X₁ : Scheme.{u}} (f : X₁ ⟶ Y) :
    ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
        (AffineSpace.toSpecMvPoly PUnit Y)).comap
        (AffineSpace.homOfVector f (fun _ => 0)) = ⊥ := by
  rw [← Scheme.IdealSheafData.comap_comp, AffineSpace.homOfVector_toSpecMvPoly]
  show (specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
      (X₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((algebraMap ℤ Γ(X₁, ⊤)).comp
          ULift.ringEquiv.toRingHom) (fun _ => (0 : Γ(X₁, ⊤)))))) = ⊥
  rw [Scheme.IdealSheafData.comap_comp, comap_specIdealSheaf_Spec_map]
  have hev : Ideal.map (MvPolynomial.eval₂Hom ((algebraMap ℤ Γ(X₁, ⊤)).comp
        ULift.ringEquiv.toRingHom) (fun _ => (0 : Γ(X₁, ⊤))))
      (Ideal.span {MvPolynomial.X PUnit.unit}) = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [hev]
  simp only [specIdealSheaf, Ideal.map_bot]
  rw [← Scheme.IdealSheafData.comap_bot]
  congr 1
  apply Scheme.IdealSheafData.ext
  funext U
  simp [Scheme.IdealSheafData.ofIdealTop_ideal]


/-- (JOB 4c) Stability of the zero-section open under the scaling action:
the open `W0` where `J` generates `J + (t)` is stable under the lifted
action (by maximality of `W0` and invariance of the two ideals), the
projection `p : W0 ⟶ X₁` is invariant, and the zero section `s0` is fixed.
The action on `W0` is the restriction of the action on `W`. -/
theorem zeroSectionOpen_stable {Y X₁ W : Scheme.{0}} (y : Y ⟶ 𝐒)
    (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (actY : ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))
    (actW : ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))
    (hequiv : (letI := actW; γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫
        (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) =
      (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ (letI := actY; γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]))
    (hinvY : (letI := actY;
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left)))
    (hcoordY : (letI := actY;
      (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit)))
    (hoverY : (letI := actY;
      (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y)))
    (W0 : W.Opens) (p : W0.toScheme ⟶ X₁) (s0 : X₁ ⟶ W0.toScheme)
    (s : X₁ ⟶ W) (hs : s ≫ w = AffineSpace.homOfVector f (fun _ => 0))
    (hp : p ≫ f = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w))
    (hs0 : s0 ≫ W0.ι = s) (hs0p : s0 ≫ p = 𝟙 X₁)
    (hmax : ∀ W' : W.Opens, (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W'.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W'.ι ≫ w) → W' ≤ W0) :
    ∃ act0 : ModObj 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)),
      (letI := act0;
        (γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) =
          (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
            (letI := actW; γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) ∧
        ((γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ p = (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ p) ∧
        (((𝐆 ◁ (Over.homMk s0 (by show s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s0 W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hs0, ← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left) ≫ (γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left = (snd 𝐆 (Over.mk (f ≫ y))).left ≫ s0)) := by
  letI := actY
  letI := actW
  have hYinv : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
      (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) =
    (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
      (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left) := hinvY
  have hYπ : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫
        (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (AffineSpace PUnit Y ↘ Y) := hoverY
  have hwS : γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] ≫
        (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) =
      (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
        γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)] := hequiv
  have e1 : (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w =
      (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left :=
    congrArg Over.Hom.left hwS
  have e2 : ((𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
        snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left =
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left :=
    congrArg Over.Hom.left (whiskerLeft_snd 𝐆 _)
  have e1' : (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) =
      (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫
          (AffineSpace PUnit Y ↘ Y) := by
    calc (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w ≫
          (AffineSpace PUnit Y ↘ Y)
        = ((γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w) ≫
            (AffineSpace PUnit Y ↘ Y) := (Category.assoc ..).symm
      _ = ((𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
          (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫
            (AffineSpace PUnit Y ↘ Y) := by rw [e1]
      _ = (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
          (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫
            (AffineSpace PUnit Y ↘ Y) := Category.assoc ..
  have e2'0 : (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
          (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) := by
    calc (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (AffineSpace PUnit Y ↘ Y)
        = ((𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left) ≫
            (AffineSpace PUnit Y ↘ Y) := (Category.assoc ..).symm
      _ = ((snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w) ≫
            (AffineSpace PUnit Y ↘ Y) :=
          congrArg (· ≫ (AffineSpace PUnit Y ↘ Y)) e2
      _ = (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w ≫
            (AffineSpace PUnit Y ↘ Y) := Category.assoc ..
  have hπ : (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) := by
    rw [e1', hYπ, e2'0]
  have hcen : ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).comap
      (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left =
    ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).comap
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1,
      Scheme.IdealSheafData.comap_comp, hYinv, ← Scheme.IdealSheafData.comap_comp]
    congr 1
  have hJ : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).comap
      (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left =
    (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).comap
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc]
    rw [hπ]
  have hstab : ∀ x : (𝐆 ⊗ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).left,
      (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) ∈ W0 := by
    intro x
    have e2W0 : ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
        snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left :=
      congrArg Over.Hom.left (whiskerLeft_snd 𝐆 _)
    have e2W0' : (𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ W0.ι := e2W0
    have hsndz : (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) =
      W0.ι ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e2W0']
    have hgenι : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w).comap W0.ι) =
        ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w).comap W0.ι) := by
      rw [← Scheme.IdealSheafData.comap_comp (J.comap (AffineSpace PUnit Y ↘ Y)) W0.ι w,
        ← Scheme.IdealSheafData.comap_comp
          (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y)))) W0.ι w]
      exact hgen
    have hst0 : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).stalkIdeal
        (W0.ι ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) =
      ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).stalkIdeal
        (W0.ι ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) :=
      stalkIdeal_eq_of_comap_stalkIdeal_eq W0.ι _ _
        ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)
        (by rw [hgenι])
    have hstsnd : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).stalkIdeal
        ((snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) =
      ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).stalkIdeal
        ((snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) := by
      rw [hsndz]
      exact hst0
    have hst1 : ((((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).comap
        (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left).stalkIdeal
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) =
      (((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).comap
        (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left).stalkIdeal
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) := by
      rw [Scheme.IdealSheafData.stalkIdeal_comap (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w))
          (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x),
        Scheme.IdealSheafData.stalkIdeal_comap
          ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y))).comap w))
          (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x),
        hstsnd]
    have hst2 : ((((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).comap
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left).stalkIdeal
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) =
      (((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).comap
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left).stalkIdeal
        ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x) := by
      rw [hJ, hcen]
      exact hst1
    have hsm : Smooth 𝐆.hom := by
      refine (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K (ringExpChar K) _).mpr ?_
      intro g hg
      have hp0 : ringExpChar K ≠ 0 := by
        rcases expChar_is_prime_or_one (R := K) (q := ringExpChar K) with h | h
        · exact h.pos.ne'
        · rw [h]; norm_num
      obtain ⟨fr, rfl⟩ : ∃ fr : (Fin 1) →₀ ℤ, Multiplicative.ofAdd fr = g :=
        ⟨Multiplicative.toAdd g, by simp⟩
      have hg' : (Multiplicative.ofAdd fr : Multiplicative ((Fin 1) →₀ ℤ)) ^
          (ringExpChar K) = 1 := hg
      have hf : (ringExpChar K) • fr = 0 := by
        have h := congrArg Multiplicative.toAdd hg'
        simpa using h
      have h0 : fr = 0 := by
        refine Finsupp.ext fun i => ?_
        have hi := Finsupp.ext_iff.mp hf i
        simp only [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hi
        rw [Finsupp.zero_apply]
        exact (mul_eq_zero.mp hi).resolve_left (fun h => hp0 (Int.natCast_eq_zero.mp h))
      show Multiplicative.ofAdd fr = Multiplicative.ofAdd (0 : (Fin 1) →₀ ℤ)
      rw [h0]
    haveI : Smooth 𝐆.hom := hsm
    have hγsm : Smooth (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left := by
      rw [← shear_hom_snd, Over.comp_left, Over.snd_left]
      infer_instance
    haveI : Smooth (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left := hγsm
    have hst3 : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)).stalkIdeal
        ((γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) =
      ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)).stalkIdeal
        ((γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left
          ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left x)) :=
      stalkIdeal_eq_of_comap_stalkIdeal_eq
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left _ _ _ hst2
    have hML : (((J.comap (AffineSpace PUnit Y ↘ Y)).comap w)) ≤
        ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap w)) :=
      Scheme.IdealSheafData.comap_mono (f := w) le_sup_left
    obtain ⟨W', hxW', hW'eq⟩ :=
      exists_open_comap_eq_of_stalkIdeal_eq hML hw.admissible _ hst3
    have hle : W' ≤ W0 := hmax W' (by
      rw [← Scheme.IdealSheafData.comap_comp (J.comap (AffineSpace PUnit Y ↘ Y)) W'.ι w,
        ← Scheme.IdealSheafData.comap_comp
          (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y)))) W'.ι w] at hW'eq
      exact hW'eq)
    exact hle hxW'
  have hψrange : Set.range ⇑((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ⊆
      Set.range ⇑W0.ι := by
    intro q hq
    obtain ⟨x, rfl⟩ := hq
    exact ⟨⟨_, hstab x⟩, rfl⟩
  set γ0left := IsOpenImmersion.lift W0.ι
    ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
      (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) hψrange with hγ0leftdef
  have hγ0fac : γ0left ≫ W0.ι =
      (𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left :=
    IsOpenImmersion.lift_fac _ _ _
  have e2' : ((𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
        snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left :=
    congrArg Over.Hom.left (whiskerLeft_snd 𝐆 _)
  have e2'' : (𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
        (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ W0.ι := e2'
  have hπy : (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) ≫ y =
      (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w ≫
        (AffineSpace PUnit Y ↘ Y) ≫ y := by
    simpa only [Category.assoc] using congrArg (· ≫ y) hπ
  have hγ0hom : γ0left ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) =
      (𝐆 ⊗ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom := by
    calc γ0left ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)
        = ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫
            (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) := by
          rw [← Category.assoc γ0left W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hγ0fac]
      _ = (𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            ((γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w ≫
              (AffineSpace PUnit Y ↘ Y) ≫ y) := Category.assoc ..
      _ = (𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            ((snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ w ≫
              (AffineSpace PUnit Y ↘ Y) ≫ y) := by rw [hπy]
      _ = ((𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left) ≫
            (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) := (Category.assoc ..).symm
      _ = ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            W0.ι) ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) :=
          congrArg (· ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) e2'
      _ = (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
            (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) := Category.assoc ..
      _ = (𝐆 ⊗ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom :=
          (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).w
  let γ0 : 𝐆 ⊗ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
      Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) :=
    Over.homMk γ0left hγ0hom
  have hγ0eq : γ0 ≫ (Over.homMk W0.ι rfl :
          Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
          Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) =
      (𝐆 ◁ (Over.homMk W0.ι rfl :
            Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
            Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫
        γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] := by
    apply Over.OverMorphism.ext
    exact hγ0fac
  have hunit0 : (η[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ γ0 =
      (λ_ (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom := by
    apply (cancel_mono (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).mp
    have h1smul : (η[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] =
        (λ_ (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom :=
      ModObj.one_smul (M := 𝐆) _
    rw [Category.assoc, hγ0eq,
      ← Category.assoc (η[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)],
      ← MonoidalCategory.whisker_exchange,
      Category.assoc,
      h1smul,
      MonoidalCategory.leftUnitor_naturality]
  have hassoc0 : (μ[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ γ0 =
      (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (𝐆 ◁ γ0) ≫ γ0 := by
    apply (cancel_mono (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).mp
    have hmulsmul : (μ[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫
        γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] =
        (α_ 𝐆 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫
          (𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫
            γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] :=
      ModObj.mul_smul (M := 𝐆) _
    calc ((μ[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ γ0) ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))
        = (μ[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ (γ0 ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) := Category.assoc ..
      _ = (μ[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ ((𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by rw [hγ0eq]
      _ = ((μ[𝐆] ▷ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] := (Category.assoc ..).symm
      _ = (((𝐆 ⊗ 𝐆) ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ (μ[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)] := by
          rw [← MonoidalCategory.whisker_exchange]
      _ = ((𝐆 ⊗ 𝐆) ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ ((μ[𝐆] ▷ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := Category.assoc ..
      _ = ((𝐆 ⊗ 𝐆) ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ ((α_ 𝐆 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) := by
          rw [hmulsmul]
      _ = (((𝐆 ⊗ 𝐆) ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ (α_ 𝐆 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom) ≫ ((𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) :=
          (Category.assoc ..).symm
      _ = ((α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (𝐆 ◁ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))))) ≫ ((𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by
          simp [associator_naturality]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) ≫ ((𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) :=
          Category.assoc ..
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (((𝐆 ◁ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) ≫ (𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by
          rw [← Category.assoc (𝐆 ◁ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) (𝐆 ◁ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ ((𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by
          rw [← MonoidalCategory.whiskerLeft_comp]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ (γ0 ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by
          rw [← hγ0eq]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (((𝐆 ◁ γ0) ≫ (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) := by
          rw [MonoidalCategory.whiskerLeft_comp]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ γ0) ≫ ((𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) ≫ γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)])) := by
          rw [Category.assoc (𝐆 ◁ γ0) (𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ γ0) ≫ (γ0 ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)))) := by
          rw [← hγ0eq]
      _ = (α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ (((𝐆 ◁ γ0) ≫ γ0) ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))) := by
          rw [← Category.assoc (𝐆 ◁ γ0) γ0 (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))]
      _ = ((α_ 𝐆 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).hom ≫ ((𝐆 ◁ γ0) ≫ γ0)) ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) := (Category.assoc ..).symm
  let act0 : ModObj 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) :=
    ModObj.mk γ0 hunit0 hassoc0
  refine ⟨act0, ?_, ?_, ?_⟩
  · exact hγ0eq
  · have hsm : Smooth 𝐆.hom := by
      refine (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K (ringExpChar K) _).mpr ?_
      intro g hg
      have hp0 : ringExpChar K ≠ 0 := by
        rcases expChar_is_prime_or_one (R := K) (q := ringExpChar K) with h | h
        · exact h.pos.ne'
        · rw [h]; norm_num
      obtain ⟨fr, rfl⟩ : ∃ fr : (Fin 1) →₀ ℤ, Multiplicative.ofAdd fr = g :=
        ⟨Multiplicative.toAdd g, by simp⟩
      have hg' : (Multiplicative.ofAdd fr : Multiplicative ((Fin 1) →₀ ℤ)) ^
          (ringExpChar K) = 1 := hg
      have hf : (ringExpChar K) • fr = 0 := by
        have h := congrArg Multiplicative.toAdd hg'
        simpa using h
      have h0 : fr = 0 := by
        refine Finsupp.ext fun i => ?_
        have hi := Finsupp.ext_iff.mp hf i
        simp only [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hi
        rw [Finsupp.zero_apply]
        exact (mul_eq_zero.mp hi).resolve_left (fun h => hp0 (Int.natCast_eq_zero.mp h))
      show Multiplicative.ofAdd fr = Multiplicative.ofAdd (0 : (Fin 1) →₀ ℤ)
      rw [h0]
    have hflat : Flat 𝐆.hom := inferInstance
    have hflatsnd : Flat (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left := by
      rw [Over.snd_left]
      infer_instance
    have hg0 : γ0left ≫ p ≫ f =
        (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ W0.ι ≫ w ≫
          (AffineSpace PUnit Y ↘ Y) := by
      rw [hp, ← Category.assoc γ0left W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y)), hγ0fac]
      simp only [Category.assoc, Over.comp_left, hπ]
      rw [← Category.assoc (𝐆 ◁ (Over.homMk W0.ι rfl :
              Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
              Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
            (snd 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
            (w ≫ (AffineSpace PUnit Y ↘ Y)), e2'']
      rw [Category.assoc]
    have hadm : (J.comap (γ0left ≫ p ≫ f)).IsInvertible := by
      rw [hg0, Scheme.IdealSheafData.comap_comp,
        ← Category.assoc W0.ι w (AffineSpace PUnit Y ↘ Y),
        Scheme.IdealSheafData.comap_comp, hgen, Scheme.IdealSheafData.comap_comp]
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat
        (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left
        (Scheme.IdealSheafData.IsInvertible.comap_of_flat W0.ι hw.admissible)
    show γ0left ≫ p =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ p
    exact hf.hom_ext (γ0left ≫ p ≫ f) hadm (γ0left ≫ p)
      ((snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ p)
      (Category.assoc γ0left p f)
      (by rw [hg0]; simp only [Category.assoc, hp])
  · have hsm : Smooth 𝐆.hom := by
      refine (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K (ringExpChar K) _).mpr ?_
      intro g hg
      have hp0 : ringExpChar K ≠ 0 := by
        rcases expChar_is_prime_or_one (R := K) (q := ringExpChar K) with h | h
        · exact h.pos.ne'
        · rw [h]; norm_num
      obtain ⟨fr, rfl⟩ : ∃ fr : (Fin 1) →₀ ℤ, Multiplicative.ofAdd fr = g :=
        ⟨Multiplicative.toAdd g, by simp⟩
      have hg' : (Multiplicative.ofAdd fr : Multiplicative ((Fin 1) →₀ ℤ)) ^
          (ringExpChar K) = 1 := hg
      have hf : (ringExpChar K) • fr = 0 := by
        have h := congrArg Multiplicative.toAdd hg'
        simpa using h
      have h0 : fr = 0 := by
        refine Finsupp.ext fun i => ?_
        have hi := Finsupp.ext_iff.mp hf i
        simp only [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hi
        rw [Finsupp.zero_apply]
        exact (mul_eq_zero.mp hi).resolve_left (fun h => hp0 (Int.natCast_eq_zero.mp h))
      show Multiplicative.ofAdd fr = Multiplicative.ofAdd (0 : (Fin 1) →₀ ℤ)
      rw [h0]
    have hflat : Flat 𝐆.hom := inferInstance
    have hflatsnd : Flat (snd 𝐆 (Over.mk (f ≫ y))).left := by
      rw [Over.snd_left]
      infer_instance
    have hcoordY' : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop (AffineSpace.coord Y PUnit.unit) := hcoordY
    have hs0eq : (Over.homMk s0 (by show s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s0 W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hs0, ← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) = (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) := by
      apply Over.OverMorphism.ext
      exact hs0
    have hsweq : (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) = (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) := by
      apply Over.OverMorphism.ext
      exact hs
    have hfsteq : (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left = (fst 𝐆 (Over.mk (f ≫ y))).left :=
      congrArg Over.Hom.left (whiskerLeft_fst 𝐆 (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))
    have hsnd : (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left =
        (snd 𝐆 (Over.mk (f ≫ y))).left ≫ AffineSpace.homOfVector f (fun _ => 0) :=
      congrArg Over.Hom.left (whiskerLeft_snd 𝐆 (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))
    have hF1 : ((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ w =
        (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left := by
      calc ((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ w
          = (𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ ((γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ w) := Category.assoc ..
        _ = (𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ ((𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) := by rw [e1]
        _ = ((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (𝐆 ◁ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left) ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left :=
            (Category.assoc ..).symm
        _ = ((𝐆 ◁ ((Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) ≫ (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))).left) ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left :=
            congrArg (· ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left)
              (congrArg Over.Hom.left (MonoidalCategory.whiskerLeft_comp ..).symm)
        _ = (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left := by rw [hsweq]
    have hxy_over : ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk (f ≫ y))).left ≫ f := by
      calc ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ (AffineSpace PUnit Y ↘ Y)
          = (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ ((γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y)) := Category.assoc ..
        _ = (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y) := by rw [hYπ]
        _ = ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left) ≫ (AffineSpace PUnit Y ↘ Y) := (Category.assoc ..).symm
        _ = ((snd 𝐆 (Over.mk (f ≫ y))).left ≫ AffineSpace.homOfVector f (fun _ => 0)) ≫ (AffineSpace PUnit Y ↘ Y) := by
            rw [hsnd]
        _ = (snd 𝐆 (Over.mk (f ≫ y))).left ≫ f := by
            rw [Category.assoc, AffineSpace.homOfVector_over]
    have hv : ((snd 𝐆 (Over.mk (f ≫ y))).left ≫ s) ≫ w =
        ((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ w := by
      rw [hF1]
      apply AffineSpace.hom_ext
      · calc (((snd 𝐆 (Over.mk (f ≫ y))).left ≫ s) ≫ w) ≫ (AffineSpace PUnit Y ↘ Y)
            = (snd 𝐆 (Over.mk (f ≫ y))).left ≫ f := by
              simp only [Category.assoc]
              rw [← Category.assoc s w (AffineSpace PUnit Y ↘ Y), hs, AffineSpace.homOfVector_over]
          _ = ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ (AffineSpace PUnit Y ↘ Y) := hxy_over.symm
      · intro i
        have hi : i = PUnit.unit := Subsingleton.elim _ _
        subst hi
        have hL : (((snd 𝐆 (Over.mk (f ≫ y))).left ≫ s) ≫ w).appTop
            (AffineSpace.coord Y PUnit.unit) = 0 := by
          calc (((snd 𝐆 (Over.mk (f ≫ y))).left ≫ s) ≫ w).appTop
                (AffineSpace.coord Y PUnit.unit)
              = ((snd 𝐆 (Over.mk (f ≫ y))).left ≫ (s ≫ w)).appTop
                  (AffineSpace.coord Y PUnit.unit) := by rw [Category.assoc]
            _ = ((snd 𝐆 (Over.mk (f ≫ y))).left ≫
                  AffineSpace.homOfVector f (fun _ => 0)).appTop
                  (AffineSpace.coord Y PUnit.unit) := by rw [hs]
            _ = (snd 𝐆 (Over.mk (f ≫ y))).left.appTop
                  ((AffineSpace.homOfVector f (fun _ => 0)).appTop
                    (AffineSpace.coord Y PUnit.unit)) := rfl
            _ = 0 := by
                rw [AffineSpace.homOfVector_appTop_coord, map_zero]
        have hR : ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left).appTop
            (AffineSpace.coord Y PUnit.unit) = 0 := by
          calc ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left).appTop
                (AffineSpace.coord Y PUnit.unit)
              = (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
                  ((γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
                    (AffineSpace.coord Y PUnit.unit)) := rfl
            _ = (𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
                  ((fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
                      (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
                    (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
                      (AffineSpace.coord Y PUnit.unit)) := by rw [hcoordY']
            _ = ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left).appTop
                  (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
                ((𝐆 ◁ (Over.homMk (AffineSpace.homOfVector f (fun _ => 0)) (by show (AffineSpace.homOfVector f (fun _ => 0)) ≫ ((AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left).appTop
                  (AffineSpace.coord Y PUnit.unit) := by
                simp only [map_mul, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
            _ = (fst 𝐆 (Over.mk (f ≫ y))).left.appTop
                  (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
                ((snd 𝐆 (Over.mk (f ≫ y))).left ≫
                  AffineSpace.homOfVector f (fun _ => 0)).appTop
                  (AffineSpace.coord Y PUnit.unit) := by
                rw [hfsteq, hsnd]
            _ = 0 := by
                rw [show ((snd 𝐆 (Over.mk (f ≫ y))).left ≫
                      AffineSpace.homOfVector f (fun _ => 0)).appTop
                      (AffineSpace.coord Y PUnit.unit) =
                    (snd 𝐆 (Over.mk (f ≫ y))).left.appTop
                      ((AffineSpace.homOfVector f (fun _ => 0)).appTop
                        (AffineSpace.coord Y PUnit.unit)) from rfl,
                  AffineSpace.homOfVector_appTop_coord, map_zero, mul_zero]
        rw [hL, hR]
    have hadmW : ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
        (((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ w))).IsInvertible := by
      have hcen0 : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
          (AffineSpace.homOfVector f (fun _ => 0))) = J.comap f := by
        rw [Scheme.IdealSheafData.comap_sup, tIdeal_comap_zeroSection, sup_bot_eq,
          ← Scheme.IdealSheafData.comap_comp, AffineSpace.homOfVector_over]
      rw [hF1, Scheme.IdealSheafData.comap_comp, hYinv,
        ← Scheme.IdealSheafData.comap_comp, hsnd, Scheme.IdealSheafData.comap_comp,
        hcen0]
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hf.admissible
    have hW : (𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left =
        (snd 𝐆 (Over.mk (f ≫ y))).left ≫ s :=
      hw.hom_ext (((𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left) ≫ w) hadmW _ _ rfl hv
    show ((𝐆 ◁ (Over.homMk s0 (by show s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s0 W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hs0, ← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ γ0left) = (snd 𝐆 (Over.mk (f ≫ y))).left ≫ s0
    apply (cancel_mono W0.ι).mp
    have hcomp : (𝐆 ◁ (Over.homMk s0 (by show s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s0 W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hs0, ← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ γ0left ≫ W0.ι =
        (𝐆 ◁ (Over.homMk s (by show s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left := by
      rw [hγ0fac, ← Category.assoc ((𝐆 ◁ (Over.homMk s0 (by show s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) = f ≫ y; rw [← Category.assoc s0 W0.ι (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y), hs0, ← Category.assoc s w ((AffineSpace PUnit Y ↘ Y) ≫ y), hs, ← Category.assoc (AffineSpace.homOfVector f (fun _ => 0)) (AffineSpace PUnit Y ↘ Y) y, AffineSpace.homOfVector_over]) : Over.mk (f ≫ y) ⟶ Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left) ((𝐆 ◁ (Over.homMk W0.ι rfl : Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left)
        (γ[𝐆, Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left]
      congr 1
      rw [← hs0eq]
      exact congrArg Over.Hom.left (MonoidalCategory.whiskerLeft_comp ..).symm
    simp only [Category.assoc, hs0]
    rw [hcomp, hW]

end HodgeAtoms
