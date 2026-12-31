module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open TauCeti.DiagonalizableGroup

universe u

namespace HodgeAtoms.Stack

private theorem toSpecΓ_comp_specMap_appTop_inv' {Y : Scheme.{u}} {RB : CommRingCat.{u}}
    (φ : RB ⟶ Γ(Y, ⊤)) (a : RB) :
    (Y.toSpecΓ ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso RB).inv a) = φ a := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h.symm, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The character scalar in the coordinate formula for the character action on the affine
line, for a basis character `single i 1` of a split torus over a field, is the `i`-th
coordinate unit of the corresponding torus point. -/
theorem splitTorus_character_scalar_eq {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    (σ : Type u) [Finite σ] (i : σ)
    (g : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of K)) ⟶
      (SplitTorus.groupScheme K σ).X) :
    letI : Algebra (ULift.{u} ℤ) R :=
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
    (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
        (R := ULift.{u} ℤ) (A := R)
        (Over.homMk ((g ≫ (splitTorusOverSpecIso K σ).symm.hom.hom.hom).left ≫
            Limits.pullback.fst _ _) (specULiftZIsTerminal.hom_ext _ _) ≫
          (SplitTorus.characterGroupSchemeMap (R := ULift.{u} ℤ)
            (Finsupp.single i 1)).hom.hom) : R) =
      ((SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i) : R) := by
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  letI : Algebra (ULift.{u} ℤ) K :=
    ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom).toAlgebra
  set G := SplitTorus.characterGroup σ
  set gℤ : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶
      (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X :=
    Over.homMk ((g ≫ (splitTorusOverSpecIso K σ).symm.hom.hom.hom).left ≫
      Limits.pullback.fst _ _) (specULiftZIsTerminal.hom_ext _ _)
  have h1 : (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
        (R := ULift.{u} ℤ) (A := R)
        (gℤ ≫ (SplitTorus.characterGroupSchemeMap (R := ULift.{u} ℤ)
          (Finsupp.single i 1)).hom.hom) : R) =
      ((SplitTorus.schemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) gℤ i) : R) := by
    have h := SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
      (R := ULift.{u} ℤ) (A := R) (Finsupp.single i 1) gℤ
    have h2 := congrArg Units.val h
    simpa using h2
  rw [h1]
  -- both sides via torusPointsHom
  have hkey : (torusPointsHom (K := ULift.{u} ℤ) G gℤ).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) =
      (torusPointsHom (K := K) G g).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) := by
    have eℤ := pointsHom_left (K := ULift.{u} ℤ) G gℤ
    have eK := pointsHom_left (K := K) G g
    rw [unit_left_spec] at eℤ eK
    have aℤ := congrArg (fun φ => φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra (ULift.{u} ℤ) G))).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1))) eℤ
    have aK := congrArg (fun φ => φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra K G))).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1))) eK
    have hcompℤ := toSpecΓ_comp_specMap_appTop_inv' (torusPointsHom (K := ULift.{u} ℤ) G gℤ)
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)
    have hcompK := toSpecΓ_comp_specMap_appTop_inv' (torusPointsHom (K := K) G g)
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)
    have hiso := HodgeAtoms.splitTorusOverSpecIso_inv_fst_eqToHom (R := K) (j := σ)
    have hleft : gℤ.left = g.left ≫ (splitTorusOverSpecIso K σ).symm.hom.hom.hom.left ≫
        Limits.pullback.fst _ _ := by
      show ((g ≫ (splitTorusOverSpecIso K σ).symm.hom.hom.hom).left ≫ _) = _
      rw [Over.comp_left]
      exact Category.assoc _ _ _
    have hmid : (gℤ.left ≫ eqToHom (groupScheme_X_left (ULift.{u} ℤ) G)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) G))).inv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) =
        (g.left ≫ eqToHom (groupScheme_X_left K G)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K G))).inv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
      rw [hleft]
      simp only [Iso.symm_hom]
      simp only [Category.assoc]
      rw [hiso]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have hnat : ∀ {RB SB : CommRingCat.{u}} (φ : RB ⟶ SB) (a : RB),
          (Spec.map φ).appTop ((Scheme.ΓSpecIso RB).inv a) = (Scheme.ΓSpecIso SB).inv (φ a) := by
        intro RB SB φ a
        have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
        exact h.symm
      rw [hnat]
      simp
      rfl
    exact hcompℤ.symm.trans (aℤ.symm.trans (hmid.trans (aK.trans hcompK)))
  have eℤ := ConcreteCategory.congr_hom (pointsHom_affine (K := ULift.{u} ℤ) (A := R) G gℤ)
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)
  have eK := ConcreteCategory.congr_hom (pointsHom_affine (K := K) (A := R) G g)
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)
  calc ((SplitTorus.schemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) gℤ i) : R) =
        (DiagonalizableGroup.groupSchemePointsMulEquiv G gℤ).ofConv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) :=
      SplitTorus.schemePointsMulEquiv_apply_coe gℤ i
    _ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          ((torusPointsHom (K := ULift.{u} ℤ) G gℤ).hom
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := eℤ.symm
    _ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          ((torusPointsHom (K := K) G g).hom
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) :=
      congrArg _ hkey
    _ = (DiagonalizableGroup.groupSchemePointsMulEquiv G g).ofConv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) := eK
    _ = ((SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i) : R) :=
      (SplitTorus.schemePointsMulEquiv_apply_coe g i).symm

end HodgeAtoms.Stack
