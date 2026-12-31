module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.def.chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point

/-!
# Action pullback of a weight function

For an affine scheme with a `G_m`-action, a function of weight `d` pulls back along the
action morphism to the character `t ^ d` times its pullback along the second projection.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Over an affine test scheme, the `Spec`-points equivalence for `G_m` agrees with the
global-sections equivalence read through `ΓSpecIso`. -/
theorem pointsMulEquiv_eq_unitsMap_algΓ {K C : Type u} [Field K] [CommRing C] [Algebra K C]
    (p : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
      (multiplicativeGroupScheme K).X) :
    multiplicativeGroupSchemePointsMulEquiv p =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.toMonoidHom
        (multiplicativeGroupSchemePointsAlgΓMulEquiv _ p) := by
  apply Units.ext
  have h : (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom
        ((HodgeAtoms.Stack.torusPointsHom multiplicativeCharacterGroup p).hom
          (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1)) =
      (groupSchemePointsMulEquiv multiplicativeCharacterGroup p).ofConv
        (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1) :=
    ConcreteCategory.congr_hom
      (HodgeAtoms.Stack.pointsHom_affine multiplicativeCharacterGroup p)
      (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1)
  rw [HodgeAtoms.Stack.torusPointsHom_apply_single] at h
  rw [multiplicativeGroupSchemePointsMulEquiv_apply, schemePointsMulEquiv_apply_coe]
  erw [Units.coe_map, multiplicativeGroupSchemePointsAlgΓMulEquiv_apply,
    schemePointsAlgΓMulEquiv_apply_coe]
  exact h.symm

/-- The pullback of a weight-`d` function along the action morphism is the character
`t ^ d` times its pullback along the second projection. -/
theorem IsWeightFunction.smul_appTop_eq {K : Type u} [Field K]
    {V : Over (Spec (CommRingCat.of K))} [IsAffine V.left]
    [ModObj (multiplicativeGroupScheme K).X V] {d : ℤ} {a : Γ(V.left, ⊤)}
    (ha : IsWeightFunction K V d a) :
    (γ[(multiplicativeGroupScheme K).X, V]).left.appTop a =
      (fst (multiplicativeGroupScheme K).X V).left.appTop
          (((multiplicativeGroupSchemePointsAlgΓMulEquiv
              (multiplicativeGroupScheme K).X (𝟙 _)) ^ d).val) *
        (snd (multiplicativeGroupScheme K).X V).left.appTop a := by
  have haff : IsAffine ((multiplicativeGroupScheme K).X ⊗ V).left :=
    inferInstanceAs (IsAffine (Limits.pullback (multiplicativeGroupScheme K).X.hom V.hom))
  obtain ⟨C, _, _, ⟨κ⟩⟩ := exists_specOver_iso K ((multiplicativeGroupScheme K).X ⊗ V)
  set t : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
      (multiplicativeGroupScheme K).X := κ.hom ≫ fst _ _ with ht
  set v : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V :=
    κ.hom ≫ snd _ _ with hv
  set c : C := (Scheme.ΓSpecIso (CommRingCat.of C)).hom (v.left.appTop a) with hcdef
  have hc : v.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id _).symm
  have h2 := isWeightFunction_iff.mp ha C t v c hc
  have htvs : t • v = κ.hom ≫ γ[(multiplicativeGroupScheme K).X, V] := by
    rw [ht, hv, Hom.smul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [htvs] at h2
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
  have e1 := multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp κ.hom
    (fst (multiplicativeGroupScheme K).X V)
  have e2 := multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp
    (fst (multiplicativeGroupScheme K).X V) (𝟙 (multiplicativeGroupScheme K).X)
  rw [Category.comp_id] at e2
  have hpoints : multiplicativeGroupSchemePointsMulEquiv t ^ d =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.toMonoidHom
        (Units.map κ.hom.left.appTop.hom.toMonoidHom
          (Units.map (fst (multiplicativeGroupScheme K).X V).left.appTop.hom.toMonoidHom
            ((multiplicativeGroupSchemePointsAlgΓMulEquiv
                (multiplicativeGroupScheme K).X (𝟙 _)) ^ d))) := by
    rw [ht, pointsMulEquiv_eq_unitsMap_algΓ, e1, e2]
    erw [← map_zpow, ← map_zpow, ← map_zpow]
    rfl
  have hinj : Function.Injective κ.hom.left.appTop := by
    have hiso1 : IsIso κ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map κ.hom))
    have hiso2 : IsIso κ.hom.left.appTop :=
      inferInstanceAs (IsIso (Scheme.Γ.map κ.hom.left.op))
    exact (asIso κ.hom.left.appTop).commRingCatIsoToRingEquiv.injective
  have hvsnd : κ.hom.left.appTop ((snd (multiplicativeGroupScheme K).X V).left.appTop a) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv c := by
    rw [← hc, hv]
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hinv_id : ∀ x : Γ(Spec (CommRingCat.of C), ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv ((Scheme.ΓSpecIso (CommRingCat.of C)).hom x) =
        x := fun x =>
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id x
  apply hinj
  rw [h2, hpoints]
  erw [Units.coe_map, Units.coe_map, Units.coe_map, map_mul, hinv_id, ← hvsnd, ← map_mul]
  rfl

end HodgeAtoms
