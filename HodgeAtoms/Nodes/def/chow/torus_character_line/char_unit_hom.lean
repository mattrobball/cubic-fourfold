module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup
open CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- On an affine test the character unit of a point over `k` is the value of the character at the
point over `k`, computed by the Laurent monomial formula. The algebra on `R` is the one induced
by the structure map `Spec R ⟶ Spec k`. -/
theorem charUnit_affine_field
    (r : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ)
    (R : Type u) [CommRing R] [Algebra k R]
    (x : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ (Torus r).X) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (charUnit
        (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ x).val =
      (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := k) (A := R)
        (x ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ).hom.hom) : R) := by
  let : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have h1 := charUnit_affine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ R
    specOverSpec.hom x
  have hIJ :
      (x ≫ (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm.hom.hom.hom).left ≫
          Limits.pullback.fst _ _ ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) =
        x.left ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left k
            (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≫
          Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _
            ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom))) := by
    have e := HodgeAtoms.splitTorusOverSpecIso_inv_fst_eqToHom k (ULift.{u} (Fin r))
    have h := congrArg (fun m => x.left ≫ m) e
    rw [Over.comp_left]
    rw [Category.assoc]
    exact h

  let G := SplitTorus.characterGroup (ULift.{u} (Fin r))
  let p : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶
      (groupScheme (ULift.{u} ℤ) G).X :=
    Over.homMk ((x ≫ (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm.hom.hom.hom).left ≫
      pullback.fst _ _) (specULiftZIsTerminal.hom_ext _ _)
  let a := groupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) G p
  let b := groupSchemePointsMulEquiv (R := k) (A := R) G x
  let i := MonoidAlgebra.mapRingHom G ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom)
  have ha : p.left ≫ eqToHom (groupScheme_X_left (ULift.{u} ℤ) G) =
      Spec.map (CommRingCat.ofHom a.ofConv.toRingHom) :=
    (groupSchemePointsMulEquiv_apply_left_comp G p).trans (CommHopfAlgCat.mapMulEquiv_left a)
  have hb : x.left ≫ eqToHom (groupScheme_X_left k G) =
      Spec.map (CommRingCat.ofHom b.ofConv.toRingHom) :=
    (groupSchemePointsMulEquiv_apply_left_comp G x).trans (CommHopfAlgCat.mapMulEquiv_left b)
  have hab : CommRingCat.ofHom a.ofConv.toRingHom =
      CommRingCat.ofHom (b.ofConv.toRingHom.comp i) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← ha, ← hb]
    exact ((Category.assoc _ _ _).trans hIJ).trans
      (Category.assoc x.left (eqToHom (groupScheme_X_left k G)) (Spec.map (CommRingCat.ofHom i))).symm
  have he : a.ofConv.toRingHom = b.ofConv.toRingHom.comp i :=
    congrArg CommRingCat.Hom.hom hab
  let m : G := Multiplicative.ofAdd χ
  have evalZ := congrArg Units.val
    (multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
      (R := ULift.{u} ℤ) (A := R) G m p)
  have evalK := congrArg Units.val
    (multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap (R := k) (A := R) G m x)
  refine h1.trans ?_
  rw [SplitTorus.characterGroupSchemeMap_def (R := ULift.{u} ℤ) χ,
    SplitTorus.characterGroupSchemeMap_def (R := k) χ]
  refine (evalZ.trans ((schemePointsMulEquiv_apply_coe G p m).trans
    (Eq.trans ?_ ((schemePointsMulEquiv_apply_coe G x m).symm.trans evalK.symm))))
  have he' := DFunLike.congr_fun he (MonoidAlgebra.single m 1)
  simp only [RingHom.comp_apply, i, MonoidAlgebra.mapRingHom_single, map_one] at he'
  exact he'

/-- The character unit attached to a point of a split torus is natural under group scheme
homomorphisms that intertwine the characters. -/
theorem charUnit_comp_groupHom
    (ρ : (Torus s) ⟶ (Torus r)) (χ : ULift.{u} (Fin r) →₀ ℤ) (ψ : ULift.{u} (Fin s) →₀ ℤ)
    (h : ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := k) ψ)
    {U : Over S} (x : U ⟶ (Torus s).X) :
    charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ (x ≫ ρ.hom.hom) =
      charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm ψ x := by

  -- It suffices to compare at the universal affine point of the source torus.
  let G := SplitTorus.characterGroup (ULift.{u} (Fin s))
  let R := MonoidAlgebra k G
  let p := (groupSchemePointsMulEquiv (R := k) (A := R) G).symm
    (WithConv.toConv (AlgHom.id k R))
  have hp : p.left = eqToHom (groupScheme_X_left k G).symm := by
    refine (groupSchemePointsMulEquiv_symm_apply_left (R := k) (A := R) G
      (WithConv.toConv (AlgHom.id k R))).trans ?_
    change Spec.map (𝟙 (CommRingCat.of R)) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  have : IsIso p.left := by
    rw [hp]
    exact (inferInstance : IsIso (eqToHom (groupScheme_X_left k G).symm))
  have : IsIso p.left.appTop := by
    change IsIso (Scheme.Γ.map p.left.op)
    infer_instance
  have hc : ρ.hom.hom ≫ (SplitTorus.characterGroupSchemeMap (R := k) χ).hom.hom =
      (SplitTorus.characterGroupSchemeMap (R := k) ψ).hom.hom := by
    rw [← Grp.comp_hom_hom, h]
  have hu : (charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
      ρ.hom.hom).val = (charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm ψ
        (𝟙 (Torus s).X)).val := by
    apply (ConcreteCategory.bijective_of_isIso p.left.appTop).injective
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
    have hχ := charUnit_affine_field r χ R (p ≫ ρ.hom.hom)
    have hψ := charUnit_affine_field s ψ R p
    rw [Category.assoc, hc, charUnit_comp_val] at hχ
    have hψ' := charUnit_comp_val (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm ψ p
      (𝟙 (Torus s).X)
    rw [Category.comp_id] at hψ'
    rw [hψ'] at hψ
    exact hχ.trans hψ.symm
  apply Units.ext
  rw [charUnit_comp_val, hu, ← charUnit_comp_val, Category.comp_id]

end HodgeAtoms.Stack
