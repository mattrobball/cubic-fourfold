module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.char_unit_hom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- On affine tests, the character unit of the standard coordinate character of the rank-one
split torus is a bijection onto the units of the test algebra. -/
theorem charUnit_single_bijective
    {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] :
    Function.Bijective (fun g :
      (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X =>
      charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm
        (Finsupp.single (⟨0⟩ : ULift.{u} (Fin 1)) (1 : ℤ)) g) := by
  let σ := ULift.{u} (Fin 1)
  let T := TauCeti.SplitTorus.groupScheme k σ
  let U := (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k))
  let split := (splitTorusOverSpecIso k σ).symm
  change Function.Bijective (fun g : U ⟶ T.X =>
    charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g)
  let f : Γ(U.left, ⊤) →* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom
  have hf_inj : Function.Injective f :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
  have hmap_inj : Function.Injective (Units.map f) :=
    Units.map_injective (f := f) hf_inj
  have hΦ : ∀ g : U ⟶ T.X,
      Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g) =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g (⟨0⟩ : σ) := by
    intro g
    calc
      Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g)
          = TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
              (R := k) (A := R)
              (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
                (Finsupp.single (⟨0⟩ : σ) (1 : ℤ))).hom.hom) := by
            apply Units.ext
            change (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
                (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g).val =
              ((TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
                (R := k) (A := R)
                (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
                  (Finsupp.single (⟨0⟩ : σ) (1 : ℤ))).hom.hom)) : R)
            simpa only [split, σ] using
              charUnit_affine_field 1 (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) R g
      _ = (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)).prod
            (fun i m => TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g i ^ m) := by
            rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
              (R := k) (A := R) (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g]
      _ = TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g (⟨0⟩ : σ) := by
            rw [Finsupp.prod_single_index (h_zero := by simp), zpow_one]
  let e₁ : (U ⟶ T.X) ≃* (σ → Rˣ) :=
    TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) (sigma := σ)
  have hs_bij : Function.Bijective
      (fun g : U ⟶ T.X =>
        TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g) := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      exact e₁.injective h
    · intro c
      exact e₁.surjective c
  have heval_bij : Function.Bijective (fun c : (σ → Rˣ) => c (⟨0⟩ : σ)) := by
    constructor
    · intro c₁ c₂ h
      funext i
      have h₁ : c₁ i = c₁ (⟨0⟩ : σ) :=
        congrArg c₁ (Subsingleton.elim i (⟨0⟩ : σ))
      have h₂ : c₂ (⟨0⟩ : σ) = c₂ i :=
        congrArg c₂ (Subsingleton.elim (⟨0⟩ : σ) i)
      exact h₁.trans (h.trans h₂)
    · intro u
      exact ⟨fun _ => u, rfl⟩
  have hΦ_fun : (fun g : U ⟶ T.X =>
      Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g)) =
      (fun c : (σ → Rˣ) => c (⟨0⟩ : σ)) ∘
        (fun g : U ⟶ T.X =>
          TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g) := by
    funext g
    exact hΦ g
  have hcomp_bij : Function.Bijective (fun g : U ⟶ T.X =>
      Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g)) := by
    rw [hΦ_fun]
    exact heval_bij.comp hs_bij
  constructor
  · intro g₁ g₂ h
    exact hcomp_bij.1 (congrArg (fun u => Units.map f u) h)
  · intro u
    obtain ⟨g, hg⟩ := hcomp_bij.2 (Units.map f u)
    refine ⟨g, ?_⟩
    apply hmap_inj
    exact hg

/-- The character unit of the exponent-`n` standard coordinate character is the `n`-th power of
the exponent-one character unit. -/
theorem charUnit_single_pow
    {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (n : ℤ)
    (g : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X) :
    charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm
        (Finsupp.single (⟨0⟩ : ULift.{u} (Fin 1)) n) g =
      (charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm
        (Finsupp.single (⟨0⟩ : ULift.{u} (Fin 1)) 1) g) ^ n := by
  let σ := ULift.{u} (Fin 1)
  let split := (splitTorusOverSpecIso k σ).symm
  let U := (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k))
  change charUnit split (Finsupp.single (⟨0⟩ : σ) n) g =
    (charUnit split (Finsupp.single (⟨0⟩ : σ) 1) g) ^ n
  let f : Γ(U.left, ⊤) →* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom
  have hf_inj : Function.Injective f :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
  have hmap : ∀ m : ℤ,
      Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) m) g) =
        TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
          (R := k) (A := R)
          (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
            (Finsupp.single (⟨0⟩ : σ) m)).hom.hom) := by
    intro m
    apply Units.ext
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (charUnit split (Finsupp.single (⟨0⟩ : σ) m) g).val =
      ((TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
        (R := k) (A := R)
        (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
          (Finsupp.single (⟨0⟩ : σ) m)).hom.hom)) : R)
    simpa only [split, σ] using
      charUnit_affine_field 1 (Finsupp.single (⟨0⟩ : σ) m) R g
  have hsingle : TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g (⟨0⟩ : σ) =
      TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := k) (A := R)
        (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
          (Finsupp.single (⟨0⟩ : σ) (1 : ℤ))).hom.hom) := by
    rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
      (R := k) (A := R) (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g]
    rw [Finsupp.prod_single_index (h_zero := by simp), zpow_one]
  refine (Units.map_injective (f := f) hf_inj) ?_
  calc
    Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) n) g)
        = TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
            (R := k) (A := R)
            (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
              (Finsupp.single (⟨0⟩ : σ) n)).hom.hom) := hmap n
    _ = (Finsupp.single (⟨0⟩ : σ) n).prod
          (fun i m => TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g i ^ m) := by
          rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
            (R := k) (A := R) (Finsupp.single (⟨0⟩ : σ) n) g]
    _ = TauCeti.SplitTorus.schemePointsMulEquiv (R := k) (A := R) g (⟨0⟩ : σ) ^ n := by
          rw [Finsupp.prod_single_index (h_zero := by simp)]
    _ = (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
            (R := k) (A := R)
            (g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := k)
              (Finsupp.single (⟨0⟩ : σ) (1 : ℤ))).hom.hom)) ^ n := by
          rw [hsingle]
    _ = (Units.map f (charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g)) ^ n := by
          rw [hmap 1]
    _ = Units.map f ((charUnit split (Finsupp.single (⟨0⟩ : σ) (1 : ℤ)) g) ^ n) := by
          rw [map_zpow]

end HodgeAtoms.Stack
