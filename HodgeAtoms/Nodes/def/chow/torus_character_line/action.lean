module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.unit
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Mod
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import StacksFrontier.AlgebraicGeometry.Topologies.SiteStructureSheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup
open CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}

local notation "T" => Grp.X Tgrp
local notation "A1" => Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)

/-- The point of the split torus over `Spec ℤ` induced by a point of `T` and the
chosen isomorphism to the split torus over `S`. -/
private def charPoint (split : Tgrp ≅ splitTorusOver S σ) {U : Over S} (g : U ⟶ T) :
    Over.mk (U.hom ≫ specULiftZIsTerminal.from S) ⟶
      (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X :=
  Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
    (specULiftZIsTerminal.hom_ext _ _)

/-- The point of the multiplicative group over `Spec ℤ` given by the character `χ`
applied to a point of `T`. -/
private def charGmPoint (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {U : Over S}
    (g : U ⟶ T) :
    Over.mk (U.hom ≫ specULiftZIsTerminal.from S) ⟶
      (multiplicativeGroupScheme (ULift.{u} ℤ)).X :=
  charPoint split g ≫ (SplitTorus.characterGroupSchemeMap χ).hom.hom

/-- The character unit of a point of `T`: a unit of the global functions on the
test scheme. -/
def charUnit (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {U : Over S}
    (g : U ⟶ T) : Γ(U.left, ⊤)ˣ :=
  multiplicativeGroupSchemePointsAlgΓMulEquiv
    (Over.mk (U.hom ≫ specULiftZIsTerminal.from S)) (charGmPoint split χ g)


theorem charUnit_one (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {U : Over S} :
    charUnit split χ (1 : U ⟶ T) = 1 := by
  have hsplit : (1 : U ⟶ T) ≫ split.hom.hom.hom = 1 := by
    have h := map_one (((yonedaGrp.map split.hom).app (op U)).hom')
    exact h
  have hz : charPoint split (1 : U ⟶ T) = 1 := by
    apply Over.OverMorphism.ext
    show (((1 : U ⟶ T) ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _) = _
    rw [hsplit]
    calc ((1 : U ⟶ (splitTorusOver S σ).X).left ≫ Limits.pullback.fst _ _) =
        U.hom ≫ specULiftZIsTerminal.from S ≫
          η[(SplitTorus.groupScheme (ULift.{u} ℤ) σ).X].left :=
        TauCeti.GroupScheme.pullback_mapGrp_one_left_fst _ _ _
      _ = (1 : Over.mk (U.hom ≫ specULiftZIsTerminal.from S) ⟶
            (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X).left := by
        simp [Hom.one_def]
        rw [← Category.assoc,
          specULiftZIsTerminal.hom_ext (U.hom ≫ specULiftZIsTerminal.from S)
            (specULiftZIsTerminal.from U.left)]
  have hchi : (1 : Over.mk (U.hom ≫ specULiftZIsTerminal.from S) ⟶
        (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X) ≫
      (SplitTorus.characterGroupSchemeMap χ).hom.hom = 1 := by
    have h := map_one (((yonedaGrp.map (SplitTorus.characterGroupSchemeMap χ)).app
      (op (Over.mk (U.hom ≫ specULiftZIsTerminal.from S)))).hom')
    exact h
  have h1 : charGmPoint split χ (1 : U ⟶ T) = 1 := by
    show charPoint split (1 : U ⟶ T) ≫ (SplitTorus.characterGroupSchemeMap χ).hom.hom = 1
    rw [hz, hchi]
  show multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ (1 : U ⟶ T)) = 1
  rw [h1]
  exact map_one _

private def toZOf {U : Over S} (h : U ⟶ (splitTorusOver S σ).X) :
    Over.mk (U.hom ≫ specULiftZIsTerminal.from S) ⟶
      (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X :=
  Over.homMk (h.left ≫ Limits.pullback.fst _ _) (specULiftZIsTerminal.hom_ext _ _)

private theorem charPoint_mul_aux {U : Over S} (h₁ h₂ : U ⟶ (splitTorusOver S σ).X) :
    toZOf (h₁ * h₂) = toZOf h₁ * toZOf h₂ := by
  apply Over.OverMorphism.ext
  show ((h₁ * h₂).left ≫ Limits.pullback.fst _ _) = _
  have hmul := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst
    (specULiftZIsTerminal.from S) (SplitTorus.groupScheme (ULift.{u} ℤ) σ) U h₁ h₂
  refine hmul.trans ?_
  simp only [toZOf, Hom.mul_def, Over.comp_left, Over.lift_left, Over.homMk_left] <;> try rfl

theorem charUnit_mul (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {U : Over S}
    (g₁ g₂ : U ⟶ T) :
    charUnit split χ (g₁ * g₂) = charUnit split χ g₁ * charUnit split χ g₂ := by
  have hA : (g₁ * g₂) ≫ split.hom.hom.hom =
      (g₁ ≫ split.hom.hom.hom) * (g₂ ≫ split.hom.hom.hom) := by
    have h := map_mul (((yonedaGrp.map split.hom).app (op U)).hom') g₁ g₂
    exact h
  have hB : toZOf ((g₁ * g₂) ≫ split.hom.hom.hom) =
      toZOf (g₁ ≫ split.hom.hom.hom) * toZOf (g₂ ≫ split.hom.hom.hom) := by
    rw [hA]
    exact charPoint_mul_aux _ _
  have hC : (toZOf (g₁ ≫ split.hom.hom.hom) * toZOf (g₂ ≫ split.hom.hom.hom)) ≫
        (SplitTorus.characterGroupSchemeMap χ).hom.hom =
      (toZOf (g₁ ≫ split.hom.hom.hom) ≫ (SplitTorus.characterGroupSchemeMap χ).hom.hom) *
        (toZOf (g₂ ≫ split.hom.hom.hom) ≫ (SplitTorus.characterGroupSchemeMap χ).hom.hom) := by
    have h := map_mul (((yonedaGrp.map (SplitTorus.characterGroupSchemeMap χ)).app
      (op (Over.mk (U.hom ≫ specULiftZIsTerminal.from S)))).hom')
      (toZOf (g₁ ≫ split.hom.hom.hom)) (toZOf (g₂ ≫ split.hom.hom.hom))
    exact h
  have hGm : charGmPoint split χ (g₁ * g₂) =
      charGmPoint split χ g₁ * charGmPoint split χ g₂ := by
    show toZOf ((g₁ * g₂) ≫ split.hom.hom.hom) ≫
        (SplitTorus.characterGroupSchemeMap χ).hom.hom = _
    rw [hB, hC]
    rfl
  show multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ (g₁ * g₂)) =
    multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ g₁) *
      multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ g₂)
  rw [hGm]
  exact map_mul _ _ _

private theorem charPoint_comp (split : Tgrp ≅ splitTorusOver S σ) {U' U : Over S}
    (f : U' ⟶ U) (g : U ⟶ T) :
    charPoint split (f ≫ g) =
      (Over.homMk f.left (specULiftZIsTerminal.hom_ext _ _) :
        Over.mk (U'.hom ≫ specULiftZIsTerminal.from S) ⟶
          Over.mk (U.hom ≫ specULiftZIsTerminal.from S)) ≫ charPoint split g := by
  apply Over.OverMorphism.ext
  show ((f ≫ g) ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _ =
    f.left ≫ ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
  simp only [Over.comp_left]
  exact Category.assoc _ _ _

theorem charUnit_comp_val (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {U' U : Over S} (f : U' ⟶ U) (g : U ⟶ T) :
    (charUnit split χ (f ≫ g)).val = f.left.appTop.hom (charUnit split χ g).val := by
  have hcomp : charGmPoint split χ (f ≫ g) =
      (Over.homMk f.left (specULiftZIsTerminal.hom_ext _ _) :
        Over.mk (U'.hom ≫ specULiftZIsTerminal.from S) ⟶
          Over.mk (U.hom ≫ specULiftZIsTerminal.from S)) ≫ charGmPoint split χ g := by
    simp only [charGmPoint, charPoint_comp, Category.assoc]
  show (multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ (f ≫ g))).val = _
  rw [hcomp]
  exact congrArg Units.val (multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp _ _)

private def gammaMulAction (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) (U : Over S) :
    MulAction (U ⟶ T) Γ(U.left, ⊤) where
  smul g x := (charUnit split χ g).val * x
  one_smul x := by
    show (charUnit split χ (1 : U ⟶ T)).val * x = x
    rw [charUnit_one split χ]
    simp
  mul_smul g₁ g₂ x := by
    show (charUnit split χ (g₁ * g₂)).val * x =
      (charUnit split χ g₁).val * ((charUnit split χ g₂).val * x)
    rw [charUnit_mul split χ g₁ g₂]
    simp [mul_assoc]

private theorem gamma_hF (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    ∀ ⦃U U' : Over S⦄ (f : U' ⟶ U) (m : U ⟶ T) (x : Γ(U.left, ⊤)),
      letI hU := gammaMulAction split χ U
      letI hU' := gammaMulAction split χ U'
      ((Stacks.Sites.globalSectionsOver S).map f.op (hU.smul m x) : Γ(U'.left, ⊤)) =
        hU'.smul (f ≫ m) ((Stacks.Sites.globalSectionsOver S).map f.op x) := by
  intro U U' f m x
  show f.left.appTop.hom ((charUnit split χ m).val * x) =
    (charUnit split χ (f ≫ m)).val * f.left.appTop.hom x
  rw [charUnit_comp_val split χ f m, map_mul]

/-- The presheaf of global functions is represented by the affine line. -/
private def gammaRepresentableBy :
    (Stacks.Sites.globalSectionsOver S).RepresentableBy A1 where
  homEquiv {U} :=
    (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) U).trans
      (Equiv.funUnique _ _)
  homEquiv_comp {U U'} f g :=
    AffineSpace.homAsOverEquiv_comp (n := ULift.{u} (Fin 1)) (S := S) f g
      (⟨0⟩ : ULift.{u} (Fin 1))

/-- The action of `T` on the affine line over `S` by the character `χ`: a point
`g` multiplies the coordinate by the character unit of `g`. -/
noncomputable def characterAct (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    ModObj T A1 :=
  @TauCeti.ModObj.ofRepresentableBy (Over S) _ _ T _
    (Stacks.Sites.globalSectionsOver S) (gammaMulAction split χ) A1
    (gamma_hF split χ) gammaRepresentableBy

private theorem characterAct_smul_coord (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {U : Over S} (g : U ⟶ T) (v : U ⟶ A1) :
    letI := characterAct split χ
    AffineSpace.homOverEquiv S ⟨(g • v).left, ⟨(g • v).w⟩⟩ ⟨0⟩ =
      (charUnit split χ g).val *
        AffineSpace.homOverEquiv S ⟨v.left, ⟨v.w⟩⟩ ⟨0⟩ := by
  letI hT := characterAct split χ
  letI hU := gammaMulAction split χ U
  have h := @TauCeti.ModObj.homEquiv_smul_ofRepresentableBy (Over S) _ _ T _
    (Stacks.Sites.globalSectionsOver S) (gammaMulAction split χ) A1 (gamma_hF split χ)
    gammaRepresentableBy U g v
  let toSub : ∀ p : U ⟶ A1,
      { f : U.left ⟶ AffineSpace (ULift.{u} (Fin 1)) S // f.IsOver S } :=
    fun p => ⟨p.left, ⟨p.w⟩⟩
  have hhom : ∀ p : U ⟶ A1,
      gammaRepresentableBy.homEquiv p = AffineSpace.homOverEquiv S (toSub p) ⟨0⟩ := by
    intro p
    have h1 : gammaRepresentableBy.homEquiv p =
        (AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1)) (S := S) U) p default := by
      change (Equiv.funUnique _ _) ((AffineSpace.homAsOverEquiv (n := ULift.{u} (Fin 1))
        (S := S) U) p) = _
      rw [Equiv.funUnique_apply]
      rfl
    rw [h1]
    exact (AffineSpace.homAsOverEquiv_apply (S := S) U p default).trans
      ((congrArg (fun i => p.left.appTop (AffineSpace.coord S i))
        (Subsingleton.elim (α := ULift.{u} (Fin 1)) default ⟨0⟩)).trans (by
          rw [AffineSpace.homOverEquiv_apply]))
  generalize hP : g • v = P
  have h1 : AffineSpace.homOverEquiv S (toSub P) ⟨0⟩ =
      gammaRepresentableBy.homEquiv P := (hhom P).symm
  have h2 : (gammaRepresentableBy.homEquiv P : Γ(U.left, ⊤)) =
      hU.smul g (gammaRepresentableBy.homEquiv v) := by
    rw [← hP]
    exact h
  have h3 : hU.smul g (gammaRepresentableBy.homEquiv v) =
      (charUnit split χ g).val * AffineSpace.homOverEquiv S (toSub v) ⟨0⟩ := by
    rw [hhom v]
    rfl
  simpa only [toSub, hP] using (h1.trans h2).trans h3

/-- On an affine test scheme the character unit of a point is the value of the character at the
point, read off over the integers. -/
theorem charUnit_affine (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    (R : Type u) [CommRing R] (f : Spec (CommRingCat.of R) ⟶ S) (g : Over.mk f ⟶ T) :
    letI : Algebra (ULift.{u} ℤ) R :=
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (charUnit split χ g).val =
      (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R)
        (Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
          (specULiftZIsTerminal.hom_ext _ _) ≫
          (SplitTorus.characterGroupSchemeMap χ).hom.hom) : R) := by
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hqq : charGmPoint split χ g =
      (Over.homMk (𝟙 (Spec (CommRingCat.of R))) (specULiftZIsTerminal.hom_ext _ _) :
        Over.mk (f ≫ specULiftZIsTerminal.from S) ⟶
          (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ≫
        (Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
          (specULiftZIsTerminal.hom_ext _ _) ≫
          (SplitTorus.characterGroupSchemeMap χ).hom.hom) := by
    apply Over.OverMorphism.ext
    show ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _) ≫
        (SplitTorus.characterGroupSchemeMap χ).hom.hom.left =
      (𝟙 (Spec (CommRingCat.of R))) ≫
        (((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _) ≫
          (SplitTorus.characterGroupSchemeMap χ).hom.hom.left)
    rw [Category.id_comp]
  show (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ g)).val = _
  rw [hqq, congrArg Units.val (multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp _ _)]
  simp only [Over.homMk_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  exact unit_formula _

/-- The coordinate formula for the character action on affine tests, as in the
statement of `torus_character_line`. -/
theorem characterAct_coord_spec (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    (R : Type u) [CommRing R] (f : Spec (CommRingCat.of R) ⟶ S)
    (g : Over.mk f ⟶ T) (v : Over.mk f ⟶ A1) :
    letI := characterAct split χ
    letI : (Spec (CommRingCat.of R)).Over S := ⟨f⟩
    let coord (p : Over.mk f ⟶ A1) : R :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom
        (AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩)
    letI : Algebra (ULift.{u} ℤ) R :=
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
    let gℤ : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶
        (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X :=
      Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
        (specULiftZIsTerminal.hom_ext _ _)
    let scalar := DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (R := ULift.{u} ℤ) (A := R)
      (gℤ ≫ (SplitTorus.characterGroupSchemeMap χ).hom.hom)
    coord (CartesianMonoidalCategory.lift g v ≫
      @CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ T _ A1 (characterAct split χ)) =
    (scalar : R) * coord v := by
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hunit : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (charUnit split χ g).val =
      (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R)
        (Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
          (specULiftZIsTerminal.hom_ext _ _) ≫
          (SplitTorus.characterGroupSchemeMap χ).hom.hom) : R) := by
    have hqq : charGmPoint split χ g =
        (Over.homMk (𝟙 (Spec (CommRingCat.of R))) (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (f ≫ specULiftZIsTerminal.from S) ⟶
            (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ≫
          (Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
            (specULiftZIsTerminal.hom_ext _ _) ≫
            (SplitTorus.characterGroupSchemeMap χ).hom.hom) := by
      apply Over.OverMorphism.ext
      show ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _) ≫
          (SplitTorus.characterGroupSchemeMap χ).hom.hom.left =
        (𝟙 (Spec (CommRingCat.of R))) ≫
          (((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _) ≫
            (SplitTorus.characterGroupSchemeMap χ).hom.hom.left)
      rw [Category.id_comp]
    show (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split χ g)).val = _
    rw [hqq, congrArg Units.val (multiplicativeGroupSchemePointsAlgΓMulEquiv_precomp _ _)]
    simp only [Over.homMk_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    exact unit_formula _
  refine Eq.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (characterAct_smul_coord split χ g v)) ?_
  rw [map_mul]
  congr 1

/-- The action of a point `g` on a point `v` of the affine line multiplies the coordinate by the
character unit of `g`. -/
theorem characterAct_coord (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {U : Over S} (g : U ⟶ T) (v : U ⟶ A1) :
    letI := characterAct split χ
    let p : U ⟶ A1 := CartesianMonoidalCategory.lift g v ≫
      @CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ T _ A1 (characterAct split χ)
    AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩ =
      (charUnit split χ g).val *
        AffineSpace.homOverEquiv S ⟨v.left, ⟨v.w⟩⟩ ⟨0⟩ :=
  characterAct_smul_coord split χ g v

end HodgeAtoms.Stack
