module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekind.GysinTrivial
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X
/-- On a finite chart of a flat family over the affine line, intersection with the
zero fibre of a class pushed from the chart is the pushforward of the rational
Gysin class for the parameter on the chart. -/
theorem bivariantPrincipalRow {D : StackOver S₀}
    (hD : IsSeparatedDMFiniteType D) (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (hi : IsProperMorphismDMStacks hC hD (C.inclusionOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (ht : IsFlatMorphismDMStacks t)
    (hz : IsTwoCartesian (C.toStackOver D).toBase (C.inclusionOver D).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t)
    (Z : Over S₀) [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (hX : IsSeparatedDMFiniteType (schemeOverStack Z)) (p : StackOver.Hom (schemeOverStack Z) D)
    (hp : IsProperMorphismDMStacks hX hD p)
    (hfin : IsRepresentableWith
      (fun {Y : SchemePresheaf.{0}} {T : Scheme.{0}} (q : Y ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{0}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left)
    (τ : Z.left ⟶ 𝔸(PUnit.{1}; S₀)) (hτ : p.left.vcomp t = schemeStackMap τ) (a : ℤ) :
    let g := τ.appTop (AffineSpace.coord S₀ PUnit.unit)
    let I := Stacks.Divisors.zeroScheme Z.left L₀(Z.left) g
    let A : Over S₀ := Over.mk (I.subschemeι ≫ Z.hom)
    haveI : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
    ∀ (hI : IsSeparatedDMFiniteType (schemeOverStack A))
      (q : StackOver.Hom (schemeOverStack A) (C.toStackOver D))
      (hq : IsProperMorphismDMStacks hI hC q)
      (_ : IsTwoCartesian q.left (schemeStackMap I.subschemeι) (C.inclusionOver D).left p.left)
      (z : (fun d : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom d) (a + 1)),
      (principalCartierChowIntersection_existsUnique hD C hC hi t ht
        ⟨(C.toStackOver D).toBase, hz⟩ a).exists.choose
        (chowProperPushforward ℂ (a+1) hX hD p hp (schemeRationalChow Z (a+1) z)) =
      chowProperPushforward ℂ a hI hC q hq (schemeRationalChow A a
        ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g).toIntLinearMap.baseChange ℚ z)) := by
  intro g I A hI qS hq hcart z
  classical
  have : LocallyOfFiniteType A.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
  let : Z.left.Over S₀ := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  let : A.left.Over S₀ := ⟨A.hom⟩
  have : LocallyOfFiniteType (A.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType A.hom)
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  set δ := (principalCartierChowIntersection_existsUnique hD C hC hi t ht
    ⟨(C.toStackOver D).toBase, hz⟩ a).exists.choose with hδdef
  have hδ := (principalCartierChowIntersection_existsUnique hD C hC hi t ht
    ⟨(C.toStackOver D).toBase, hz⟩ a).exists.choose_spec
  have hSRCZ : ∀ (m : ℤ) (v : Stacks.Chow.chowGroup C₀ Z.hom m),
      schemeRationalChow Z m ((1 : ℚ) ⊗ₜ[ℤ] v) =
        (1 : ℚ) ⊗ₜ[ℤ] ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left m).choose.symm
          ((HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom m).symm v)) := by
    intro m v
    rw [schemeRationalChow_eq, ← LinearEquiv.baseChange_symm]
    exact LinearEquiv.baseChange_tmul (R := ℤ) (A := ℚ) _ _ (1 : ℚ) v
  have hSRCA : ∀ (m : ℤ) (v : Stacks.Chow.chowGroup C₀ A.hom m),
      schemeRationalChow A m ((1 : ℚ) ⊗ₜ[ℤ] v) =
        (1 : ℚ) ⊗ₜ[ℤ] ((exists_addEquiv_chowGroup_schemeStack ℂ A.left m).choose.symm
          ((HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv A.hom m).symm v)) := by
    intro m v
    rw [schemeRationalChow_eq, ← LinearEquiv.baseChange_symm]
    exact LinearEquiv.baseChange_tmul (R := ℤ) (A := ℚ) _ _ (1 : ℚ) v
  induction z using TensorProduct.inductionOn with
  | tmul q y =>
    have hbc : tauCeti_chowEquiv A.hom a
          ((tauCeti_chowEquiv A.hom a).symm
            ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g) y)) =
        (Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g)
          (tauCeti_chowEquiv Z.hom (a + 1)
            ((tauCeti_chowEquiv Z.hom (a + 1)).symm y)) := by
      simp
    have hx : LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (a + 1)).choose.toAddMonoidHom.toIntLinearMap
            (schemeRationalChow Z (a + 1) ((1 : ℚ) ⊗ₜ[ℤ] y)) =
        (1 : ℚ) ⊗ₜ[ℤ] ((tauCeti_chowEquiv Z.hom (a + 1)).symm y) := by
      rw [hSRCZ, LinearMap.lTensor_tmul]
      simp
    have hy : LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ A.left a).choose.toAddMonoidHom.toIntLinearMap
            (schemeRationalChow A a
              ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g).toIntLinearMap.baseChange ℚ
                ((1 : ℚ) ⊗ₜ[ℤ] y))) =
        (1 : ℚ) ⊗ₜ[ℤ] ((tauCeti_chowEquiv A.hom a).symm
          ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g) y)) := by
      rw [LinearMap.baseChange_tmul, hSRCA, LinearMap.lTensor_tmul]
      simp
    have hpure : δ (chowProperPushforward ℂ (a + 1) hX hD p hp
          (schemeRationalChow Z (a + 1) ((1 : ℚ) ⊗ₜ[ℤ] y))) =
        chowProperPushforward ℂ a hI hC qS hq (schemeRationalChow A a
          ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g).toIntLinearMap.baseChange ℚ
            ((1 : ℚ) ⊗ₜ[ℤ] y))) :=
      principalCartierChowIntersection_chart (K := ℂ) hD C hC hi t ht
        (C.toStackOver D).toBase hz a δ hδ Z hX p hp hfin τ hτ hI qS hq hcart
        ((tauCeti_chowEquiv Z.hom (a + 1)).symm y)
        ((tauCeti_chowEquiv A.hom a).symm
          ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g) y)) hbc
        (schemeRationalChow Z (a + 1) ((1 : ℚ) ⊗ₜ[ℤ] y))
        (schemeRationalChow A a
          ((Stacks.Chow.gysinChowOfInvertible C₀ Z.hom a L₀(Z.left) g).toIntLinearMap.baseChange ℚ
            ((1 : ℚ) ⊗ₜ[ℤ] y))) hx hy
    have hq : q ⊗ₜ[ℤ] y = q • ((1 : ℚ) ⊗ₜ[ℤ] y) := by
      rw [TensorProduct.smul_tmul']
      simp
    rw [hq]
    simp only [map_smul]
    exact congrArg (q • ·) hpure
  | add x y hx hy => simp [map_add, hx, hy]
end HodgeAtoms.Stack
