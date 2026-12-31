module

public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.field_arc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.rees_coordinates
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A field-valued point on an affine centre deforms along an integral scheme
over that point with nontrivial parameter and a section at parameter zero. -/
theorem exists_rees_arc {U T : Scheme.{u}} [IsAffine T] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] {k : Type u} [Field k]
    (y : Spec (CommRingCat.of k) ⟶ U) :
    let d := Scheme.IdealSheafData.deformationSpace i.ker
    ∃ (P : Scheme.{u}) (_ : IsIntegral P) (p : P ⟶ Spec (CommRingCat.of k))
      (t : Spec (CommRingCat.of k) ⟶ P) (g : P ⟶ d.left),
      t ≫ p = 𝟙 _ ∧ g ≫ d.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) = p ≫ y ≫ i ∧
      (g ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit) ≠ 0 ∧
      (t ≫ g ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit) = 0 := by
  intro d
  let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
  let J := i.ker.ideal ⟨W.1, W.2⟩
  let K := CommRingCat.of k
  let φ := (y ≫ i).appTop ≫ (Scheme.ΓSpecIso K).hom
  have hφ : J ≤ RingHom.ker φ.hom := by
    intro x hx
    rw [show J = RingHom.ker i.appTop.hom from Scheme.Hom.ker_apply i ⟨⊤, isAffineOpen_top T⟩] at hx
    change i.appTop x = 0 at hx
    change (Scheme.ΓSpecIso K).hom ((y ≫ i).appTop x) = 0
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx, map_zero, map_zero]
  obtain ⟨A, hA, hdom, ι, g, e, hg, hn, he, -, hz⟩ :=
    extendedReesAlgebra.exists_field_arc J (k := k) φ.hom hφ
  let c : Spec (CommRingCat.of (extendedReesAlgebra J)) ⟶ d.left :=
      (Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f W
  obtain ⟨-, hb, ht⟩ := rees_top_coordinates i.ker
  let f := Spec.map (CommRingCat.ofHom g)
  let p := Spec.map (CommRingCat.ofHom ι)
  let t := Spec.map (CommRingCat.ofHom e)
  refine ⟨Spec (CommRingCat.of A), inferInstance, p, t, f ≫ c, ?_, ?_, ?_, ?_⟩
  · have h : CommRingCat.ofHom ι ≫ CommRingCat.ofHom e = 𝟙 K :=
      CommRingCat.hom_ext (RingHom.ext he)
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h).trans (Spec.map_id _))
  · apply ext_of_isAffine
    erw [Category.assoc, Scheme.Hom.comp_appTop, hb, Scheme.Hom.comp_appTop p]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change f.appTop ((Scheme.ΓSpecIso _).inv
      (algebraMap Γ(T, W.1) (extendedReesAlgebra J) x)) = p.appTop ((y ≫ i).appTop x)
    dsimp only [f]
    erw [Stacks.Hilbert.Chart.SpecMap_appTop_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv (g (algebraMap Γ(T, W.1) (extendedReesAlgebra J) x)) = _
    erw [hg]
    have h := Stacks.Hilbert.Chart.SpecMap_appTop_apply (CommRingCat.ofHom ι) (φ x)
    refine h.symm.trans ?_
    exact congrArg p.appTop (ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).hom_inv_id
      ((y ≫ i).appTop x))
  · erw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht]
    change (Spec.map (CommRingCat.ofHom g)).appTop _ ≠ 0
    erw [Stacks.Hilbert.Chart.SpecMap_appTop_apply]
    exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv).1).mpr hn
  · erw [Category.assoc f, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht]
    dsimp only [f, t]
    erw [Stacks.Hilbert.Chart.SpecMap_appTop_apply, Stacks.Hilbert.Chart.SpecMap_appTop_apply]
    change (Scheme.ΓSpecIso K).inv (e (g _)) = 0
    erw [hz, map_zero]

end HodgeAtoms.Stack
