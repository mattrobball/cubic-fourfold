module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Other.AlgebraicGeometry.ComplexPoint.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The complex points of `A` over `y` are counted by the `κ(y)`-algebra homomorphisms from the
coordinate ring of the residue-field fiber of the restriction of `g` to `V`: if they number `e`,
then along the field embedding `ι` induced by `y`, the `κ(y)`-algebra homomorphisms to `ℂ` also
number `e`, and the complex points of `A` over `y` biject with them. -/
@[blueprint "finite_flat_case_point_count_algHom"]
theorem card_complexPoints_over_eq_card_algHom
    (A B : Over (Spec (CommRingCat.of ℂ))) (g : A ⟶ B) (y : ComplexPoint B)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (hfinite : IsFinite (g.left ∣_ V))
    (e : ℕ) (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e) :
    let f := g.left ∣_ V
    let y' : (↑V : Scheme) := ⟨y.underlying, hyV⟩
    let h := f.fiberToSpecResidueField y'
    let κ := (↑V : Scheme).residueField y'
    let R := Γ(f.fiber y', ⊤)
    let ι : κ →+* ℂ := (inv (V.ι.residueFieldMap y') ≫
      @Scheme.descResidueField ℂ _ B.left (y.left (IsLocalRing.closedPoint ℂ))
        (Scheme.stalkClosedPointTo y.left) (Scheme.isLocalHom_stalkClosedPointTo' (R := ℂ) y.left)).hom
    Nat.card (@AlgHom _ R ℂ _ _ _
        ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.toAlgebra ι.toAlgebra) = e ∧
    Nonempty ({x : ComplexPoint A // Point.map g x = y} ≃
      @AlgHom _ R ℂ _ _ _
        ((Scheme.ΓSpecIso κ).inv ≫ h.appTop).hom.toAlgebra ι.toAlgebra) := by
  intro f y' h κ R ι
  have : IsFinite f := hfinite
  have haff : IsAffine (f.fiber y') := by
    show IsAffine (CategoryTheory.Limits.pullback f ((↑V : Scheme).fromSpecResidueField y'))
    infer_instance
  let i := Spec.map (CommRingCat.ofHom ι)
  let k := (↑V : Scheme).fromSpecResidueField y' ≫ V.ι
  have hy : i ≫ k = y.left := by
    let d : B.left.residueField (V.ι y') ⟶ CommRingCat.of ℂ :=
      @Scheme.descResidueField ℂ _ B.left (y.left (IsLocalRing.closedPoint ℂ))
        (Scheme.stalkClosedPointTo y.left) (Scheme.isLocalHom_stalkClosedPointTo' (R := ℂ) y.left)
    change Spec.map (inv (V.ι.residueFieldMap y') ≫ d) ≫
      (↑V : Scheme).fromSpecResidueField y' ≫ V.ι = y.left
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id_assoc]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ℂ B.left y.left
  -- The two pullbacks exhibit the residue-field fiber as a pullback over B.
  let p : f.fiber y' ⟶ A.left := f.fiberι y' ≫ (g.left ⁻¹ᵁ V).ι
  have H : IsPullback p h g.left k :=
    (IsPullback.of_hasPullback f ((↑V : Scheme).fromSpecResidueField y')).paste_horiz
      (isPullback_morphismRestrict g.left V).flip
  let P := {x : ComplexPoint A // Point.map g x = y}
  let Z := {z : Spec ↧ℂ ⟶ f.fiber y' // z ≫ h = i}
  have hx (x : P) : x.val.left ≫ g.left = i ≫ k :=
    (congrArg (fun z : ComplexPoint B => z.left) x.property).trans hy.symm
  have hz (z : Z) : (z.val ≫ p) ≫ g.left = y.left := by
    rw [Category.assoc, H.w, ← Category.assoc, z.property, hy]
  let E : P ≃ Z := {
    toFun x := ⟨H.lift x.val.left i (hx x), H.lift_snd _ _ _⟩
    invFun z := ⟨Over.homMk (z.val ≫ p) (by
      rw [← Over.w g, ← Category.assoc, hz, Over.w y]), Over.OverMorphism.ext (hz z)⟩
    left_inv x := Subtype.ext (Over.OverMorphism.ext (H.lift_fst _ _ _))
    right_inv z := Subtype.ext (H.hom_ext (H.lift_fst _ _ _)
      ((H.lift_snd _ _ _).trans z.property.symm)) }
  -- On an affine fiber, factoring over i is exactly the algebra-map condition.
  let b : κ ⟶ R := (Scheme.ΓSpecIso κ).inv ≫ h.appTop
  let a := (f.fiber y').isoSpec
  have hab : a.hom ≫ Spec.map b = h := by
    dsimp only [b, a]
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, ← Scheme.isoSpec_Spec_inv,
      Iso.hom_inv_id, Category.comp_id]
  let : Algebra κ R := b.hom.toAlgebra
  let : Algebra κ ℂ := ι.toAlgebra
  let D : Z ≃ (R →ₐ[κ] ℂ) := {
    toFun z := {
      toRingHom := (Spec.homEquiv (z.val ≫ a.hom)).hom
      commutes' c := by
        have hr : b ≫ Spec.preimage (z.val ≫ a.hom) = CommRingCat.ofHom ι := by
          apply Spec.map_inj.mp
          rw [Spec.map_comp, Spec.map_preimage, Category.assoc, hab]
          exact z.property
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) c }
    invFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ a.inv, by
      rw [Category.assoc, ← hab, Iso.inv_hom_id_assoc, ← Spec.map_comp]
      apply congrArg Spec.map
      ext c
      exact φ.commutes c⟩
    left_inv z := by
      apply Subtype.ext
      change Spec.map (Spec.preimage (z.val ≫ a.hom)) ≫ a.inv = z.val
      rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    right_inv φ := by
      ext c
      simp [Spec.homEquiv_apply] }
  exact ⟨(Nat.card_congr (E.trans D)).symm.trans hcard, ⟨E.trans D⟩⟩

end HodgeAtoms
