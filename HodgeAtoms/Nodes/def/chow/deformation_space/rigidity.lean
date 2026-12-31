module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import TauCeti.RingTheory.ReesAlgebra.Extended
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.extended_rees_parameter_rigidity

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite Ideal.extendedReesAlgebra
open scoped TensorProduct
variable {X : Scheme.{u}}

/-- Two ring maps from the extended Rees algebra are equal if they agree on the base ring and on the
parameter and the image of the parameter is regular. -/
theorem extendedRees_ringHom_ext {R D : Type u} [CommRing R] [CommRing D] (I : Ideal R)
    (p q : ↥I.extendedReesAlgebra →+* D)
    (h : ∀ r, p (algebraMap R _ r) = q (algebraMap R _ r)) (ht : p (tInv I) = q (tInv I))
    (hreg : IsSMulRegular D (p (tInv I))) : p = q := by
  let : Algebra R D := (p.comp (algebraMap R ↥I.extendedReesAlgebra)).toAlgebra
  let p' : ↥I.extendedReesAlgebra →ₐ[R] D := { p with commutes' := fun r => rfl }
  let q' : ↥I.extendedReesAlgebra →ₐ[R] D := { q with commutes' := fun r => (h r).symm }
  let l := (Algebra.TensorProduct.lid R ↥I.extendedReesAlgebra).toAlgHom
  have hl : l (1 ⊗ₜ tInv I) = tInv I := by
    change Algebra.TensorProduct.lid R ↥I.extendedReesAlgebra (1 ⊗ₜ tInv I) = _
    simp
  have k := extendedRees_parameterRigidity I (p'.comp l) (q'.comp l)
    (by rw [AlgHom.comp_apply, AlgHom.comp_apply, hl]; exact ht)
    (by rw [AlgHom.comp_apply, hl]; exact hreg)
  ext x
  have hx : l (1 ⊗ₜ x) = x := by
    change Algebra.TensorProduct.lid R ↥I.extendedReesAlgebra (1 ⊗ₜ x) = _
    simp
  have := DFunLike.congr_fun k (1 ⊗ₜ x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hx] at this
  exact this

/-- Two morphisms to the spectrum of the extended Rees algebra are equal if they agree over the base
and on the parameter and the pullback of the parameter is regular. -/
theorem spec_extendedRees_hom_ext {R : CommRingCat.{u}} (I : Ideal R) {T : Scheme.{u}}
    (k l : T ⟶ Spec (CommRingCat.of ↥I.extendedReesAlgebra))
    (h : k ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥I.extendedReesAlgebra)) =
      l ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥I.extendedReesAlgebra)))
    (ht : k.appTop ((Scheme.ΓSpecIso (CommRingCat.of ↥I.extendedReesAlgebra)).inv (tInv I)) =
      l.appTop ((Scheme.ΓSpecIso (CommRingCat.of ↥I.extendedReesAlgebra)).inv (tInv I)))
    (hreg : IsSMulRegular Γ(T, ⊤)
      (k.appTop ((Scheme.ΓSpecIso (CommRingCat.of ↥I.extendedReesAlgebra)).inv (tInv I)))) :
    k = l := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ↥I.extendedReesAlgebra)).inv]
  apply CommRingCat.hom_ext
  refine extendedRees_ringHom_ext I _ _ (fun r => ?_) ht hreg
  have h1 := congrArg (fun f => (Scheme.ΓSpecIso R).inv ≫ f.appTop) h
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h1
  simp only [Category.assoc] at h1
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) r

/-- Pullback of a global section along two factorizations of one morphism. -/
theorem appTop_comp_congr {T' T C D A : Scheme.{u}} (j : T' ⟶ T) (n : T' ⟶ C) (c : C ⟶ D)
    (m : T ⟶ D) (q : D ⟶ A) (hn : n ≫ c = j ≫ m) (s : Γ(A, ⊤)) :
    n.appTop ((c ≫ q).appTop s) = j.appTop ((m ≫ q).appTop s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, ← Category.assoc, hn, Category.assoc]

/-- Pullback of a global section along a threefold composite. -/
theorem appTop_comp_assoc {T C D A : Scheme.{u}} (j : T ⟶ C) (c : C ⟶ D) (q : D ⟶ A)
    (s : Γ(A, ⊤)) : ((j ≫ c) ≫ q).appTop s = j.appTop ((c ≫ q).appTop s) := by
  rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Two morphisms to the deformation space over the affine line are equal if the pullback of the
parameter has regular germs. -/
theorem Scheme.IdealSheafData.deformationSpace_hom_ext (I : X.IdealSheafData) {T : Scheme.{u}}
    (g h : T ⟶ (Scheme.IdealSheafData.deformationSpace I).left)
    (e : g ≫ (Scheme.IdealSheafData.deformationSpace I).hom =
      h ≫ (Scheme.IdealSheafData.deformationSpace I).hom)
    (hreg : ∀ x : T, IsSMulRegular (T.presheaf.stalk x) (T.presheaf.germ ⊤ x trivial
      ((g ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
        (AffineSpace.coord X PUnit.unit)))) :
    g = h := by
  let D := Scheme.IdealSheafData.deformationSpace I
  let b : D.left ⟶ X := D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  have eb : g ≫ b = h ≫ b := by
    rw [← Category.assoc, ← Category.assoc, e]
  have hcov : TopologicalSpace.IsOpenCover (fun U : X.affineOpens => (g ≫ b) ⁻¹ᵁ U.1) := by
    rw [TopologicalSpace.IsOpenCover, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  refine Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover _ hcov) _ _ fun U => ?_
  change ((g ≫ b) ⁻¹ᵁ U.1).ι ≫ g = ((g ≫ b) ⁻¹ᵁ U.1).ι ≫ h
  let j := ((g ≫ b) ⁻¹ᵁ U.1).ι
  obtain ⟨c, hc, hct⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart I U
  let v : ↑((g ≫ b) ⁻¹ᵁ U.1) ⟶ Spec Γ(X, U.1) := ((g ≫ b) ∣_ U.1) ≫ U.2.isoSpec.hom
  have hv : v ≫ U.2.fromSpec = j ≫ g ≫ b := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((g ≫ b) ∣_ U.1) ≫ ·)
      (Iso.hom_inv_id_assoc (IsAffineOpen.isoSpec U.2) U.1.ι)).trans ?_
    exact morphismRestrict_ι (g ≫ b) U.1
  have hv' : v ≫ U.2.fromSpec = j ≫ h ≫ b := hv.trans (congrArg (j ≫ ·) eb)
  let k := hc.lift (j ≫ g) v (by rw [Category.assoc]; exact hv.symm)
  let l := hc.lift (j ≫ h) v (by rw [Category.assoc]; exact hv'.symm)
  have hk : k ≫ c = j ≫ g := hc.lift_fst _ _ _
  have hl : l ≫ c = j ≫ h := hc.lift_fst _ _ _
  have par : ∀ (m : T ⟶ D.left) (n : _ ⟶ _), n ≫ c = j ≫ m →
      n.appTop ((Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv
        (tInv (I.ideal U))) = j.appTop ((m ≫ D.hom).appTop (AffineSpace.coord X PUnit.unit)) := by
    intro m n hn
    rw [← hct PUnit.unit]
    exact appTop_comp_congr j n c m D.hom hn _
  have hkl : k = l := by
    apply spec_extendedRees_hom_ext (R := Γ(X, U.1)) (I.ideal U)
    · exact (hc.lift_snd _ _ _).trans (hc.lift_snd _ _ _).symm
    · rw [par g k hk, par h l hl, e]
    · rw [par g k hk]
      exact isSMulRegular_of_germ _ (isSMulRegular_germ_of_flat j _ hreg)
  exact hk.symm.trans ((congrArg (· ≫ c) hkl).trans hl)

end HodgeAtoms
