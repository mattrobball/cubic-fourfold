module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_top
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_top
import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_rigid

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- An ideal-compatible map induces the unique lift over the given base
and parameter, restricting to its graded map on the zero fibre. -/
theorem regularSpecialization_firstRees {T B X : Scheme.{0}} [IsAffine T] [IsAffine X]
    (K : T.IdealSheafData) (b : T ⟶ B) (u : X ⟶ T) (J : Ideal Γ(X, ⊤)) :
    let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let I := K.ideal ⟨⊤, isAffineOpen_top T⟩
    ∀ (h : I ≤ J.comap u.appTop.hom),
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered K)
    let D := Scheme.IdealSheafData.deformationSpace K
    let d : Spec (.of (extendedReesAlgebra I)) ⟶ D.left := E.cover.f W
    let H := extendedReesAlgebra J
    let q := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) H)) ≫ X.isoSpec.inv
    let σ := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
    let σI := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom)
    let gr : Spec (.of J.AssociatedGraded) ⟶ Spec (.of I.AssociatedGraded) := Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map u.appTop.hom h))
    let β := D.hom ≫ (𝔸(PUnit.{1}; T) ↘ T)
    let t := D.hom ≫ AffineSpace.map PUnit.{1} b
    let z := (Scheme.ΓSpecIso (.of H)).inv (extendedReesAlgebra.param J)
    ∃ l : Spec (.of H) ⟶ D.left, l ≫ β = q ≫ u ∧
      (l ≫ t).appTop (AffineSpace.coord B PUnit.unit) = z ∧
      σ ≫ l = gr ≫ σI ≫ d ∧
      ∀ m : Spec (.of H) ⟶ D.left, m ≫ β = q ≫ u →
        (m ≫ t).appTop (AffineSpace.coord B PUnit.unit) = z → m = l := by
  intro W I h E D d H q σ σI gr β t z
  let f := u.appTop.hom
  let a := extendedReesAlgebra.map f (Ideal.map_le_iff_le_comap.mpr h)
  have hbase_a : ∀ r : Γ(T, ⊤), a (algebraMap Γ(T, ⊤) (extendedReesAlgebra I) r) =
      algebraMap Γ(X, ⊤) (extendedReesAlgebra J) (f r) := by
    intro r
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((algebraMap Γ(T, ⊤) (extendedReesAlgebra I) r : extendedReesAlgebra I) :
          LaurentPolynomial Γ(T, ⊤)) =
      ((algebraMap Γ(X, ⊤) (extendedReesAlgebra J) (f r) : extendedReesAlgebra J) :
        LaurentPolynomial Γ(X, ⊤))
    ext n
    simp
  have hparam_a : a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((extendedReesAlgebra.param I : extendedReesAlgebra I) : LaurentPolynomial Γ(T, ⊤)) =
      ((extendedReesAlgebra.param J : extendedReesAlgebra J) : LaurentPolynomial Γ(X, ⊤))
    rw [extendedReesAlgebra.param_coe, extendedReesAlgebra.param_coe,
      LaurentPolynomial.mapRingHom_T]
  obtain ⟨hd, hb, hp⟩ := regularSpecialization_reesTop K b
  let v := Spec.map (CommRingCat.ofHom a)
  have : IsIso d := hd
  have hv : v ≫ d ≫ β = q ≫ u := by
    unfold β q
    rw [hb, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun x => Spec.map x ≫ T.isoSpec.inv)
      (CommRingCat.hom_ext (RingHom.ext hbase_a))
  have ht : v.appTop ((Scheme.ΓSpecIso (.of (extendedReesAlgebra I))).inv
      (extendedReesAlgebra.param I)) = z := by
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a))
      (extendedReesAlgebra.param I)).symm.trans
        (congrArg (fun x => (Scheme.ΓSpecIso (.of H)).inv x) hparam_a)
  refine ⟨v ≫ d, by rw [Category.assoc, hv], ?_, ?_, ?_⟩
  · unfold t
    rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hp]
    exact ht
  · rw [← Category.assoc, ← Category.assoc]
    apply congrArg (fun m => m ≫ d)
    unfold σ σI v gr
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    refine extendedReesAlgebra.symbol_natural I J f h x (a x) ?_
    intro n
    change (AddMonoidAlgebra.mapRingHom ℤ f x.val).coeff _ = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
  · intro m hm hm'
    suffices m ≫ inv d = v by rw [← this, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply regularSpecialization_firstRigid I J _ _ _ _ ht
    · rw [← cancel_mono T.isoSpec.inv, Category.assoc, Category.assoc, Category.assoc, ← hb]
      change m ≫ inv d ≫ d ≫ β = v ≫ d ≫ β
      rw [IsIso.inv_hom_id_assoc, hm, hv]
    · rw [← hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
        IsIso.inv_hom_id_assoc]
      exact hm'
end HodgeAtoms.Stack
