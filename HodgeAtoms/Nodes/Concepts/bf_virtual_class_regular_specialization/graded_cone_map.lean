module

public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import TauCeti.RingTheory.ReesAlgebra.Extended
import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.deformation_cone_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.scheme_cone_comparison

public section
open scoped AlgebraicGeometry


open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
private theorem regularSpecialization_reesNaturality {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (f : R →+* S) (h : I ≤ J.comap f) :
    let a := extendedReesAlgebra.map f (Ideal.map_le_iff_le_comap.mpr h)
    let v := Spec.map (CommRingCat.ofHom a)
    v ≫ Spec.map (CommRingCat.ofHom (algebraMap R (extendedReesAlgebra I))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (extendedReesAlgebra J))) ≫
        Spec.map (CommRingCat.ofHom f) ∧
    a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J ∧
    (Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom) : Spec (.of J.AssociatedGraded) ⟶ _) ≫ v =
      (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)) : Spec (.of J.AssociatedGraded) ⟶ Spec (.of I.AssociatedGraded)) ≫
        (Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom) : Spec (.of I.AssociatedGraded) ⟶ _) := by
  intro a v
  have hbase_a : ∀ r : R, a (algebraMap R (extendedReesAlgebra I) r) =
      algebraMap S (extendedReesAlgebra J) (f r) := by
    intro r
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((algebraMap R (extendedReesAlgebra I) r : extendedReesAlgebra I) :
          LaurentPolynomial R) =
      ((algebraMap S (extendedReesAlgebra J) (f r) : extendedReesAlgebra J) :
        LaurentPolynomial S)
    ext n
    simp
  have hparam_a : a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((extendedReesAlgebra.param I : extendedReesAlgebra I) : LaurentPolynomial R) =
      ((extendedReesAlgebra.param J : extendedReesAlgebra J) : LaurentPolynomial S)
    rw [extendedReesAlgebra.param_coe, extendedReesAlgebra.param_coe,
      LaurentPolynomial.mapRingHom_T]
  refine ⟨?_, hparam_a, ?_⟩
  · unfold v
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hbase_a))
  · unfold v
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    refine (extendedReesAlgebra.symbol_natural I J f h x (a x) ?_)
    intro n
    change (AddMonoidAlgebra.mapRingHom ℤ f x.val).coeff _ = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]

set_option backward.isDefEq.respectTransparency false in
/-- In top affine charts the canonical cone map is the spectrum of
the associated graded map, without flatness on the ambient morphism. -/
theorem regularSpecialization_gradedConeMap
    {U T U₀ T₀ : Scheme.{0}} [IsAffine T] [IsAffine T₀]
    {i : U ⟶ T} {i₀ : U₀ ⟶ T₀}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i₀]
    {h : U ⟶ U₀} {r : T ⟶ T₀} (sq : IsPullback i h r i₀)
    (s : i.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (s₀ : i₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i₀.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) (hs₀ : IsCanonicalDeformationSpecialFibre i₀ s₀) :
    let J := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let I := i₀.ker.ideal ⟨⊤, isAffineOpen_top T₀⟩
    let D := Scheme.IdealSheafData.deformationSpace i.ker
    let D₀ := Scheme.IdealSheafData.deformationSpace i₀.ker
    let d : Spec (.of (extendedReesAlgebra J)) ⟶ D.left :=
      (Scheme.AffineZariskiSite.relativeGluingData
        (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f ⟨⊤, isAffineOpen_top T⟩
    let d₀ : Spec (.of (extendedReesAlgebra I)) ⟶ D₀.left :=
      (Scheme.AffineZariskiSite.relativeGluingData
        (Scheme.IdealSheafData.extReesStructureMap_coequifibered i₀.ker)).cover.f ⟨⊤, isAffineOpen_top T₀⟩
    ∀ (c : Spec (.of J.AssociatedGraded) ≅ i.normalCone)
      (c₀ : Spec (.of I.AssociatedGraded) ≅ i₀.normalCone)
      (_ : c.hom ≫ s = Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom) ≫ d)
      (_ : c₀.hom ≫ s₀ = Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom) ≫ d₀)
      (hr : I ≤ J.comap r.appTop.hom),
      c.hom ≫ Scheme.Hom.normalConeToPullback sq ≫ CategoryTheory.Limits.pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map r.appTop.hom hr)) ≫ c₀.hom := by
  intro J I D D₀ d d₀ c c₀ hc hc₀ hr
  obtain ⟨hd, hb, hp⟩ := regularSpecialization_reesTop i.ker r
  obtain ⟨-, hb₀, hp₀⟩ := regularSpecialization_reesTop i₀.ker (𝟙 T₀)
  let a := extendedReesAlgebra.map r.appTop.hom (Ideal.map_le_iff_le_comap.mpr hr)
  let v := Spec.map (CommRingCat.ofHom a)
  obtain ⟨hv, ht, hvσ⟩ := regularSpecialization_reesNaturality I J r.appTop.hom hr
  have : IsIso d := hd
  let m := inv d ≫ v ≫ d₀
  have dm : d ≫ m = v ≫ d₀ := IsIso.hom_inv_id_assoc _ _
  have hm : m ≫ D₀.hom = D.hom ≫ AffineSpace.map PUnit.{1} r := by
    apply (cancel_epi d).mp
    rw [← Category.assoc, dm, Category.assoc]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc, hb₀, ← Category.assoc, hv, Category.assoc,
        Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc D.hom,
        ← Category.assoc d, hb]
      exact congrArg (_ ≫ ·) (Scheme.isoSpec_inv_naturality r)
    · rintro ⟨⟩
      rw [AffineSpace.map_id, Category.comp_id] at hp₀
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hp₀, hp]
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a))
        (extendedReesAlgebra.param I)).symm.trans
          (congrArg (fun z => (Scheme.ΓSpecIso (.of (extendedReesAlgebra J))).inv z) ht)
  have e := normalConeToPullback_comp_specialFibre sq m hm s₀ hs₀ s hs
  have ps := isPullback_of_isCanonicalDeformationSpecialFibre i₀ hs₀
  have : Mono s₀ := by
    constructor
    intro X f g w
    apply ps.hom_ext w
    have ov : s₀ ≫ D₀.hom ≫ (𝔸(PUnit.{1}; T₀) ↘ T₀) = i₀.normalConeToBase ≫ i₀ := by
      rw [← Category.assoc, ps.w, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rw [← ov, ← Category.assoc, w, Category.assoc]
  apply (cancel_mono s₀).mp
  rw [Category.assoc, e, ← Category.assoc, hc, Category.assoc, dm, ← Category.assoc,
    hvσ, Category.assoc, Category.assoc, hc₀]
end HodgeAtoms.Stack
