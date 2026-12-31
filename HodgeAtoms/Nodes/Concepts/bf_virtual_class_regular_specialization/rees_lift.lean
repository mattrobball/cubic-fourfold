module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_top
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_top
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- Under a smooth change of affine coordinates the pulled back Rees
chart has the prescribed parameter and carries the graded map into the
chosen normal cone by the special fibre inclusion. -/
theorem regularSpecialization_reesLift {U T B : Scheme.{0}} [IsAffine T] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (b : T ⟶ B)
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    {R : Type} [CommRing R] (f : Γ(T, ⊤) →+* R)
    (sm : Smooth (Spec.map (CommRingCat.ofHom f))) (J : Ideal R) :
    let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let D := Scheme.IdealSheafData.deformationSpace i.ker
    let H := extendedReesAlgebra J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
    ∀ (e : I.map f = J) (h : I ≤ J.comap f),
      let a := extendedReesAlgebra.map f e.le
      IsPullback (Spec.map (CommRingCat.ofHom a)) π
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (extendedReesAlgebra I))))
        (Spec.map (CommRingCat.ofHom f)) →
      a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J →
      ∃ (q : Spec (.of H) ⟶ D.left)
        (l : Spec (.of J.AssociatedGraded) ⟶ (Over.mk i.normalConeToBase).left),
        Smooth q ∧
        q ≫ D.hom ≫ (𝔸(PUnit.{1}; T) ↘ T) = π ≫ Spec.map (CommRingCat.ofHom f) ≫ T.isoSpec.inv ∧
        (q ≫ D.hom ≫ AffineSpace.map PUnit.{1} b).appTop (AffineSpace.coord B PUnit.unit) =
          (Scheme.ΓSpecIso (.of H)).inv (extendedReesAlgebra.param J) ∧
        l ≫ s = σ ≫ q ∧
        l ≫ normalConeAmbientComparison i =
          Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)) ≫ G.cover.f W := by
  intro W I G D H π σ e h a sq ht
  let E := Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
  let d : Spec (.of (extendedReesAlgebra I)) ⟶ D.left := E.cover.f W
  obtain ⟨hd, hb, hp⟩ := regularSpecialization_reesTop i.ker b
  obtain ⟨c, hc, hcs⟩ := regularSpecialization_gradedTop i s hs
  let v := Spec.map (CommRingCat.ofHom a)
  let u : Spec (.of J.AssociatedGraded) ⟶ Spec (.of I.AssociatedGraded) := Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
  have : Smooth v := MorphismProperty.of_isPullback (P := @Smooth) sq.flip sm
  have : IsIso d := hd
  refine ⟨v ≫ d, u ≫ c.hom, by infer_instance, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hb, ← Category.assoc, sq.w, Category.assoc]
  · rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hp]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a))
      (extendedReesAlgebra.param I)).symm.trans
        (congrArg (fun x => (Scheme.ΓSpecIso (.of H)).inv x) ht)
  · rw [Category.assoc, hcs, ← Category.assoc, ← Category.assoc]
    apply congrArg (fun m => m ≫ d)
    unfold u σ v
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    refine (extendedReesAlgebra.symbol_natural I J f h x (a x) ?_).symm
    intro n
    change (AddMonoidAlgebra.mapRingHom ℤ f x.val).coeff _ = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
  · rw [Category.assoc, hc]

end HodgeAtoms.Stack
