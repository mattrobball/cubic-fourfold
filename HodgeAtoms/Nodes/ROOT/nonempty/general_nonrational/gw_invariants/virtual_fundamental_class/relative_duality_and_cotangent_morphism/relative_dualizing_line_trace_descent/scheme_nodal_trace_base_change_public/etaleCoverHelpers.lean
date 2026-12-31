module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Maps between an object in degrees at most zero and one in degree zero are determined on
cohomology in degree zero. -/
theorem derivedHom_ext_homologyZero {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Z : DerivedCategory A} [X.IsLE 0] [Z.IsLE 0] [Z.IsGE 0] {f g : X ⟶ Z}
    (h : (DerivedCategory.homologyFunctor A 0).map f = (DerivedCategory.homologyFunctor A 0).map g) :
    f = g := by
  rw [← cancel_mono (DerivedCategory.isoSingleFunctorHomology Z 0).hom]
  apply DerivedCategory.hom_ext_of_isLE
  rw [Functor.map_comp, Functor.map_comp, h]

/-- A module placed in degree zero has no cohomology in other degrees. -/
theorem singleFunctor_isGE_isLE {X : Scheme.{u}} (M : X.Modules) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0 ∧
      ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsLE 0 :=
  ⟨inferInstance, inferInstance⟩

/-- Two maps with equal images under a functor have equal images under an isomorphic one. -/
theorem functor_map_eq_of_iso {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B} (β : F ≅ G)
    {X Y : A} {f g : X ⟶ Y} (h : F.map f = F.map g) : G.map f = G.map g := by
  rw [← cancel_epi (β.hom.app X), ← β.hom.naturality, ← β.hom.naturality, h]

/-- A family of etale maps from affine schemes that reaches every point is a covering for the flat
topology. -/
theorem etaleCover_mem_fpqcPrecoverage {S : Scheme.{u}} {I : Type u} {R : I → CommRingCat.{u}}
    (q : ∀ i, Spec (R i) ⟶ S) (het : ∀ i, Etale (q i)) (hs : ∀ y : S, ∃ (i : I) (v : Spec (R i)), q i v = y) :
    Presieve.ofArrows (fun i : ULift.{u + 1} I => Spec (R i.down)) (fun i => q i.down) ∈
      Scheme.fpqcPrecoverage S := by
  have hsurj : ∀ y : S, ∃ i : ULift.{u + 1} I, y ∈ Set.range (q i.down).base := fun y => by
    obtain ⟨i, v, hv⟩ := hs y
    exact ⟨ULift.up i, v, hv⟩
  have hqcmem : Presieve.ofArrows (fun i : ULift.{u + 1} I => Spec (R i.down)) (fun i => q i.down) ∈
      Scheme.qcPrecoverage S := by
    rw [Scheme.qcPrecoverage, PreZeroHypercoverFamily.mem_precoverage_iff]
    refine ⟨⟨ULift.{u + 1} I, fun i => Spec (R i.down), fun i => q i.down⟩, ?_, rfl⟩
    refine ⟨fun {U} hU => ?_⟩
    exact IsCompactOpenCovered.of_isOpenMap (fun i => (q i.down).continuous)
      (fun i => Stacks.AlgebraicGeometry.isOpenMap_of_etale (q i.down) (het i.down))
      (fun x _ => hsurj x) U.is_open' hU.isCompact
  exact ⟨hqcmem, (Scheme.ofArrows_mem_precoverage_iff (P := @Flat)).mpr
    ⟨hsurj, fun i => (Etale.iff_flat_and_formallyUnramified.mp (het i.down)).1⟩⟩

end HodgeAtoms
