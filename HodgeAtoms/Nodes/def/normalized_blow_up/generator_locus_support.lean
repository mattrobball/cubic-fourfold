module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexRestrictDiagonal

/-!
# The generator loci of a normalized blow-up and the support of the ideal
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Where a function `m` of the ideal generates the pulled back ideal, the pullback of `m` is
invertible exactly away from the support of the ideal. -/
theorem mem_basicOpen_iff_notMem_support {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X)
    (U : X.affineOpens) {m : Γ(X, U.1)} (hm : m ∈ I.ideal U) {x : X'}
    (hx : x ∈ generatorLocus I f U m) : f x ∈ X.basicOpen m ↔ f x ∉ I.support := by
  obtain ⟨hxU, hdvd⟩ := (mem_generatorLocus_iff I f U m x).mp hx
  have hunit : ∀ n : Γ(X, U.1), f x ∈ X.basicOpen n ↔
      IsUnit (X'.presheaf.germ (f ⁻¹ᵁ U.1) x hxU (f.app U.1 n)) := fun n => by
    rw [← X'.mem_basicOpen _ x hxU, ← f.preimage_basicOpen]
    exact Iff.rfl
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (show f x ∈ U.1 from hxU),
    X.mem_zeroLocus_iff]
  refine ⟨fun h h1 => h1 m hm h, fun h => ?_⟩
  push Not at h
  obtain ⟨n, hn, hnx⟩ := h
  rw [hunit] at hnx ⊢
  exact isUnit_of_dvd_unit (hdvd n hn) hnx

/-- If the functions of a set generate the ideal of a normalized blow-up on a scheme isomorphic to
an affine open of the base, then every point of the blow-up over this open lies in the locus where
one of these functions generates the pulled back ideal. -/
theorem IsNormalizedBlowUp.exists_mem_generatorLocus_of_isOpenImmersion {X X' V : Scheme.{u}}
    [IsIntegral X] {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f)
    (U : X.affineOpens) (i : V ⟶ X) [IsOpenImmersion i] (hi : i ''ᵁ ⊤ = U.1)
    (hU : ⊤ ≤ i ⁻¹ᵁ U.1) (S : Set Γ(V, ⊤))
    (hS : (I.ideal U).map (i.appLE U.1 ⊤ hU).hom = Ideal.span S) (x : X') (hx : x ∈ f ⁻¹ᵁ U.1) :
    ∃ m ∈ I.ideal U, i.appLE U.1 ⊤ hU m ∈ S ∧ x ∈ generatorLocus I f U m := by
  have iso₁ : IsIso (i.appLE U.1 ⊤ hU) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq i hi hU
  have hbij : Function.Bijective (i.appLE U.1 ⊤ hU).hom := ConcreteCategory.bijective_of_isIso _
  have hspan : Ideal.span ((i.appLE U.1 ⊤ hU).hom ⁻¹' S) = I.ideal U := by
    rw [← Ideal.comap_map_of_bijective (I := I.ideal U) (i.appLE U.1 ⊤ hU).hom hbij, hS,
      ← Ideal.comap_map_of_bijective (I := Ideal.span ((i.appLE U.1 ⊤ hU).hom ⁻¹' S))
        (i.appLE U.1 ⊤ hU).hom hbij, Ideal.map_span, Set.image_preimage_eq S hbij.2]
  obtain ⟨m, hm, hxm⟩ := hf.exists_mem_generatorLocus U hspan x hx
  exact ⟨m, hspan ▸ Ideal.subset_span hm, hm, hxm⟩

end HodgeAtoms
