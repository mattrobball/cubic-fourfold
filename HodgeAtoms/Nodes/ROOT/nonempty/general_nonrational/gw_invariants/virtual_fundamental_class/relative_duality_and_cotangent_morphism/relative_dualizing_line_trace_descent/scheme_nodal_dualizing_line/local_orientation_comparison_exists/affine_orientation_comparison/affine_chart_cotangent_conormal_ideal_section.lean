module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

/-- Kernel elements yield sections of the ambient ideal on the affine chart. -/
@[blueprint "affine_chart_cotangent_conormal_ideal_section"]
theorem HodgeAtoms.affineChartCotangentConormalIdealSection
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    ∀ x : A.ker, eA.symm x.1 ∈ i.ker.sections U := by
  intro U eA x
  let V : P.affineOpens := ⟨U, (isAffineOpen_top _).image_of_isOpenImmersion a⟩
  change eA.symm x.1 ∈ i.ker.sections V.1
  rw [Scheme.IdealSheafData.sections_eq_ideal]
  have hpb := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    i (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) v a hA.flip ⟨⊤, isAffineOpen_top _⟩
  have hSpecKer :
      (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
        A.ker.comap (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom.hom := by
    rw [Scheme.Hom.ker_apply]
    ext r
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    have hnat : (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))).app ⊤ =
        (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).hom ≫
          CommRingCat.ofHom (algebraMap A.Ring B) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
      change (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))).appTop = _
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A.Ring B))
    change ((Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))).app ⊤).hom r = 0 ↔ _
    rw [hnat]
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1
  have hmem : (Scheme.ΓSpecIso (CommRingCat.of A.Ring)).inv x.1 ∈
      (i.ker.ideal V).comap (a.appIso ⊤).inv.hom := by
    rw [← hpb, hSpecKer]
    simp [Ideal.mem_comap]
  exact hmem

end
