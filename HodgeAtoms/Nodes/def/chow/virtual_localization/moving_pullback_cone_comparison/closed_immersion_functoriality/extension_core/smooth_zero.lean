module
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.unit_derivative
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_principal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.principal_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.principal_ideal
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_smoothZero
    (A : CommRingCat.{0}) {V : Scheme.{0}} (eV : V ≅ Spec A)
    {Q : Scheme.{0}} [IsAffine Q] (s : Q ⟶ V) [Smooth s]
    {L : Type} [Field L] (z : Spec (.of L) ⟶ Q) (a : Γ(Q, ⊤))
    (ha : z.appTop a = 0) :
    letI : Q.Over (Spec A) := ⟨s ≫ eV.hom⟩
    letI : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
    letI := z.appTop.hom.toAlgebra
    letI : Algebra A Γ(Spec (.of L), ⊤) :=
      (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
    ∀ D : Derivation A Γ(Q, ⊤) Γ(Spec (.of L), ⊤), D a ≠ 0 →
    let J := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})
    ∃ (W : Scheme.{0}) (w : W ⟶ J.subscheme), IsOpenImmersion w ∧
      z (IsLocalRing.closedPoint L) ∈ Set.range (w ≫ J.subschemeι) ∧
      Smooth (w ≫ J.subschemeι ≫ s) := by
  let : Q.Over (Spec A) := ⟨s ≫ eV.hom⟩
  let : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  let := z.appTop.hom.toAlgebra
  let : Algebra A Γ(Spec (.of L), ⊤) :=
    (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
  intro D hd J
  have hq : Smooth (Q ↘ Spec A) := inferInstanceAs (Smooth (s ≫ eV.hom))
  have hA : Algebra.Smooth A Γ(Q, ⊤) :=
    RingHom.smooth_algebraMap.mp
      (TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app A (isAffineOpen_top Q))
  have htl : IsScalarTower A Γ(Q, ⊤) Γ(Spec (.of L), ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨δ,hδ⟩ := coneSpecialization_detectDerivative a D hd
  let U := Q.basicOpen (δ a)
  have hU : IsAffine U := (isAffineOpen_top Q).basicOpen (δ a)
  let i := U.ι
  let := i.appTop.hom.toAlgebra
  let := (i.appTop.hom.comp (algebraMap A Γ(Q, ⊤))).toAlgebra
  have ht : IsScalarTower A Γ(Q, ⊤) Γ(U, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have hu : IsLocalization.Away (δ a) Γ(U, ⊤) :=
    HodgeAtoms.isLocalization_away_appTop i (δ a) U.ι_image_top
  have hsm : Algebra.Smooth Γ(Q, ⊤) Γ(U, ⊤) := Algebra.Smooth.of_isLocalization_Away (δ a)
  have hsm' : Algebra.Smooth A Γ(U, ⊤) := Algebra.Smooth.comp A Γ(Q, ⊤) Γ(U, ⊤)
  have hm : algebraMap A Γ(U, ⊤) =
      ((Scheme.ΓSpecIso A).inv ≫ ((i ≫ s) ≫ eV.hom).appTop).hom := by
    change i.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom = _
    rw [Scheme.baseRingToStructurePresheaf_app_top, Category.assoc, Scheme.Hom.comp_appTop i,
      ← Category.assoc]
    rw [CommRingCat.hom_comp]
    congr 1
    ext x
    exact Scheme.Modules.baseRingToGlobalSections_apply A Q x
  have hcut : Smooth ((J.comap i).subschemeι ≫ i ≫ s) := by
    unfold J
    rw [HodgeAtoms.comap_ofIdealTop_span]
    exact coneSpecialization_smoothPrincipal A eV (i ≫ s) (i.appTop a) hm
      (coneSpecialization_localizedDerivative a δ Γ(U, ⊤))
  let w := (J.comap i).subschemeMap J i (J.le_map_comap i)
  have sq := J.isPullback_comap_subschemeι i
  have hw : IsOpenImmersion w := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsOpenImmersion) sq (inferInstanceAs (IsOpenImmersion i))
  refine ⟨_,w,hw,?_,?_⟩
  · have hker : J.subschemeι.ker ≤ z.ker := by
      rw [J.ker_subschemeι, Scheme.IdealSheafData.ofIdealTop_le_ker_iff,
        Ideal.span_singleton_le_iff_mem]
      exact ha
    let l := AlgebraicGeometry.IsClosedImmersion.lift J.subschemeι z hker
    let t := IsLocalRing.closedPoint L
    have hmem : z t ∈ U := by
      have hv : IsUnit (z.appTop (δ a)) := by
        let e := Scheme.ΓSpecIso (.of L)
        have he : e.hom (z.appTop (δ a)) ≠ 0 :=
          (map_ne_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1).mpr hδ
        have he' := (isUnit_iff_ne_zero.mpr he).map e.inv.hom
        change IsUnit ((e.hom ≫ e.inv) _) at he'
        rw [Iso.hom_inv_id] at he'
        exact he'
      change t ∈ z ⁻¹ᵁ Q.basicOpen (δ a)
      rw [Scheme.Hom.preimage_basicOpen]
      change t ∈ (Spec (.of L)).basicOpen (z.appTop (δ a))
      rw [Scheme.basicOpen_of_isUnit _ hv]
      exact trivial
    have hl : J.subschemeι (l t) = z t := by
      rw [← Scheme.Hom.comp_apply, AlgebraicGeometry.IsClosedImmersion.lift_fac]
    obtain ⟨p,_,hp⟩ := Scheme.exists_preimage_of_isPullback sq ⟨z t,hmem⟩ (l t) hl.symm
    exact ⟨p, by rw [Scheme.Hom.comp_apply, hp, hl]⟩
  · rw [← Category.assoc, ← sq.w, Category.assoc]
    exact hcut

end HodgeAtoms.Stack
