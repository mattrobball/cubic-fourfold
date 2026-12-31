module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentOrder
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Base
public import StacksFrontier.AlgebraicGeometry.Curves.JacobianCriterionPlane
public import StacksFrontier.AlgebraicGeometry.Curves.Models.ComponentRationalIntersectionPoint
public import StacksFrontier.AlgebraicGeometry.Curves.NodeQuadraticAlgebra.SeparableTower
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity
public import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Surfaces.NegativeCurveAlgebraizationLocalRingsStalk
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointResidueField
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.TangentFibre
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.TangentProductFibre

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A section that is a regular closed immersion of codimension one passes through the smooth
locus of a flat, locally finitely presented morphism of pure relative dimension one. -/
theorem scheme_section_mem_smoothLocus_of_codimOne
    {P Y : Scheme.{u}}
    (q : P ⟶ Y) [Flat q] [LocallyOfFinitePresentation q] [PureRelativeDimension 1 q]
    (s : Y ⟶ P) [IsClosedImmersion s]
    (hs : s ≫ q = 𝟙 Y)
    (hreg : ∀ y : Y, ∃ U : P.affineOpens, s y ∈ (U : P.Opens) ∧
      ∃ f : Γ(P, U), RingTheory.Sequence.IsRegular Γ(P, U) [f] ∧
        Ideal.span {f} = s.ker.ideal U) :
    ∀ y : Y, s y ∈ q.smoothLocus := by
  classical
  intro y
  let x : P := s y
  change x ∈ q.smoothLocus
  have hqx : q x = y := by
    change (s ≫ q) y = y
    rw [hs]
    rfl
  obtain ⟨U, hxU, fU, hregseq, hspan⟩ := hreg y
  have hxU' : x ∈ (U : P.Opens) := hxU
  let A := P.presheaf.stalk x
  let B := Y.presheaf.stalk (q x)
  let qs : B →+* A := (q.stalkMap x).hom
  let eRing : B ≃+* Y.presheaf.stalk y :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq hqx)).commRingCatIsoToRingEquiv
  let ss : A →+* B := eRing.symm.toRingHom.comp (s.stalkMap y).hom
  let f : A := (P.presheaf.germ U.val x hxU').hom fU
  -- the section map is a retraction after identifying the two base stalks
  have hcomp_stalk :
      q.stalkMap x ≫ s.stalkMap y =
        (Y.presheaf.stalkCongr (Inseparable.of_eq hqx)).hom := by
    have h1 : q.stalkMap x ≫ s.stalkMap y = (s ≫ q).stalkMap y := by
      simpa [x] using (Scheme.Hom.stalkMap_comp s q y).symm
    refine h1.trans ?_
    let hproof : (s ≫ q) y = (𝟙 Y) y :=
      hs ▸ (rfl : (𝟙 Y) y = (𝟙 Y) y)
    have h2 := Scheme.Hom.stalkMap_congr_hom (s ≫ q) (𝟙 Y) hs y
    have hstep1 :
        (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom ≫
            Scheme.Hom.stalkMap (𝟙 Y) y =
          (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom ≫
            𝟙 (Y.presheaf.stalk y) :=
      congrArg
        (fun m : Y.presheaf.stalk ((𝟙 Y) y) ⟶ Y.presheaf.stalk y =>
          (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom ≫ m)
        (Scheme.Hom.stalkMap_id Y y)
    have hstep2 :
        (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom ≫
            𝟙 (Y.presheaf.stalk y) =
          (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom :=
      Category.comp_id _
    have hstep3 :
        (Y.presheaf.stalkCongr (Inseparable.of_eq hproof)).hom =
          (Y.presheaf.stalkCongr (Inseparable.of_eq hqx)).hom := by
      congr 1
    exact h2.trans (hstep1.trans (hstep2.trans hstep3))
  have hretract : ∀ b : B, ss (qs b) = b := by
    intro b
    have hfun : (s.stalkMap y).hom (qs b) =
        (Y.presheaf.stalkCongr (Inseparable.of_eq hqx)).hom.hom b := by
      have := congrArg
        (fun m : Y.presheaf.stalk (q x) ⟶ Y.presheaf.stalk y => m.hom b) hcomp_stalk
      simpa [qs] using this
    change eRing.symm ((s.stalkMap y).hom (qs b)) = b
    rw [hfun]
    change eRing.symm (eRing b) = b
    exact eRing.symm_apply_apply b
  haveI : IsLocalHom qs := by
    change IsLocalHom (q.stalkMap x).hom
    infer_instance
  have hss_surj : Function.Surjective ss := by
    intro b
    obtain ⟨a, ha⟩ := s.stalkMap_surjective y (eRing b)
    refine ⟨a, ?_⟩
    change eRing.symm ((s.stalkMap y).hom a) = b
    rw [ha]
    exact eRing.symm_apply_apply b
  haveI : IsLocalHom ss := IsLocalHom.of_surjective ss hss_surj
  -- the kernel of the section map is generated by the local equation
  have hker_ss : RingHom.ker ss = RingHom.ker (s.stalkMap y).hom := by
    ext a
    constructor
    · intro ha
      have h2 : eRing (ss a) = 0 := by rw [ha]; exact map_zero eRing
      have h3 : (s.stalkMap y).hom a = 0 := by
        change eRing (eRing.symm ((s.stalkMap y).hom a)) = 0 at h2
        rwa [eRing.apply_symm_apply] at h2
      exact h3
    · intro ha
      change eRing.symm ((s.stalkMap y).hom a) = 0
      rw [ha]
      exact map_zero eRing.symm
  have hker : RingHom.ker ss = Ideal.span {f} := by
    rw [hker_ss, AlgebraicGeometry.Scheme.Hom.ker_stalkMap_of_isClosedImmersion s y]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_eq_map (s.ker) U x hxU']
    rw [← hspan, Ideal.map_span]
    simp only [Set.image_singleton]
    rfl
  have hf_in_ker : f ∈ RingHom.ker ss := by
    rw [hker]
    exact Ideal.subset_span rfl
  have hss_f : ss f = 0 := hf_in_ker
  -- the local equation is a nonzerodivisor in the local ring of the source
  have hsmU : IsSMulRegular Γ(P, U.val) fU :=
    ((RingTheory.Sequence.isRegular_cons_iff Γ(P, U.val) fU []).mp hregseq).1
  letI : Algebra Γ(P, U.val) A := P.presheaf.algebra_section_stalk ⟨x, hxU'⟩
  have hloc : IsLocalization.AtPrime A (U.property.primeIdealOf ⟨x, hxU'⟩).asIdeal :=
    U.property.isLocalization_stalk ⟨x, hxU'⟩
  have hsmA_alg : IsSMulRegular A (algebraMap Γ(P, U.val) A fU) :=
    IsSMulRegular.of_isLocalization
      (p := (U.property.primeIdealOf ⟨x, hxU'⟩).asIdeal.primeCompl) A hsmU
  have hsmA : IsSMulRegular A f := by
    have hEq : algebraMap Γ(P, U.val) A fU = f := rfl
    rwa [hEq] at hsmA_alg
  have hf_reg : f ∈ nonZeroDivisors A := by
    refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro z hz
      have hz' : f • z = f • (0 : A) := by
        rw [smul_eq_mul, smul_zero]
        exact hz
      exact hsmA hz'
    · intro z hz
      have hz' : f • z = f • (0 : A) := by
        rw [smul_eq_mul, smul_zero, mul_comm]
        exact hz
      exact hsmA hz'
  -- the fibre local ring is the quotient by the base maximal ideal
  let I : Ideal A := Ideal.map qs (IsLocalRing.maximalIdeal B)
  let z0 : q.fiber (q x) := q.asFiber x
  let F := (q.fiber (q x)).presheaf.stalk z0
  let eF : (A ⧸ I) ≃+* F := Stacks.AlgebraicGeometry.quotientStalkEquivFiberStalk q x
  haveI : IsLocallyNoetherian (Spec (Y.residueField (q x))) := by
    rw [AlgebraicGeometry.isLocallyNoetherian_Spec]
    infer_instance
  haveI : LocallyOfFiniteType (q.fiberToSpecResidueField (q x)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd q (Y.fromSpecResidueField (q x))))
  haveI : IsLocallyNoetherian (q.fiber (q x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (q.fiberToSpecResidueField (q x))
  haveI : IsNoetherianRing F := inferInstance
  haveI : IsNoetherianRing (A ⧸ I) := isNoetherianRing_of_ringEquiv F eF.symm
  haveI : IsLocalRing (A ⧸ I) := eF.symm.isLocalRing
  have hI_le : I ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.map_maximalIdeal_le qs
  -- the maximal ideal upstairs is generated by the base maximal ideal and the equation
  have hsup : Ideal.span {f} ⊔ I = IsLocalRing.maximalIdeal A := by
    refine le_antisymm ?_ ?_
    · rw [sup_le_iff]
      constructor
      · rw [← hker]
        exact Stacks.AlgebraicGeometry.ker_le_maximalIdeal_of_isLocalHom ss
      · exact hI_le
    · intro a ha
      have hssa : ss a ∈ IsLocalRing.maximalIdeal B :=
        IsLocalRing.map_maximalIdeal_le ss (Ideal.mem_map_of_mem ss ha)
      have hqs_mem : qs (ss a) ∈ I := Ideal.mem_map_of_mem qs hssa
      have hj : a - qs (ss a) ∈ Ideal.span {f} := by
        rw [← hker]
        exact RingHom.mem_ker.mpr (by
          have h := hretract (ss a)
          simp only [map_sub, h, sub_self])
      have ha_eq : a = qs (ss a) + (a - qs (ss a)) := by ring
      rw [ha_eq]
      rw [add_comm]
      exact Submodule.add_mem_sup (S := Ideal.span {f}) (T := I) hj hqs_mem
  -- decomposition of the base-changed maximal ideal modulo the equation
  have hI_decomp : ∀ a ∈ I, ∃ b ∈ IsLocalRing.maximalIdeal B, ∃ w ∈ I,
      a = qs b + f * w := by
    let Pprop : A → Prop := fun a =>
      ∃ b ∈ IsLocalRing.maximalIdeal B, ∃ w ∈ I, a = qs b + f * w
    have hmem : ∀ a : A, a ∈ I → Pprop a := by
      intro a ha
      change a ∈ Submodule.span A (qs '' (IsLocalRing.maximalIdeal B : Set B)) at ha
      refine Submodule.span_induction (p := fun a _ => Pprop a) ?_ ?_ ?_ ?_ ha
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact ⟨b, hb, 0, I.zero_mem, by simp⟩
      · exact ⟨0, (IsLocalRing.maximalIdeal B).zero_mem, 0, I.zero_mem, by simp⟩
      · intro a1 a2 _ _ h1 h2
        obtain ⟨b1, hb1, w1, hw1, rfl⟩ := h1
        obtain ⟨b2, hb2, w2, hw2, rfl⟩ := h2
        refine ⟨b1 + b2, (IsLocalRing.maximalIdeal B).add_mem hb1 hb2,
          w1 + w2, I.add_mem hw1 hw2, ?_⟩
        rw [map_add]
        ring
      · intro a1 a2 _ h2
        obtain ⟨b, hb, w, hw, rfl⟩ := h2
        have hdecomp : a1 - qs (ss a1) ∈ RingHom.ker ss :=
          RingHom.mem_ker.mpr (by
            have h := hretract (ss a1)
            simp only [map_sub, h, sub_self])
        have hdiv : f ∣ a1 - qs (ss a1) := by
          rw [← Ideal.mem_span_singleton, ← hker]
          exact hdecomp
        obtain ⟨c, hc⟩ := hdiv
        have ha1_eq : a1 = qs (ss a1) + f * c := by
          calc a1 = qs (ss a1) + (a1 - qs (ss a1)) := by abel
            _ = qs (ss a1) + f * c := by rw [hc]
        let b' : B := ss a1 * b
        let w' : A := c * qs b + (qs (ss a1) + f * c) * w
        refine ⟨b', (IsLocalRing.maximalIdeal B).mul_mem_left (ss a1) hb, w', ?_, ?_⟩
        · have h1 : c * qs b ∈ I :=
            I.mul_mem_left c (Ideal.mem_map_of_mem qs hb)
          have h2 : (qs (ss a1) + f * c) * w ∈ I := I.mul_mem_left _ hw
          exact I.add_mem h1 h2
        · calc
            a1 • (qs b + f * w) = a1 * (qs b + f * w) := by rw [smul_eq_mul]
            _ = (qs (ss a1) + f * c) * (qs b + f * w) :=
              congrArg (fun u : A => u * (qs b + f * w)) ha1_eq
            _ = qs b' + f * w' := by
              simp only [b', w', map_mul]
              ring
    intro a ha
    exact hmem a ha
  have hNZ : ∀ a : A, f * a ∈ I → a ∈ I := by
    intro a ha
    obtain ⟨b, hb, w, hw, hxeq⟩ := hI_decomp (f * a) ha
    have hb0 : b = 0 := by
      have h := congrArg ss hxeq
      simpa [map_mul, hss_f, hretract] using h.symm
    have hfw : f * a = f * w := by
      rw [hb0] at hxeq
      simpa only [map_zero, zero_add] using hxeq
    have haw : a - w = 0 := by
      exact (mem_nonZeroDivisors_iff.mp hf_reg).1 (a - w) (by
        rw [mul_sub, hfw, sub_self])
    have haweq : a = w := sub_eq_zero.mp haw
    rw [haweq]
    exact hw
  have hf_nz_quot : Ideal.Quotient.mk I f ∈ nonZeroDivisors (A ⧸ I) := by
    refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem : f * a0 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa only [map_mul] using ha
      have hmem' : a0 ∈ I := hNZ a0 hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem'
    · intro a ha
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem : f * a0 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        rw [map_mul, mul_comm]
        exact ha
      have hmem' : a0 ∈ I := hNZ a0 hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem'
  have hmax : IsLocalRing.maximalIdeal (A ⧸ I) =
      Ideal.span {Ideal.Quotient.mk I f} := by
    have hspan : (Ideal.span {f}).map (Ideal.Quotient.mk I) =
        Ideal.span {Ideal.Quotient.mk I f} := by
      rw [Ideal.map_span]
      simp
    rw [← hspan]
    exact ((Stacks.Curves.map_eq_maximalIdeal_quotient_iff I (Ideal.span {f}) hI_le).mpr hsup).symm
  have hRq_regular : IsRegularLocalRing (A ⧸ I) :=
    Stacks.Models.isRegularLocalRing_of_maximalIdeal_eq_span_of_mem_nonZeroDivisors
      hmax hf_nz_quot
  have hF_regular : IsRegularLocalRing F := IsRegularLocalRing.of_ringEquiv eF
  -- maps on residue fields around the section
  have hqres_iso : IsIso (q.residueFieldMap x) := by
    have hsq : IsIso ((s ≫ q).residueFieldMap y) := by
      have h := hs.symm ▸ (show
          IsIso (AlgebraicGeometry.Scheme.Hom.residueFieldMap (𝟙 Y) y) from by
        rw [AlgebraicGeometry.Scheme.residueFieldMap_id]
        exact CategoryTheory.IsIso.id _)
      exact h
    exact Stacks.AlgebraicGeometry.residueFieldMap_isIso_of_comp s q y hsq
  let hfib : q.fiber (q x) ⟶ Spec (Y.residueField (q x)) :=
    q.fiberToSpecResidueField (q x)
  let k := Y.residueField (q x)
  let p0 : Spec k := IsLocalRing.closedPoint k
  letI : IsIso (q.residueFieldMap x) := hqres_iso
  let r : Spec k ⟶ q.fiber (q x) := Stacks.AlgebraicGeometry.rationalFiberPoint q x
  have hrsec : r ≫ hfib = 𝟙 (Spec k) :=
    Stacks.AlgebraicGeometry.rationalFiberPoint_fiberToSpecResidueField q x
  let z1 : q.fiber (q x) := r p0
  have hz1z0 : z1 = z0 := by
    simpa [z1, r, z0, Stacks.AlgebraicGeometry.rationalFiberPoint,
      AlgebraicGeometry.Scheme.Hom.comp_apply] using
      (Scheme.Hom.asFiberHom_apply q x
        ((AlgebraicGeometry.Spec.map
          (CategoryTheory.inv (q.residueFieldMap x))) p0))
  have hF1_regular : IsRegularLocalRing ((q.fiber (q x)).presheaf.stalk z1) := by
    let eR : ((q.fiber (q x)).presheaf.stalk z1) ≃+* F :=
      ((q.fiber (q x)).presheaf.stalkCongr
        (Inseparable.of_eq hz1z0)).commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv eR.symm
  -- the residue field of the fibre at the section point is the base residue field
  let Aalg : k →+* (q.fiber (q x)).residueField z1 :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso k).inv ≫ hfib.appTop ≫
      (q.fiber (q x)).Γevaluation z1).hom
  letI : Algebra k ((q.fiber (q x)).residueField z1) := Aalg.toAlgebra
  let isoRF := AlgebraicGeometry.Scheme.Spec.residueFieldIsoOfField p0
  let β : ((q.fiber (q x)).residueField z1) →+* (Spec k).residueField p0 :=
    (r.residueFieldMap p0).hom
  let βk : ((q.fiber (q x)).residueField z1) →+* k :=
    isoRF.hom.hom.comp β
  have hβA : ∀ a : k, r.residueFieldMap p0 (Aalg a) = isoRF.inv.hom a := by
    intro a
    let a0 : Γ(Spec k, ⊤) := (AlgebraicGeometry.Scheme.ΓSpecIso k).inv.hom a
    have hpre : r ⁻¹ᵁ (⊤ : (q.fiber (q x)).Opens) = ⊤ := by simp
    have hrapp : r.appTop (hfib.appTop a0) = a0 := by
      have h := Stacks.Thickenings.appTop_comp_apply r hfib a0
      rw [hrsec] at h
      have h' : (CommRingCat.Hom.hom (𝟙 Γ(Spec k, ⊤))) a0 = a0 := rfl
      exact h.trans h'
    have hev := AlgebraicGeometry.Scheme.evaluation_naturality_apply r p0
      (show r p0 ∈ (⊤ : (q.fiber (q x)).Opens) from trivial)
      (hfib.appTop a0)
    have hev' : r.residueFieldMap p0 (Aalg a) =
        (Spec k).evaluation ⊤ p0 trivial (r.appTop (hfib.appTop a0)) := by
      change r.residueFieldMap p0
          ((q.fiber (q x)).Γevaluation z1 (hfib.appTop a0)) =
        (Spec k).evaluation ⊤ p0 trivial (r.appTop (hfib.appTop a0))
      exact hev
    have hfin : (Spec k).evaluation ⊤ p0 trivial a0 = isoRF.inv.hom a := by
      have h0 : isoRF.inv = (AlgebraicGeometry.Scheme.ΓSpecIso k).inv ≫
          (Spec k).Γevaluation p0 :=
        AlgebraicGeometry.Scheme.Spec.residueFieldIsoOfField_inv p0
      rw [h0]
      rfl
    rw [hev', hrapp]
    exact hfin
  have hβkA : ∀ a : k, βk (Aalg a) = a := by
    intro a
    have h1 := hβA a
    change isoRF.hom.hom (r.residueFieldMap p0 (Aalg a)) = a
    rw [h1]
    exact CategoryTheory.Iso.inv_hom_id_apply isoRF a
  have hAlg_inj : Function.Injective Aalg := by
    intro a b hab
    have h := congrArg βk hab
    simpa [hβkA] using h
  have hβk_inj : Function.Injective βk := RingHom.injective βk
  have hAlg_surj : Function.Surjective Aalg := by
    intro a
    refine ⟨βk a, ?_⟩
    apply hβk_inj
    rw [hβkA]
  have hbij : Function.Bijective (algebraMap k ((q.fiber (q x)).residueField z1)) := by
    change Function.Bijective Aalg
    exact ⟨hAlg_inj, hAlg_surj⟩
  haveI : Algebra.IsSeparable k ((q.fiber (q x)).residueField z1) :=
    Stacks.Algebra.IsSeparable.of_bijective_algebraMap hbij
  have hsep : Algebra.IsTranscendentalSeparable k ((q.fiber (q x)).residueField z1) :=
    Stacks.Algebra.IsTranscendentalSeparable.of_isSeparable k _
  -- smoothness of the fibre at the point and then of the total map
  have hsm_fibre : Stacks.InfinitesimalLifting.SmoothAt q (q.fiberι (q x) z1) :=
    Stacks.AlgebraicGeometry.smoothAt_fiberι_of_isRegularLocalRing_stalk
      q (q x) z1 hF1_regular hsep
  have hsm : Stacks.InfinitesimalLifting.SmoothAt q x := by
    simpa [z0, hz1z0] using hsm_fibre
  rw [AlgebraicGeometry.Scheme.Hom.mem_smoothLocus]
  letI : Algebra (Y.presheaf.stalk (q x)) (P.presheaf.stalk x) :=
    (q.stalkMap x).hom.toAlgebra
  exact RingHom.formallySmooth_algebraMap.mpr (hsm.formallySmooth_stalkMap q x)

end HodgeAtoms.Stack

