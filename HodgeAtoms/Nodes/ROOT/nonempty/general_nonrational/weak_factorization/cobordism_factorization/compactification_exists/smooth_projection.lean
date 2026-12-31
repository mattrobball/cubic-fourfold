module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.UniversalProperty
import Hironaka.Scheme.BlowUp.Composite.Transition
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.AffineBlowUp.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import Hironaka.Scheme.BlowUpSequence.Functoriality
import Hironaka.Scheme.BlowUp.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.chart_ring_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_sections
import Hironaka.Scheme.BlowUp.Glue.GlobalCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The projection `Spec B[X] ⟶ Spec B` is smooth of relative dimension 1. -/
private theorem smoothOfRelativeDimension_one_polynomial_spec {B : Type u} [CommRing B] :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))) := by
  have hmv : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card PUnit.{u+1}) B
      (MvPolynomial PUnit.{u+1} B) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial _ _
  have hpoly : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card PUnit.{u+1}) B
      (Polynomial B) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (Nat.card PUnit.{u+1})
      (MvPolynomial.uniqueAlgEquiv B PUnit.{u+1})
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have h1 : Nat.card PUnit.{u+1} = 1 := by simp
  rw [h1] at hpoly
  simp_rw [ConcreteCategory.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hpoly

/-- Transport of affine blow-up algebras along a ring isomorphism. -/
private theorem transport_affineBlowUpAlgebra {R R' : Type u} [CommRing R] [CommRing R']
    (e : R ≃+* R') {J : Ideal R} {J' : Ideal R'} (hJ : J' = J.map e) {a : R}
    (ha : a ∈ J) :
    ∃ E : affineBlowUpAlgebra J a ≃+* affineBlowUpAlgebra J' (e a),
      ∀ r, E (algebraMap R _ r) = algebraMap R' _ (e r) := by
  have ha' : e a ∈ J' := hJ.symm ▸ Ideal.mem_map_of_mem e.toRingHom ha
  have hβa : (algebraMap R' (affineBlowUpAlgebra J' (e a))).comp e.toRingHom a ∈
      nonZeroDivisors (affineBlowUpAlgebra J' (e a)) :=
    affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have hβJ : J.map ((algebraMap R' (affineBlowUpAlgebra J' (e a))).comp e.toRingHom) =
      Ideal.span {((algebraMap R' (affineBlowUpAlgebra J' (e a))).comp e.toRingHom) a} := by
    rw [← Ideal.map_map, show Ideal.map e.toRingHom J = J' from hJ.symm,
      affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha']
    rfl
  have hβa' : (algebraMap R (affineBlowUpAlgebra J a)).comp e.symm.toRingHom (e a) ∈
      nonZeroDivisors (affineBlowUpAlgebra J a) := by
    simpa using affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := J) (a := a)
  have hβJ' : J'.map ((algebraMap R (affineBlowUpAlgebra J a)).comp e.symm.toRingHom) =
      Ideal.span {((algebraMap R (affineBlowUpAlgebra J a)).comp e.symm.toRingHom) (e a)} := by
    have hJJ : J'.map e.symm.toRingHom = J := by
      have h := Ideal.map_map (I := J) e.toRingHom e.symm.toRingHom
      rw [show J' = Ideal.map e.toRingHom J from hJ, h]
      simp
    rw [← Ideal.map_map, hJJ, affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha]
    simp
  let fwd := affineBlowUpAlgebra.lift ((algebraMap R' (affineBlowUpAlgebra J' (e a))).comp
    e.toRingHom) ha hβa hβJ
  let bwd := affineBlowUpAlgebra.lift ((algebraMap R (affineBlowUpAlgebra J a)).comp
    e.symm.toRingHom) ha' hβa' hβJ'
  have hfwd_comp : fwd.comp (algebraMap R (affineBlowUpAlgebra J a)) =
      (algebraMap R' (affineBlowUpAlgebra J' (e a))).comp e.toRingHom :=
    affineBlowUpAlgebra.lift_comp_algebraMap _ _ _ _
  have hbwd_comp : bwd.comp (algebraMap R' (affineBlowUpAlgebra J' (e a))) =
      (algebraMap R (affineBlowUpAlgebra J a)).comp e.symm.toRingHom :=
    affineBlowUpAlgebra.lift_comp_algebraMap _ _ _ _
  have hcomp1 : bwd.comp fwd = RingHom.id (affineBlowUpAlgebra J a) := by
    have hext : (bwd.comp fwd).comp (algebraMap R (affineBlowUpAlgebra J a)) =
        algebraMap R (affineBlowUpAlgebra J a) := by
      calc (bwd.comp fwd).comp (algebraMap R (affineBlowUpAlgebra J a))
          = bwd.comp (fwd.comp (algebraMap R (affineBlowUpAlgebra J a))) :=
            RingHom.comp_assoc _ _ _
        _ = bwd.comp ((algebraMap R' (affineBlowUpAlgebra J' (e a))).comp e.toRingHom) := by
            rw [hfwd_comp]
        _ = (bwd.comp (algebraMap R' (affineBlowUpAlgebra J' (e a)))).comp e.toRingHom :=
            (RingHom.comp_assoc _ _ _).symm
        _ = (algebraMap R (affineBlowUpAlgebra J a)).comp
              (e.symm.toRingHom.comp e.toRingHom) := by
            rw [hbwd_comp, RingHom.comp_assoc]
        _ = algebraMap R (affineBlowUpAlgebra J a) := by simp
    have h1 := affineBlowUpAlgebra.lift_unique (algebraMap R (affineBlowUpAlgebra J a)) ha
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha)
      (bwd.comp fwd) hext
    have h2 := affineBlowUpAlgebra.lift_unique (algebraMap R (affineBlowUpAlgebra J a)) ha
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha)
      (RingHom.id (affineBlowUpAlgebra J a)) (by simp)
    rw [h1, ← h2]
  have hcomp2 : fwd.comp bwd = RingHom.id (affineBlowUpAlgebra J' (e a)) := by
    have hext : (fwd.comp bwd).comp (algebraMap R' (affineBlowUpAlgebra J' (e a))) =
        algebraMap R' (affineBlowUpAlgebra J' (e a)) := by
      calc (fwd.comp bwd).comp (algebraMap R' (affineBlowUpAlgebra J' (e a)))
          = fwd.comp (bwd.comp (algebraMap R' (affineBlowUpAlgebra J' (e a)))) :=
            RingHom.comp_assoc _ _ _
        _ = fwd.comp ((algebraMap R (affineBlowUpAlgebra J a)).comp e.symm.toRingHom) := by
            rw [hbwd_comp]
        _ = (fwd.comp (algebraMap R (affineBlowUpAlgebra J a))).comp e.symm.toRingHom :=
            (RingHom.comp_assoc _ _ _).symm
        _ = (algebraMap R' (affineBlowUpAlgebra J' (e a))).comp
              (e.toRingHom.comp e.symm.toRingHom) := by
            rw [hfwd_comp, RingHom.comp_assoc]
        _ = algebraMap R' (affineBlowUpAlgebra J' (e a)) := by simp
    have h1 := affineBlowUpAlgebra.lift_unique (algebraMap R' (affineBlowUpAlgebra J' (e a))) ha'
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha')
      (fwd.comp bwd) hext
    have h2 := affineBlowUpAlgebra.lift_unique (algebraMap R' (affineBlowUpAlgebra J' (e a))) ha'
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha')
      (RingHom.id (affineBlowUpAlgebra J' (e a))) (by simp)
    rw [h1, ← h2]
  exact ⟨RingEquiv.ofRingHom fwd bwd hcomp2 hcomp1, fun r => by
    show fwd (algebraMap R _ r) = _
    rw [← RingHom.comp_apply, hfwd_comp]
    rfl⟩

/-- The centre ideal `J + (t)` on `Y × A¹`, abbreviated. -/
private noncomputable abbrev centerIdeal {Y : Scheme.{u}} (J : Y.IdealSheafData) :
    (AffineSpace PUnit Y).IdealSheafData :=
  (J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
    ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
      (AffineSpace.toSpecMvPoly PUnit Y))

/-- The polynomial projection `Spec B[X] ⟶ Spec B` as an existential, so that
its ring-map description is only needed compatibly through `α : R →+* B`. -/
private theorem polynomialSpecMap_exists {B : Type u} [CommRing B] :
    ∃ f : Spec (.of (Polynomial B)) ⟶ Spec (.of B),
      SmoothOfRelativeDimension 1 f ∧
      ∀ {R : Type u} [CommRing R] (α : R →+* B),
        f ≫ Spec.map (CommRingCat.ofHom α) =
          Spec.map (CommRingCat.ofHom ((algebraMap B (Polynomial B)).comp α)) := by
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B))),
    smoothOfRelativeDimension_one_polynomial_spec, fun α => ?_⟩
  simp only [← Spec.map_comp, CommRingCat.ofHom_comp]

/-- Dimension composition for a composite of relative dimensions 0, 0, 1, 0. -/
private theorem smoothOfRelativeDimension_one_comp {X Y Z W V : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (i : W ⟶ V)
    [SmoothOfRelativeDimension 0 f] [SmoothOfRelativeDimension 0 g]
    [SmoothOfRelativeDimension 1 h] [SmoothOfRelativeDimension 0 i] :
    SmoothOfRelativeDimension 1 (f ≫ g ≫ h ≫ i) := by
  haveI h1 := smoothOfRelativeDimension_comp 0 0 f g
  haveI h2 := smoothOfRelativeDimension_comp 0 1 (f ≫ g) h
  have h3 := smoothOfRelativeDimension_comp 1 0 ((f ≫ g) ≫ h) i
  simpa [Category.assoc] using h3

private theorem canonical_chart_piece {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (W0 : (centerIdeal J).blowUp.Opens) (pc : W0.toScheme ⟶ J.blowUp)
    (hp : pc ≫ J.blowUpπ = W0.ι ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ (centerIdeal J).blowUpπ) =
      (centerIdeal J).comap (W0.ι ≫ (centerIdeal J).blowUpπ))
    (V : Y.affineOpens) (g : J.ideal V) :
    SmoothOfRelativeDimension 1
      (pc ∣_ (Scheme.IdealSheafData.blowUp.chart J V g).opensRange) := by
  set U : J.blowUp.Opens :=
    (Scheme.IdealSheafData.blowUp.chart J V g).opensRange with hUdef
  -- Polynomial identification of sections over `V × A¹`.
  obtain ⟨U', φ, hU'1, hφC, hφI⟩ := exists_affineLine_ringEquiv_polynomial J V
  have ha_mem : (AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le g.1 ∈
      (centerIdeal J).ideal U' := by
    have h1 : (AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le g.1 ∈
        (J.comap (AffineSpace PUnit Y ↘ Y)).ideal U' := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le J _ V U' hU'1.le]
      exact Ideal.mem_map_of_mem _ g.2
    have h2 : (centerIdeal J).ideal U' =
        (J.comap (AffineSpace PUnit Y ↘ Y)).ideal U' ⊔
          (((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)).ideal U') := by
      show (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).ideal U') = _
      simp [Scheme.IdealSheafData.ideal_sup]
    rw [h2]
    exact Ideal.mem_sup_left h1
  set a : (centerIdeal J).ideal U' :=
    ⟨(AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le g.1, ha_mem⟩ with hadef
  obtain ⟨E, hE⟩ : ∃ E : affineBlowUpAlgebra ((centerIdeal J).ideal U') a ≃+* Polynomial (affineBlowUpAlgebra (J.ideal V) g),
      ∀ a0 : Γ(Y, V.1), E (algebraMap Γ(AffineSpace PUnit Y, U'.1) (affineBlowUpAlgebra ((centerIdeal J).ideal U') a)
        ((AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le a0)) =
        Polynomial.C (algebraMap Γ(Y, V.1) (affineBlowUpAlgebra (J.ideal V) g) a0) := by
    obtain ⟨E1, hE1⟩ := transport_affineBlowUpAlgebra φ hφI.symm a.2
    have hφa : φ a.val = Polynomial.C g.val := hφC g.val
    obtain ⟨E1, hE1⟩ : ∃ E : ↥(affineBlowUpAlgebra ((centerIdeal J).ideal U') a) ≃+*
        ↥(affineBlowUpAlgebra ((J.ideal V).map Polynomial.C ⊔
          Ideal.span {Polynomial.X}) (Polynomial.C g.val)),
        ∀ r, E (algebraMap Γ(AffineSpace PUnit Y, U'.1)
          ↥(affineBlowUpAlgebra ((centerIdeal J).ideal U') a) r) =
          algebraMap (Polynomial Γ(Y, V.1))
            ↥(affineBlowUpAlgebra ((J.ideal V).map Polynomial.C ⊔
              Ideal.span {Polynomial.X}) (Polynomial.C g.val)) (φ r) :=
      hφa ▸ ⟨E1, hE1⟩
    obtain ⟨E2, hE2C, -⟩ :=
      exists_affineBlowUpAlgebra_polynomialRingEquiv_general (J := J.ideal V)
        (g := g.val) g.2
    refine ⟨E1.trans E2, fun a0 => ?_⟩
    rw [RingEquiv.trans_apply, hE1, hφC a0, hE2C a0]
  obtain ⟨polySpec, hpolyDim, hpolyCompat⟩ :=
    polynomialSpecMap_exists (B := ↥(affineBlowUpAlgebra (J.ideal V) g))
  set SpecEIso : Spec (.of (affineBlowUpAlgebra ((centerIdeal J).ideal U') a)) ≅
      Spec (.of (Polynomial (affineBlowUpAlgebra (J.ideal V) g))) :=
    Scheme.Spec.mapIso E.symm.toCommRingCatIso.op with hSpecEIsoDef
  set chartW := Scheme.IdealSheafData.blowUp.chart (centerIdeal J) U' a with hchartWdef
  set chartX := Scheme.IdealSheafData.blowUp.chart J V g with hchartXdef
  have hLrange : Set.range ⇑((pc ⁻¹ᵁ U).ι ≫ W0.ι) ⊆ Set.range ⇑chartW := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    set z : W0.toScheme := (pc ⁻¹ᵁ U).ι x with hzdef
    have hzmem : pc z ∈ U := x.2
    have hpcX : pc z ∈ Set.range ⇑chartX := by
      rw [hUdef] at hzmem
      exact Scheme.Hom.mem_opensRange.mp hzmem
    have hJV : J.blowUpπ (pc z) ∈ V.1 :=
      Scheme.IdealSheafData.blowUp.range_chart_subset J V g hpcX
    have hpoint : J.blowUpπ (pc z) =
        (AffineSpace PUnit Y ↘ Y) ((centerIdeal J).blowUpπ (W0.ι z)) := by
      rw [← Scheme.Hom.comp_apply, hp]
      simp [Scheme.Hom.comp_apply]
    have hpmem : (AffineSpace PUnit Y ↘ Y) ((centerIdeal J).blowUpπ (W0.ι z)) ∈ V.1 := by
      rw [← hpoint]; exact hJV
    have hcenterU' : (centerIdeal J).blowUpπ (W0.ι z) ∈ U'.1 := by
      rw [hU'1]; exact hpmem
    have hstX := (Scheme.IdealSheafData.blowUp.mem_range_chart_iff J V g (pc z) hJV).mp hpcX
    have helem : pc.stalkMap z (J.blowUpπ.stalkMap (pc z)
          (Y.presheaf.germ V.1 (J.blowUpπ (pc z)) hJV g.val)) =
        (W0.ι ≫ (centerIdeal J).blowUpπ).stalkMap z
          ((AffineSpace PUnit Y).presheaf.germ U'.1
            ((centerIdeal J).blowUpπ (W0.ι z)) hcenterU' a.val) := by
      have key : ∀ θ : W0.toScheme ⟶ Y, θ = pc ≫ J.blowUpπ →
          ∀ (hθ : θ z ∈ V.1),
          θ.stalkMap z (Y.presheaf.germ V.1 (θ z) hθ g.val) =
            (pc ≫ J.blowUpπ).stalkMap z
              (Y.presheaf.germ V.1 (J.blowUpπ (pc z)) hJV g.val) := by
        intro θ hθ hθmem
        subst hθ
        rfl
      calc pc.stalkMap z (J.blowUpπ.stalkMap (pc z)
              (Y.presheaf.germ V.1 (J.blowUpπ (pc z)) hJV g.val))
          = (pc ≫ J.blowUpπ).stalkMap z
              (Y.presheaf.germ V.1 (J.blowUpπ (pc z)) hJV g.val) := by
            rw [Scheme.Hom.stalkMap_comp]; rfl
        _ = ((W0.ι ≫ (centerIdeal J).blowUpπ) ≫ (AffineSpace PUnit Y ↘ Y)).stalkMap z
              (Y.presheaf.germ V.1
                ((AffineSpace PUnit Y ↘ Y) ((centerIdeal J).blowUpπ (W0.ι z))) hpmem g.val) :=
            (key _ (by rw [hp, Category.assoc]) hpmem).symm
        _ = (W0.ι ≫ (centerIdeal J).blowUpπ).stalkMap z
              ((AffineSpace PUnit Y ↘ Y).stalkMap ((centerIdeal J).blowUpπ (W0.ι z))
                (Y.presheaf.germ V.1
                  ((AffineSpace PUnit Y ↘ Y) ((centerIdeal J).blowUpπ (W0.ι z))) hpmem g.val)) := by
            rw [Scheme.Hom.stalkMap_comp]; rfl
        _ = (W0.ι ≫ (centerIdeal J).blowUpπ).stalkMap z
              ((AffineSpace PUnit Y).presheaf.germ U'.1
                ((centerIdeal J).blowUpπ (W0.ι z)) hcenterU' a.val) := by
            congr 1
            rw [hadef]
            exact (Scheme.Hom.germ_appLE_apply (AffineSpace PUnit Y ↘ Y) V.1 U'.1
              hU'1.le hcenterU' hpmem g.val).symm
    have hstz : ((centerIdeal J).exceptionalDivisor.comap W0.ι).stalkIdeal z =
        Ideal.span (Singleton.singleton ((W0.ι ≫ (centerIdeal J).blowUpπ).stalkMap z
          ((AffineSpace PUnit Y).presheaf.germ U'.1
            ((centerIdeal J).blowUpπ (W0.ι z)) hcenterU' a.val))) := by
      have h2 := congrArg (Ideal.map (pc.stalkMap z).hom) hstX
      rw [← Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_span,
        Set.image_singleton] at h2
      have hexc : J.exceptionalDivisor.comap pc =
          (centerIdeal J).exceptionalDivisor.comap W0.ι := by
        have h1 : ((J.comap (AffineSpace PUnit Y ↘ Y)).comap
              (centerIdeal J).blowUpπ).comap W0.ι =
            ((centerIdeal J).comap (centerIdeal J).blowUpπ).comap W0.ι := by
          rw [(Scheme.IdealSheafData.comap_comp (J.comap (AffineSpace PUnit Y ↘ Y))
              W0.ι (centerIdeal J).blowUpπ).symm,
            (Scheme.IdealSheafData.comap_comp (centerIdeal J)
              W0.ι (centerIdeal J).blowUpπ).symm]
          exact hgen
        calc J.exceptionalDivisor.comap pc
            = ((J.comap (AffineSpace PUnit Y ↘ Y)).comap
                (centerIdeal J).blowUpπ).comap W0.ι := by
              rw [Scheme.IdealSheafData.exceptionalDivisor,
                ← Scheme.IdealSheafData.comap_comp, hp,
                Scheme.IdealSheafData.comap_comp,
                Scheme.IdealSheafData.comap_comp]
          _ = ((centerIdeal J).comap (centerIdeal J).blowUpπ).comap W0.ι := h1
          _ = (centerIdeal J).exceptionalDivisor.comap W0.ι := by
              rw [Scheme.IdealSheafData.exceptionalDivisor]
      rw [hexc, helem] at h2
      exact h2
    have htarget : (centerIdeal J).exceptionalDivisor.stalkIdeal (W0.ι z) =
        Ideal.span (Singleton.singleton (((centerIdeal J).blowUpπ).stalkMap (W0.ι z)
          ((AffineSpace PUnit Y).presheaf.germ U'.1
            ((centerIdeal J).blowUpπ (W0.ι z)) hcenterU' a.val))) := by
      haveI : IsIso (W0.ι.stalkMap z) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 z
      have hmap : Ideal.map (W0.ι.stalkMap z).hom
            ((centerIdeal J).exceptionalDivisor.stalkIdeal (W0.ι z)) =
          Ideal.map (W0.ι.stalkMap z).hom
            (Ideal.span (Singleton.singleton (((centerIdeal J).blowUpπ).stalkMap (W0.ι z)
              ((AffineSpace PUnit Y).presheaf.germ U'.1
                ((centerIdeal J).blowUpπ (W0.ι z)) hcenterU' a.val)))) := by
        rw [← Scheme.IdealSheafData.stalkIdeal_comap, hstz, Ideal.map_span,
          Set.image_singleton]
        congr 1
        congr 1
        rw [Scheme.Hom.stalkMap_comp]
        rfl
      have hcancel := congrArg
        (Ideal.map (CategoryTheory.inv (W0.ι.stalkMap z)).hom) hmap
      rw [Ideal.map_map, Ideal.map_map] at hcancel
      simpa only [← CommRingCat.hom_comp, CategoryTheory.IsIso.hom_inv_id,
        CommRingCat.hom_id, Ideal.map_id] using hcancel
    exact (Scheme.IdealSheafData.blowUp.mem_range_chart_iff (centerIdeal J) U' a
      (W0.ι z) hcenterU').mpr htarget
  set L := IsOpenImmersion.lift chartW ((pc ⁻¹ᵁ U).ι ≫ W0.ι) hLrange with hLdef
  have hL : L ≫ chartW = (pc ⁻¹ᵁ U).ι ≫ W0.ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion L := by
    haveI : IsOpenImmersion (L ≫ chartW) := by
      rw [hL]
      infer_instance
    exact IsOpenImmersion.of_comp L chartW
  set chartX' : Spec (.of (affineBlowUpAlgebra (J.ideal V) g)) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι chartX (by
      intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨⟨chartX x, ⟨x, rfl⟩⟩, rfl⟩) with hchartX'def
  have hchartX' : chartX' ≫ U.ι = chartX := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion chartX' := by
    haveI : IsOpenImmersion (chartX' ≫ U.ι) := by
      rw [hchartX']
      infer_instance
    exact IsOpenImmersion.of_comp chartX' U.ι
  have hsq : (pc ⁻¹ᵁ U).ι ≫ pc =
      L ≫ SpecEIso.hom ≫
        polySpec ≫ chartX := by
    have hadm : (J.comap (L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫
        (AffineSpace PUnit Y ↘ Y))).IsInvertible := by
      have e1 : J.comap (L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫
            (AffineSpace PUnit Y ↘ Y)) =
          ((centerIdeal J).comap (W0.ι ≫ (centerIdeal J).blowUpπ)).comap (pc ⁻¹ᵁ U).ι := by
        calc J.comap (L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y))
            = (((J.comap (AffineSpace PUnit Y ↘ Y)).comap
                (centerIdeal J).blowUpπ).comap chartW).comap L := by
              simp only [Scheme.IdealSheafData.comap_comp, Category.assoc]
          _ = (((J.comap (AffineSpace PUnit Y ↘ Y)).comap
                (centerIdeal J).blowUpπ).comap W0.ι).comap (pc ⁻¹ᵁ U).ι := by
              rw [← Scheme.IdealSheafData.comap_comp,
                ← Scheme.IdealSheafData.comap_comp, hL,
                Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
          _ = ((centerIdeal J).comap (W0.ι ≫ (centerIdeal J).blowUpπ)).comap
                (pc ⁻¹ᵁ U).ι := by
              rw [← hgen, Scheme.IdealSheafData.comap_comp]
      rw [e1, Scheme.IdealSheafData.comap_comp]
      exact (((Scheme.IdealSheafData.blowUp.isBlowUp (centerIdeal J)).admissible).comap_of_flat
        W0.ι).comap_of_flat _
    have key : (affineOpens_isAffineOpen U').isoSpec.inv ≫ U'.1.ι ≫
          (AffineSpace PUnit Y ↘ Y) =
        Spec.map ((AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le) ≫
          (affineOpens_isAffineOpen V).isoSpec.inv ≫ V.1.ι := by
      have h := IsAffineOpen.SpecMap_appLE_fromSpec (AffineSpace PUnit Y ↘ Y)
        (affineOpens_isAffineOpen V) (affineOpens_isAffineOpen U') hU'1.le
      simpa only [IsAffineOpen.fromSpec, Category.assoc, IsAffineOpen.isoSpec_inv]
        using h.symm
    have hSpecE : SpecEIso.hom =
        Spec.map (CommRingCat.ofHom E.symm.toRingHom) := by
      simp only [hSpecEIsoDef, CategoryTheory.Functor.mapIso_hom]
      rfl
    have hring : E.symm.toRingHom.comp
          ((algebraMap (affineBlowUpAlgebra (J.ideal V) g)
            (Polynomial (affineBlowUpAlgebra (J.ideal V) g))).comp
            (algebraMap Γ(Y, V.1) (affineBlowUpAlgebra (J.ideal V) g))) =
        (algebraMap Γ(AffineSpace PUnit Y, U'.1)
          (affineBlowUpAlgebra ((centerIdeal J).ideal U') a)).comp
          ((AffineSpace PUnit Y ↘ Y).appLE V.1 U'.1 hU'1.le).hom := by
      apply RingHom.ext
      intro a0
      simp only [RingHom.comp_apply, Polynomial.algebraMap_eq]
      rw [← hE a0]
      exact RingEquiv.symm_apply_apply E _
    apply (Scheme.IdealSheafData.blowUp.isBlowUp J).hom_ext _ hadm
    · calc ((pc ⁻¹ᵁ U).ι ≫ pc) ≫ J.blowUpπ
          = (pc ⁻¹ᵁ U).ι ≫ W0.ι ≫ (centerIdeal J).blowUpπ ≫
              (AffineSpace PUnit Y ↘ Y) := by
            simp only [Category.assoc, hp]
        _ = L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y) := by
            simp only [← Category.assoc, hL]
    · have step : SpecEIso.hom ≫ polySpec ≫ chartX ≫ J.blowUpπ =
          Spec.map (CommRingCat.ofHom
            (algebraMap Γ(AffineSpace PUnit Y, U'.1)
              (affineBlowUpAlgebra ((centerIdeal J).ideal U') a))) ≫
            (affineOpens_isAffineOpen U').isoSpec.inv ≫ U'.1.ι ≫
              (AffineSpace PUnit Y ↘ Y) := by
        rw [hSpecE, Scheme.IdealSheafData.blowUp.chart_π,
          ← Category.assoc polySpec, hpolyCompat,
          ← Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hring,
          CommRingCat.ofHom_comp, Spec.map_comp, key]
        simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          CommRingCat.ofHom_hom]
      calc (L ≫ SpecEIso.hom ≫ polySpec ≫ chartX) ≫ J.blowUpπ
          = L ≫ Spec.map (CommRingCat.ofHom
              (algebraMap Γ(AffineSpace PUnit Y, U'.1)
                (affineBlowUpAlgebra ((centerIdeal J).ideal U') a))) ≫
              (affineOpens_isAffineOpen U').isoSpec.inv ≫ U'.1.ι ≫
                (AffineSpace PUnit Y ↘ Y) := by
            simp only [Category.assoc]
            rw [step]
        _ = L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y) := by
            have hchartWπ : chartW ≫ (centerIdeal J).blowUpπ =
                Spec.map (CommRingCat.ofHom
                  (algebraMap Γ(AffineSpace PUnit Y, U'.1)
                    (affineBlowUpAlgebra ((centerIdeal J).ideal U') a))) ≫
                  (affineOpens_isAffineOpen U').isoSpec.inv ≫ U'.1.ι :=
              Scheme.IdealSheafData.blowUp.chart_π (centerIdeal J) U' a
            calc L ≫ Spec.map (CommRingCat.ofHom
                    (algebraMap Γ(AffineSpace PUnit Y, U'.1)
                      (affineBlowUpAlgebra ((centerIdeal J).ideal U') a))) ≫
                    (affineOpens_isAffineOpen U').isoSpec.inv ≫ U'.1.ι ≫
                    (AffineSpace PUnit Y ↘ Y)
                = L ≫ (chartW ≫ (centerIdeal J).blowUpπ) ≫
                    (AffineSpace PUnit Y ↘ Y) := by
                  rw [hchartWπ]; simp only [Category.assoc]
              _ = L ≫ chartW ≫ (centerIdeal J).blowUpπ ≫
                    (AffineSpace PUnit Y ↘ Y) := by
                  simp only [Category.assoc]
  have hfac : (pc ∣_ U) ≫ U.ι = (pc ⁻¹ᵁ U).ι ≫ pc :=
    morphismRestrict_ι pc U
  have heq : pc ∣_ U = L ≫ SpecEIso.hom ≫
      polySpec ≫ chartX' := by
    have h1 : pc ∣_ U =
        IsOpenImmersion.lift U.ι ((pc ⁻¹ᵁ U).ι ≫ pc) (by
          intro y hy
          obtain ⟨x, rfl⟩ := hy
          exact ⟨⟨pc ((pc ⁻¹ᵁ U).ι x), x.2⟩, rfl⟩) :=
      IsOpenImmersion.lift_uniq _ _ _ _ hfac
    have h2 : (L ≫ SpecEIso.hom ≫
          polySpec ≫ chartX') =
        IsOpenImmersion.lift U.ι ((pc ⁻¹ᵁ U).ι ≫ pc) (by
          intro y hy
          obtain ⟨x, rfl⟩ := hy
          exact ⟨⟨pc ((pc ⁻¹ᵁ U).ι x), x.2⟩, rfl⟩) := by
      apply IsOpenImmersion.lift_uniq
      simp only [Category.assoc, hchartX']
      exact hsq.symm
    rw [h1, h2]
  rw [heq]
  haveI := hpolyDim
  haveI step1 : SmoothOfRelativeDimension (1 + 0) (polySpec ≫ chartX') :=
    smoothOfRelativeDimension_comp 1 0 polySpec chartX'
  haveI hSpecE0 : SmoothOfRelativeDimension 0 SpecEIso.hom := by infer_instance
  haveI step2 : SmoothOfRelativeDimension 1 (SpecEIso.hom ≫ polySpec ≫ chartX') := by
    simpa using smoothOfRelativeDimension_comp 0 1 SpecEIso.hom (polySpec ≫ chartX')
  haveI hL0 : SmoothOfRelativeDimension 0 L := by infer_instance
  simpa [Category.assoc] using
    smoothOfRelativeDimension_comp 0 1 L (SpecEIso.hom ≫ polySpec ≫ chartX')

/-- Canonical case of `smooth_zeroSectionOpen_projection`: for the canonical
blow-ups, the projection from the open where `J` generates `J + (t)` to the
blow-up of `J` is smooth. -/
private theorem smooth_zeroSectionOpen_projection_canonical {Y : Scheme.{u}}
    (J : Y.IdealSheafData)
    (W0 : (centerIdeal J).blowUp.Opens)
    (pc : W0.toScheme ⟶ J.blowUp)
    (hp : pc ≫ J.blowUpπ = W0.ι ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ (centerIdeal J).blowUpπ) =
      (centerIdeal J).comap (W0.ι ≫ (centerIdeal J).blowUpπ)) :
    Smooth pc := by
  have hdim : SmoothOfRelativeDimension 1 pc := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{u} 1)
      (fun i : Σ V : Y.affineOpens, J.ideal V =>
        (Scheme.IdealSheafData.blowUp.chart J i.1 i.2).opensRange) ?_ ?_
    · ext y
      constructor
      · intro _
        trivial
      · intro _
        have hmem : J.blowUpπ y ∈ ⨆ V : Y.affineOpens, V.1 := by
          rw [iSup_affineOpens_eq_top]
          trivial
        obtain ⟨V, hV⟩ : ∃ V : Y.affineOpens, J.blowUpπ y ∈ V.1 := by
          simpa using hmem
        have hy : y ∈ ⨆ g : J.ideal V,
            (Scheme.IdealSheafData.blowUp.chart J V g).opensRange := by
          rw [Scheme.IdealSheafData.blowUp.iSup_opensRange_chart]
          exact hV
        obtain ⟨g, hg⟩ : ∃ g : J.ideal V,
            y ∈ (Scheme.IdealSheafData.blowUp.chart J V g).opensRange := by
          simpa using hy
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, g⟩, hg⟩
    · intro i
      exact canonical_chart_piece J W0 pc hp hgen i.1 i.2
  exact hdim.smooth

/-- (JOB 3c) The projection `p : W0 ⟶ X₁` from (b) is smooth: over the chart
of `X₁` at `g ∈ J` it is the projection `Spec A[J/g][u] ⟶ Spec A[J/g]`. -/
theorem smooth_zeroSectionOpen_projection {Y X₁ W : Scheme.{u}}
    (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (W0 : W.Opens) (p : W0.toScheme ⟶ X₁)
    (hp : p ≫ f = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w)) :
    Smooth p := by
  obtain ⟨e1, he1, -⟩ := hf.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp J)
  obtain ⟨e2, he2, -⟩ := hw.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp _)
  set W0c : (centerIdeal J).blowUp.Opens := e2.hom ''ᵁ W0 with hW0cdef
  have hr1 : Set.range ⇑(W0c.ι ≫ e2.inv) ⊆ Set.range ⇑W0.ι := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    have hx : x.1 ∈ e2.hom '' W0.1 := x.2
    obtain ⟨w, hw, hwx⟩ := hx
    exact ⟨⟨w, hw⟩, by
      show w = e2.inv x.1
      rw [← hwx]
      simp⟩
  have hr2 : Set.range ⇑(W0.ι ≫ e2.hom) ⊆ Set.range ⇑W0c.ι := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨e2.hom (W0.ι x), ⟨W0.ι x, x.2, rfl⟩⟩, rfl⟩
  let l1 : W0c.toScheme ⟶ W0.toScheme := IsOpenImmersion.lift W0.ι (W0c.ι ≫ e2.inv) hr1
  let l2 : W0.toScheme ⟶ W0c.toScheme := IsOpenImmersion.lift W0c.ι (W0.ι ≫ e2.hom) hr2
  have hl1 : l1 ≫ W0.ι = W0c.ι ≫ e2.inv := IsOpenImmersion.lift_fac _ _ _
  have hl2 : l2 ≫ W0c.ι = W0.ι ≫ e2.hom := IsOpenImmersion.lift_fac _ _ _
  have hl12 : l1 ≫ l2 = 𝟙 W0c.toScheme := by
    have h1 : l1 ≫ l2 = IsOpenImmersion.lift W0c.ι W0c.ι (Set.Subset.refl _) :=
      IsOpenImmersion.lift_uniq _ _ _ _ (by
        rw [Category.assoc, hl2, ← Category.assoc, hl1]; simp)
    have h2 : (𝟙 W0c.toScheme) = IsOpenImmersion.lift W0c.ι W0c.ι (Set.Subset.refl _) :=
      IsOpenImmersion.lift_uniq _ _ _ _ (by simp)
    rw [h1, ← h2]
  have hl21 : l2 ≫ l1 = 𝟙 W0.toScheme := by
    have h1 : l2 ≫ l1 = IsOpenImmersion.lift W0.ι W0.ι (Set.Subset.refl _) :=
      IsOpenImmersion.lift_uniq _ _ _ _ (by
        rw [Category.assoc, hl1, ← Category.assoc, hl2]; simp)
    have h2 : (𝟙 W0.toScheme) = IsOpenImmersion.lift W0.ι W0.ι (Set.Subset.refl _) :=
      IsOpenImmersion.lift_uniq _ _ _ _ (by simp)
    rw [h1, ← h2]
  let pc : W0c.toScheme ⟶ J.blowUp := l1 ≫ p ≫ e1.hom
  have hIw : W0c.ι ≫ (centerIdeal J).blowUpπ = l1 ≫ W0.ι ≫ w := by
    rw [← he2]
    simp only [← Category.assoc, hl1]
    simp
  have hpc : pc ≫ J.blowUpπ =
      W0c.ι ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y) := by
    calc pc ≫ J.blowUpπ = l1 ≫ p ≫ (e1.hom ≫ J.blowUpπ) := by
          simp only [pc, Category.assoc]
      _ = l1 ≫ W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) := by
          rw [he1, hp]
      _ = W0c.ι ≫ (centerIdeal J).blowUpπ ≫ (AffineSpace PUnit Y ↘ Y) := by
          simp only [← Category.assoc]
          rw [hIw]
          simp only [Category.assoc]
  have hgenc : (J.comap (AffineSpace PUnit Y ↘ Y)).comap
        (W0c.ι ≫ (centerIdeal J).blowUpπ) =
      (centerIdeal J).comap (W0c.ι ≫ (centerIdeal J).blowUpπ) := by
    rw [hIw, Scheme.IdealSheafData.comap_comp _ l1 (W0.ι ≫ w),
      Scheme.IdealSheafData.comap_comp _ l1 (W0.ι ≫ w), hgen]
  have hpc_smooth : Smooth pc :=
    smooth_zeroSectionOpen_projection_canonical J W0c pc hpc hgenc
  have hp_eq : p = l2 ≫ pc ≫ e1.inv := by
    simp only [pc, ← Category.assoc, hl21]
    simp
  rw [hp_eq]
  haveI := hpc_smooth
  infer_instance

end HodgeAtoms

end
