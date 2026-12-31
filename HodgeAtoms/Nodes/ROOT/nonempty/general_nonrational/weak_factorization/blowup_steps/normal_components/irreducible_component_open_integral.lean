module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Identification
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Resolution.Algebraic.Smooth.GeometricallyReduced
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Hironaka.Scheme.IdealSheaf.Order.Exceptional
import Hironaka.Scheme.BlowUp.InvertibleSheaf

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData

universe u

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral"]
theorem irreducible_component_open_integral
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (hnormal : ∀ x : X,
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∀ (T : Set X) (hT : T ∈ irreducibleComponents X),
      IsOpen T ∧
        AlgebraicGeometry.IsIntegral
          ((Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨T, isClosed_of_mem_irreducibleComponents T hT⟩).subscheme) ∧
        ∀ x :
          (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨T, isClosed_of_mem_irreducibleComponents T hT⟩).subscheme,
          IsDomain (((Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨T, isClosed_of_mem_irreducibleComponents T hT⟩).subscheme).presheaf.stalk x) ∧
            IsIntegrallyClosed (((Scheme.IdealSheafData.vanishingIdeal
              (X := X) ⟨T, isClosed_of_mem_irreducibleComponents T hT⟩).subscheme).presheaf.stalk x) := by
  classical
  have hstalkred : ∀ x, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have : IsDomain (X.presheaf.stalk x) := (hnormal x).1
    infer_instance
  have hredX : AlgebraicGeometry.IsReduced X := by
    have : ∀ x, _root_.IsReduced (X.presheaf.stalk x) := hstalkred
    exact isReduced_of_isReduced_stalk X
  have : AlgebraicGeometry.IsReduced X := hredX
  have hstalk_bot : ∀ {η : X} (W : Set X) {x : X}, W ∈ irreducibleComponents X →
      IsGenericPoint η W → η ⤳ x →
        (stalkIdeal (vanishingIdeal (Closeds.closure {η}))) x = ⊥ := by
    intro η W x hW hη hηx
    have : IsDomain (X.presheaf.stalk x) := (hnormal x).1
    have hgen : η ∈ (⊥ : X.IdealSheafData).support.genericPoints :=
      AlgebraicGeometry.mem_genericPoints_of_isGenericPoint_of_mem hW hη
        (⊥ : X.IdealSheafData).support (by
        rw [support_bot]
        trivial)
    have hmem := Hironaka.Sequence.stalkIdeal_vanishingIdeal_mem_minimalPrimes
      (E := (⊥ : X.IdealSheafData)) hgen hηx
    rw [AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_bot] at hmem
    have hmin' : Minimal (fun q : Ideal (X.presheaf.stalk x) =>
        q.IsPrime ∧ (⊥ : Ideal (X.presheaf.stalk x)) ≤ q)
        ((stalkIdeal (vanishingIdeal (Closeds.closure {η}))) x) := hmem
    exact le_bot_iff.mp (hmin'.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le)
  have hcomponents_eq : ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ hmeet
    obtain ⟨x, hx₁, hx₂⟩ := hmeet
    have : IsDomain (X.presheaf.stalk x) := (hnormal x).1
    have hirr₁ : IsIrreducible C₁ := hC₁.1
    have hirr₂ : IsIrreducible C₂ := hC₂.1
    have hη₁ := hirr₁.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C₁ hC₁)
    have hη₂ := hirr₂.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C₂ hC₂)
    have hs₁ := hη₁.specializes hx₁
    have hs₂ := hη₂.specializes hx₂
    have hstalk₁ := hstalk_bot C₁ hC₁ hη₁ hs₁
    have hstalk₂ := hstalk_bot C₂ hC₂ hη₂ hs₂
    have hηeq := Hironaka.Sequence.eq_of_stalkIdeal_vanishingIdeal_closure_eq hs₁ hs₂
      (hstalk₁.trans hstalk₂.symm)
    calc
      C₁ = closure {hirr₁.genericPoint} := hη₁.def.symm
      _ = closure {hirr₂.genericPoint} := by rw [hηeq]
      _ = C₂ := hη₂.def
  have hTopen : ∀ T : Set X, ∀ hT : T ∈ irreducibleComponents X, IsOpen T := by
    intro T hT
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
    let V : X.Opens := U.1
    have hVaff : IsAffineOpen V := U.2
    let hNoetherianRing : IsNoetherianRing Γ(X, V) :=
      IsLocallyNoetherian.component_noetherian U
    let hNoetherianSpace : NoetherianSpace (↥(V : Set X)) :=
      noetherianSpace_of_isAffineOpen V hVaff
    let f : (↥(V : Set X)) → X := fun y => y.1
    have hf : Topology.IsOpenEmbedding f := V.isOpen.isOpenEmbedding_subtypeVal
    let y : ↥(V : Set X) := ⟨x, hxU⟩
    have hD : f ⁻¹' T ∈ irreducibleComponents (↥(V : Set X)) :=
      preimage_mem_irreducibleComponents hT hf ⟨x, hx, ⟨y, rfl⟩⟩
    have hlocal_eq : ∀ D₁ ∈ irreducibleComponents (↥(V : Set X)),
        ∀ D₂ ∈ irreducibleComponents (↥(V : Set X)),
        (D₁ ∩ D₂).Nonempty → D₁ = D₂ := by
      intro D₁ hD₁ D₂ hD₂ hmeet
      obtain ⟨C₁, hC₁, hD₁eq⟩ :=
        Hironaka.Resolution.exists_eq_preimage_of_mem_irreducibleComponents hf hD₁
      obtain ⟨C₂, hC₂, hD₂eq⟩ :=
        Hironaka.Resolution.exists_eq_preimage_of_mem_irreducibleComponents hf hD₂
      obtain ⟨z, hz₁, hz₂⟩ := hmeet
      have hC1z : f z ∈ C₁ := by
        have hz₁' : z ∈ f ⁻¹' C₁ := by simpa [hD₁eq] using hz₁
        exact hz₁'
      have hC2z : f z ∈ C₂ := by
        have hz₂' : z ∈ f ⁻¹' C₂ := by simpa [hD₂eq] using hz₂
        exact hz₂'
      have hCeq : C₁ = C₂ := hcomponents_eq C₁ hC₁ C₂ hC₂ ⟨f z, hC1z, hC2z⟩
      calc
        D₁ = f ⁻¹' C₁ := hD₁eq
        _ = f ⁻¹' C₂ := congrArg (fun s : Set X => f ⁻¹' s) hCeq
        _ = D₂ := hD₂eq.symm
    have hyT : y ∈ f ⁻¹' T := by
      change f y ∈ T
      simpa [f, y] using hx
    have hD_eq : f ⁻¹' T = irreducibleComponent y :=
      hlocal_eq (f ⁻¹' T) hD (irreducibleComponent y)
        (irreducibleComponent_mem_irreducibleComponents y)
        ⟨y, hyT, mem_irreducibleComponent⟩
    have hDopen : IsOpen (f ⁻¹' T) := by
      rw [hD_eq]
      exact Hironaka.Resolution.isOpen_irreducibleComponent_of_inter_nonempty_imp_eq
        hlocal_eq y
    have himage_open : IsOpen (f '' (f ⁻¹' T)) :=
      hf.isOpen_iff_image_isOpen.mp hDopen
    have hximage : x ∈ f '' (f ⁻¹' T) := ⟨y, hyT, rfl⟩
    have himage_nhds := himage_open.mem_nhds hximage
    exact Filter.mem_of_superset himage_nhds (by
      rintro z ⟨w, hw, rfl⟩
      exact hw)
  intro T hT
  have hTclosed : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
  have hTopen' : IsOpen T := hTopen T hT
  let Z : Closeds X := ⟨T, hTclosed⟩
  let I : X.IdealSheafData := vanishingIdeal Z
  change IsOpen T ∧ AlgebraicGeometry.IsIntegral I.subscheme ∧
    ∀ y : I.subscheme, IsDomain (I.subscheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (I.subscheme.presheaf.stalk y)
  have hsupport : I.support = Z := Hironaka.Sequence.support_vanishingIdeal_eq Z
  have hrad : I.radical = I := by
    rw [← vanishingIdeal_support, hsupport]
  have hYred : AlgebraicGeometry.IsReduced I.subscheme :=
    Hironaka.Smooth.isReduced_subscheme_of_radical_eq_self I hrad
  let η := hT.1.genericPoint
  have hηT := hT.1.isGenericPoint_genericPoint hTclosed
  have hηsupport : IsGenericPoint η (I.support : Set X) := by
    rw [hsupport]
    exact hηT
  have hYirr : IrreducibleSpace I.subscheme :=
    irreducibleSpace_subscheme_of_isGenericPoint I hηsupport
  let hYreducedInstance : AlgebraicGeometry.IsReduced I.subscheme := hYred
  let hYirreducibleInstance : IrreducibleSpace I.subscheme := hYirr
  have hYintegral : AlgebraicGeometry.IsIntegral I.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced I.subscheme
  have hopenRange : IsOpen (Set.range I.subschemeι) := by
    rw [range_subschemeι, hsupport]
    exact hTopen'
  have hImm : IsOpenImmersion I.subschemeι :=
    Hironaka.Resolution.isOpenImmersion_of_isClosedImmersion_of_isOpen_range
      I.subschemeι hopenRange
  refine ⟨hTopen', hYintegral, ?_⟩
  intro y
  have hstalkIso : IsIso (Scheme.Hom.stalkMap I.subschemeι y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp hImm).2 y
  let e : X.presheaf.stalk (I.subschemeι y) ≃+* I.subscheme.presheaf.stalk y :=
    RingEquiv.ofBijective (Scheme.Hom.stalkMap I.subschemeι y).hom
      (ConcreteCategory.bijective_of_isIso (Scheme.Hom.stalkMap I.subschemeι y))
  refine ⟨?_, ?_⟩
  · exact (e.toMulEquiv.isDomain_iff).mp (hnormal (I.subschemeι y)).1
  · let hXstalkIntegrallyClosed : IsIntegrallyClosed (X.presheaf.stalk (I.subschemeι y)) :=
      (hnormal (I.subschemeι y)).2
    exact IsIntegrallyClosed.of_equiv e
