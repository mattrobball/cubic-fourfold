module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import TauCeti.RingTheory.NovikovSeries.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import Hironaka.AnalyticSpace.KSpace

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence oneCycleGroup)

universe u v

namespace HodgeAtoms

/-- Pushforward along a compatible isomorphism of proper schemes over a field induces an
energy-preserving isomorphism on effective numerical curve classes and on the associated
Novikov series rings. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.novikov_iso"]
theorem effectiveNumericalCurveClasses_novikovIso
    {k : Type u} [Field k] {Y Y' : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (f' : Y' ⟶ Spec (.of k))
    [IsProper f] [IsProper f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f)
    (R : Type v) [CommRing R] :
    ∃ eCurve : effectiveNumericalCurveClasses f ≃+ effectiveNumericalCurveClasses f',
      (letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
       letI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace f'
       ∀ (x : Y) (hx : Order.height x = 1) (hx' : Order.height (e.hom.base x) = 1)
         (hmem : QuotientAddGroup.mk'
           (⨅ L : InvertibleSheaf Y, (oneCyclePairing f L).ker)
           ((curveEquivalence Y).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
           effectiveNumericalCurveClasses f),
         (eCurve ⟨_, hmem⟩).1 =
           QuotientAddGroup.mk'
             (⨅ L' : InvertibleSheaf Y', (oneCyclePairing f' L').ker)
             ((curveEquivalence Y').symm (Finsupp.single ⟨e.hom.base x, hx'⟩ 1))) ∧
      (∀ (L' : InvertibleSheaf Y') (β : effectiveNumericalCurveClasses f),
        energyOnEffectiveNumericalClasses f' L' (eCurve β) =
          energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj L') β) ∧
      (∀ (A' : InvertibleSheaf Y'),
        ∃ Φ : TauCeti.NovikovSeries R (↥(effectiveNumericalCurveClasses f))
            (energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj A')) ≃+*
          TauCeti.NovikovSeries R (↥(effectiveNumericalCurveClasses f'))
            (energyOnEffectiveNumericalClasses f' A'),
          (∀ a β, (Φ a).coeff (eCurve β) = a.coeff β) ∧
          (∀ β r, Φ (TauCeti.NovikovSeries.single β r) =
            TauCeti.NovikovSeries.single (eCurve β) r)) := by
  classical
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  let : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace f'
  have heInv : e.inv ≫ f = f' := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  -- Homeomorphism is an order isomorphism for the specialization preorder
  let hOrderIso : Y ≃o Y' :=
    { toEquiv := e.hom.homeomorph.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : e.hom.homeomorph b ⤳ e.hom.homeomorph a := h
          have h'' := h'.map e.hom.homeomorph.symm.continuous
          rwa [e.hom.homeomorph.symm_apply_apply, e.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map e.hom.homeomorph.continuous⟩ }
  have hHeight : ∀ x : Y, Order.height (e.hom.base x) = Order.height x := fun x =>
    Order.height_orderIso hOrderIso x
  have hHeightInv : ∀ y : Y', Order.height (e.inv.base y) = Order.height y := fun y => by
    have h1 := hHeight (e.inv.base y)
    have hcomp : e.hom.base (e.inv.base y) = y := by
      change (e.inv ≫ e.hom).base y = y
      rw [e.inv_hom_id]
      rfl
    rw [hcomp] at h1
    exact h1.symm
  let ptEquiv : {x : Y // Order.height x = 1} ≃ {y : Y' // Order.height y = 1} :=
    { toFun := fun x => ⟨e.hom.base x.1, (hHeight x.1).trans x.2⟩
      invFun := fun y => ⟨e.inv.base y.1, (hHeightInv y.1).trans y.2⟩
      left_inv := fun x => Subtype.ext (by
        change (e.hom ≫ e.inv).base x.1 = x.1
        rw [e.hom_inv_id]; rfl)
      right_inv := fun y => Subtype.ext (by
        change (e.inv ≫ e.hom).base y.1 = y.1
        rw [e.inv_hom_id]; rfl) }
  let eCycle : oneCycleGroup Y ≃+ oneCycleGroup Y' :=
    (curveEquivalence Y).toAddEquiv.trans
      ((Finsupp.domCongr ptEquiv).trans (curveEquivalence Y').toAddEquiv.symm)
  have heCycle_single : ∀ (x : {x : Y // Order.height x = 1}),
      eCycle ((curveEquivalence Y).symm (Finsupp.single x 1)) =
        (curveEquivalence Y').symm (Finsupp.single (ptEquiv x) 1) := by
    intro x
    simp [eCycle]
  have heCycle_symm_single : ∀ (y : {y : Y' // Order.height y = 1}),
      eCycle.symm ((curveEquivalence Y').symm (Finsupp.single y 1)) =
        (curveEquivalence Y).symm (Finsupp.single (ptEquiv.symm y) 1) := by
    intro y
    simp [eCycle]
  -- Pairing compatibility: oneCyclePairing f' L' (eCycle z) = oneCyclePairing f (e^* L') z
  have hPair : ∀ (L' : InvertibleSheaf Y') (z : oneCycleGroup Y),
      oneCyclePairing f' L' (eCycle z) =
        oneCyclePairing f ((InvertibleSheaf.pullback e.hom).obj L') z := by
    intro L'
    have hEq : (oneCyclePairing f' L').comp eCycle.toAddMonoidHom =
        oneCyclePairing f ((InvertibleSheaf.pullback e.hom).obj L') := by
      have hU := oneCyclePairing_basis_and_unique f ((InvertibleSheaf.pullback e.hom).obj L')
      refine hU.2 _ ?_
      intro x
      change oneCyclePairing f' L' (eCycle ((curveEquivalence Y).symm (Finsupp.single x 1))) = _
      rw [heCycle_single]
      obtain ⟨C, hO, hC, i, hi, hif, higen⟩ := exists_integral_curve_representative f x.1 x.2
      let : C.Over (Spec (.of k)) := hO
      let : C.IsCurveOver k := hC
      let : IsClosedImmersion i := hi
      have h1 : oneCyclePairing f' L'
          ((curveEquivalence Y').symm (Finsupp.single (ptEquiv x) 1)) =
          ((InvertibleSheaf.pullback (i ≫ e.hom)).obj L').eulerDegree k :=
        oneCyclePairing_single_eq_eulerDegree f' L' (ptEquiv x).1 (ptEquiv x).2 C (i ≫ e.hom)
          (by rw [Category.assoc, he, hif])
          (by change e.hom.base (i.base (genericPoint C)) = e.hom.base x.1; rw [higen])
      have h2 : oneCyclePairing f ((InvertibleSheaf.pullback e.hom).obj L')
          ((curveEquivalence Y).symm (Finsupp.single x 1)) =
          ((InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback e.hom).obj L')).eulerDegree k :=
        oneCyclePairing_single_eq_eulerDegree f ((InvertibleSheaf.pullback e.hom).obj L') x.1 x.2
          C i hif higen
      have h3 : ((InvertibleSheaf.pullback (i ≫ e.hom)).obj L').eulerDegree k =
          ((InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback e.hom).obj L')).eulerDegree k := by
        rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
          ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
          ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
      rw [h1, h3, ← h2]
      simp [oneCyclePairing_eq, FreeAddCommGroup.lift_apply_of]
    intro z
    exact DFunLike.congr_fun hEq z
  -- Similarly for e.inv
  have hPairInv : ∀ (L : InvertibleSheaf Y) (z : oneCycleGroup Y'),
      oneCyclePairing f L (eCycle.symm z) =
        oneCyclePairing f' ((InvertibleSheaf.pullback e.inv).obj L) z := by
    intro L z
    have hLiso : LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj
        ((InvertibleSheaf.pullback e.inv).obj L)) = LineBundleClass.mk L := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]
    have hPairEq : oneCyclePairing f
        ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback e.inv).obj L)) =
        oneCyclePairing f L := by
      have hU := oneCyclePairing_basis_and_unique f L
      refine hU.2 _ (fun x => ?_)
      obtain ⟨C, hO, hC, i, hi, hif, higen⟩ := exists_integral_curve_representative f x.1 x.2
      let : C.Over (Spec (.of k)) := hO
      let : C.IsCurveOver k := hC
      let : IsClosedImmersion i := hi
      have h1 := oneCyclePairing_single_eq_eulerDegree f
        ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback e.inv).obj L))
        x.1 x.2 C i hif higen
      have h2 := oneCyclePairing_single_eq_eulerDegree f L x.1 x.2 C i hif higen
      have h3 : ((InvertibleSheaf.pullback i).obj
            ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback e.inv).obj L))).eulerDegree k =
          ((InvertibleSheaf.pullback i).obj L).eulerDegree k := by
        rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
          ← LineBundleClass.pullback_mk i, ← LineBundleClass.pullback_mk i, hLiso]
      rw [h1, h3, ← h2]
      simp [oneCyclePairing_eq, FreeAddCommGroup.lift_apply_of]
    have hstep := hPair ((InvertibleSheaf.pullback e.inv).obj L) (eCycle.symm z)
    rw [eCycle.apply_symm_apply, hPairEq] at hstep
    exact hstep.symm
  -- Kernel identification
  let K : AddSubgroup (oneCycleGroup Y) :=
    ⨅ L : InvertibleSheaf Y, (oneCyclePairing f L).ker
  let K' : AddSubgroup (oneCycleGroup Y') :=
    ⨅ L' : InvertibleSheaf Y', (oneCyclePairing f' L').ker
  have hK_map : ∀ z ∈ K, eCycle z ∈ K' := by
    intro z hz
    rw [AddSubgroup.mem_iInf] at hz ⊢
    intro L'
    change oneCyclePairing f' L' (eCycle z) = 0
    rw [hPair]
    exact hz ((InvertibleSheaf.pullback e.hom).obj L')
  have hK'_map : ∀ z ∈ K', eCycle.symm z ∈ K := by
    intro z hz
    rw [AddSubgroup.mem_iInf] at hz ⊢
    intro L
    change oneCyclePairing f L (eCycle.symm z) = 0
    rw [hPairInv]
    exact hz ((InvertibleSheaf.pullback e.inv).obj L)
  let qFwd : (oneCycleGroup Y ⧸ K) →+ (oneCycleGroup Y' ⧸ K') :=
    QuotientAddGroup.map K K' eCycle.toAddMonoidHom (fun z hz => hK_map z hz)
  let qBwd : (oneCycleGroup Y' ⧸ K') →+ (oneCycleGroup Y ⧸ K) :=
    QuotientAddGroup.map K' K eCycle.symm.toAddMonoidHom (fun z hz => hK'_map z hz)
  let qEquiv : (oneCycleGroup Y ⧸ K) ≃+ (oneCycleGroup Y' ⧸ K') :=
    { toFun := qFwd
      invFun := qBwd
      left_inv := fun x => by
        induction x using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk' K (eCycle.symm (eCycle z)) = QuotientAddGroup.mk' K z
          simp
      right_inv := fun x => by
        induction x using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk' K' (eCycle (eCycle.symm z)) = QuotientAddGroup.mk' K' z
          simp
      map_add' := qFwd.map_add }
  have hqEquiv_mk : ∀ z : oneCycleGroup Y,
      qEquiv (QuotientAddGroup.mk' K z) = QuotientAddGroup.mk' K' (eCycle z) := fun _ => rfl
  have hqEquiv_symm_mk : ∀ z : oneCycleGroup Y',
      qEquiv.symm (QuotientAddGroup.mk' K' z) = QuotientAddGroup.mk' K (eCycle.symm z) := fun _ => rfl
  -- Effective submonoid preservation
  have hEffFwd : ∀ a ∈ effectiveNumericalCurveClasses f,
      qEquiv a ∈ effectiveNumericalCurveClasses f' := by
    intro a ha
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at ha
    induction ha using AddSubmonoid.closure_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      have hx1 : Order.height x.1 = 1 := by
        obtain ⟨n, hh, hn⟩ := mem_pointsOfDimension.mp x.2
        have hn' : n = 1 := Int.ofNat.inj hn
        simpa [hn'] using hh
      have hx'dim : e.hom.base x.1 ∈ pointsOfDimension Y' 1 := by
        rw [mem_pointsOfDimension]
        exact ⟨1, (hHeight x.1).trans hx1, rfl⟩
      rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
      refine AddSubmonoid.subset_closure ⟨⟨e.hom.base x.1, hx'dim⟩, ?_⟩
      dsimp only
      rw [hqEquiv_mk, heCycle_single]
      rfl
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
  have hEffBwd : ∀ b ∈ effectiveNumericalCurveClasses f',
      qEquiv.symm b ∈ effectiveNumericalCurveClasses f := by
    intro b hb
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem _ hy =>
      obtain ⟨y, rfl⟩ := hy
      have hy1 : Order.height y.1 = 1 := by
        obtain ⟨n, hh, hn⟩ := mem_pointsOfDimension.mp y.2
        have hn' : n = 1 := Int.ofNat.inj hn
        simpa [hn'] using hh
      have hy'dim : e.inv.base y.1 ∈ pointsOfDimension Y 1 := by
        rw [mem_pointsOfDimension]
        exact ⟨1, (hHeightInv y.1).trans hy1, rfl⟩
      rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
      refine AddSubmonoid.subset_closure ⟨⟨e.inv.base y.1, hy'dim⟩, ?_⟩
      dsimp only
      rw [hqEquiv_symm_mk, heCycle_symm_single]
      rfl
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
  let eCurve : effectiveNumericalCurveClasses f ≃+ effectiveNumericalCurveClasses f' :=
    { toFun := fun β => ⟨qEquiv β.1, hEffFwd β.1 β.2⟩
      invFun := fun β' => ⟨qEquiv.symm β'.1, hEffBwd β'.1 β'.2⟩
      left_inv := fun β => Subtype.ext (qEquiv.symm_apply_apply β.1)
      right_inv := fun β' => Subtype.ext (qEquiv.apply_symm_apply β'.1)
      map_add' := fun a b => Subtype.ext (map_add qEquiv a.1 b.1) }
  have hEnergy : ∀ (L' : InvertibleSheaf Y') (β : effectiveNumericalCurveClasses f),
      energyOnEffectiveNumericalClasses f' L' (eCurve β) =
        energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj L') β := by
    intro L' β
    change ((degreeOnNumericalQuotient f' L' (qEquiv β.1) : ℤ) : ℝ) =
      ((degreeOnNumericalQuotient f ((InvertibleSheaf.pullback e.hom).obj L') β.1 : ℤ) : ℝ)
    congr 1
    rcases β with ⟨a, ha⟩
    induction a using QuotientAddGroup.induction_on with
    | H z =>
      change degreeOnNumericalQuotient f' L' (QuotientAddGroup.mk' K' (eCycle z)) =
        degreeOnNumericalQuotient f ((InvertibleSheaf.pullback e.hom).obj L')
          (QuotientAddGroup.mk' K z)
      exact hPair L' z
  refine ⟨eCurve, ?_, hEnergy, ?_⟩
  · intro x hx hx' hmem
    change qEquiv (QuotientAddGroup.mk' K ((curveEquivalence Y).symm (Finsupp.single ⟨x, hx⟩ 1))) = _
    rw [hqEquiv_mk, heCycle_single]
    rfl
  · intro A'
    have hE1 : ∃ c > (0 : ℝ), ∀ β : effectiveNumericalCurveClasses f,
        energyOnEffectiveNumericalClasses f' A' (eCurve β) =
          c * energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj A') β :=
      ⟨1, one_pos, fun β => by rw [one_mul, hEnergy A' β]⟩
    have hE2 : ∃ c > (0 : ℝ), ∀ β' : effectiveNumericalCurveClasses f',
        energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj A') (eCurve.symm β') =
          c * energyOnEffectiveNumericalClasses f' A' β' :=
      ⟨1, one_pos, fun β' => by
        rw [one_mul, ← hEnergy A' (eCurve.symm β'), eCurve.apply_symm_apply]⟩
    let fwd := TauCeti.NovikovSeries.mapRingHom (RingHom.id R) eCurve.toAddMonoidHom hE1
    let bwd := TauCeti.NovikovSeries.mapRingHom (RingHom.id R) eCurve.symm.toAddMonoidHom hE2
    have hfwd_eq : ∀ a, fwd a =
        TauCeti.NovikovSeries.map ((RingHom.id R : R →+* R) : R →+ R) eCurve.toAddMonoidHom hE1 a :=
      fun a => TauCeti.NovikovSeries.mapRingHom_apply (RingHom.id R) eCurve.toAddMonoidHom hE1 a
    have hbwd_eq : ∀ a, bwd a =
        TauCeti.NovikovSeries.map ((RingHom.id R : R →+* R) : R →+ R) eCurve.symm.toAddMonoidHom hE2 a :=
      fun a => TauCeti.NovikovSeries.mapRingHom_apply (RingHom.id R) eCurve.symm.toAddMonoidHom hE2 a
    have hfwd_coeff : ∀ a β, (fwd a).coeff (eCurve β) = a.coeff β := fun a β => by
      rw [hfwd_eq]
      exact TauCeti.NovikovSeries.coeff_map_of_injective ((RingHom.id R : R →+* R) : R →+ R)
        eCurve.toAddMonoidHom hE1 eCurve.injective a β
    have hbwd_coeff : ∀ a β', (bwd a).coeff (eCurve.symm β') = a.coeff β' := fun a β' => by
      rw [hbwd_eq]
      exact TauCeti.NovikovSeries.coeff_map_of_injective ((RingHom.id R : R →+* R) : R →+ R)
        eCurve.symm.toAddMonoidHom hE2 eCurve.symm.injective a β'
    let Φ : TauCeti.NovikovSeries R (↥(effectiveNumericalCurveClasses f))
        (energyOnEffectiveNumericalClasses f ((InvertibleSheaf.pullback e.hom).obj A')) ≃+*
      TauCeti.NovikovSeries R (↥(effectiveNumericalCurveClasses f'))
        (energyOnEffectiveNumericalClasses f' A') :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun a => by
          ext β
          simpa using (hbwd_coeff (fwd a) (eCurve β)).trans (hfwd_coeff a β)
        right_inv := fun a => by
          ext β'
          simpa using (hfwd_coeff (bwd a) (eCurve.symm β')).trans (hbwd_coeff a β')
        map_mul' := fwd.map_mul
        map_add' := fwd.map_add }
    refine ⟨Φ, hfwd_coeff, fun β r => ?_⟩
    change fwd (TauCeti.NovikovSeries.single β r) = _
    rw [hfwd_eq]
    exact TauCeti.NovikovSeries.map_single ((RingHom.id R : R →+* R) : R →+ R) eCurve.toAddMonoidHom hE1 β r

end HodgeAtoms
