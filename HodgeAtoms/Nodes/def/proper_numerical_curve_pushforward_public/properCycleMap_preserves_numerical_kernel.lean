module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.finite_dominant_curve_euler_degree_pullback
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward


/-- The native proper cycle map preserves the common kernel of the existing line-bundle degree
pairings, by the projection formula. -/
@[blueprint "change.dc7ac2d6df0fd8255ff650e2"]
theorem properCycleMap_preserves_numerical_kernel
    {K : Type*} [Field K] {V W : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w] (f : V ⟶ W) [IsProper f]
    (hbase : f ≫ w = v) (z : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V)
    (hz : z ∈ ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v L).ker) :
    (⟨AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) z.1,
      properCycleMap_support f hbase z⟩ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W) ∈
      ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W, (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w L).ker := by
  classical
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace w
  let pushHom :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W :=
    { toFun := fun z => ⟨
        AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1,
        properCycleMap_support f hbase z⟩
      map_zero' := by
        apply Subtype.ext
        ext y
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map]
      map_add' := by
        intro z₁ z₂
        apply Subtype.ext
        exact AlgebraicGeometry.AlgebraicCycle.map_add f
          (fun x : V => Order.height x) (fun y : W => Order.height y) z₁.1 z₂.1 }
  have hsingle_val : ∀ {X : Scheme} [CompactSpace X] (a : {p : X // Order.height p = 1}) (p' : X),
      ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence X).symm
        (Finsupp.single a 1)).1 p' = if p' = a.1 then 1 else 0 := by
    intro X _ a p'
    simp only [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence,
      LinearEquiv.symm_symm]
    erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    change (Function.locallyFinsuppWithin.single a.1 (1 : ℤ)) p' = _
    rw [Function.locallyFinsuppWithin.single_apply]
  have hbasis_rep : ∀ {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K)) [IsProper s]
      (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (a : {p : X // Order.height p = 1}),
      let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
      ∃ (C : Scheme) (_ : C.Over (Spec (CommRingCat.of K))) (_ : C.IsCurveOver K)
        (i : C ⟶ X), IsClosedImmersion i ∧ i ≫ s = (C ↘ Spec (CommRingCat.of K)) ∧
          i (genericPoint C) = a.1 ∧
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing s M
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence X).symm
              (Finsupp.single a 1)) =
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M).eulerDegree K := by
    intro X s _ M a
    let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    let rep :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative
        s a.1 a.2
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec rep)))
    refine ⟨Classical.choose rep, Classical.choose (Classical.choose_spec rep),
      Classical.choose (Classical.choose_spec (Classical.choose_spec rep)),
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec rep))), h1, h2, h3, ?_⟩
    simp [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq,
      FreeAddCommGroup.lift_apply_of]
  have hbasis : ∀ (M : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
      (a : {x : V // Order.height x = 1}),
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M
        (pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single a 1))) =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single a 1)) := by
    intro M a
    obtain ⟨C, hCO, hCC, i, hic, hiv, higen, hvalV⟩ :=
      hbasis_rep v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) a
    rw [hvalV]
    let x : V := a.1
    let y : W := f.base x
    let g_W : C ⟶ W := i ≫ f
    have hgW_over : g_W ≫ w = C ↘ Spec (CommRingCat.of K) := by
      dsimp only [g_W]
      rw [Category.assoc, hbase, hiv]
    have hgW_proper : IsProper g_W := inferInstanceAs (IsProper (i ≫ f))
    have : AlgebraicGeometry.IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    let x0 : C := genericPoint C
    have hgen : IsGenericPoint x0 (Set.univ : Set C) := genericPoint_spec C
    have hx0 : Order.height x0 = 1 := by
      have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton x0
      rw [hgen.def, (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq,
        Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := K)] at h
      exact_mod_cast h
    have hyle : Order.height y ≤ 1 :=
      a.2 ▸ SpecializingMap.height_apply_le_height f.isClosedMap.specializingMap x
    have hker : ∀ {Z : Scheme} (j : Z ⟶ W) [IsClosedImmersion j],
        (∀ c, g_W c ∈ Set.range j) → j.ker ≤ g_W.ker := by
      intro Z j _ hr U s hs
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hs ⊢
      rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
      ext c
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hc
      obtain ⟨z₀, hz₀⟩ := hr c
      have hzm : z₀ ∈ j ⁻¹ᵁ W.basicOpen s := by
        change j z₀ ∈ W.basicOpen s
        rw [hz₀]
        exact hc
      rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero] at hzm
      exact hzm
    have hpush_eval : ∀ y' : W,
        (pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single a 1))).1 y' =
        if y' = y ∧ Order.height y = 1 then (f.residueDegree x : ℤ) else 0 := by
      intro y'
      change (∑ᶠ x' ∈ f.base ⁻¹' {y'},
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single a 1)).1 x' *
        (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x)
          (fun y : W => Order.height y) x' : ℤ)) = _
      rw [finsum_eq_single _ x]
      · by_cases hy' : y' = y
        · subst hy'
          have hxmem : x ∈ f.base ⁻¹' {y} := rfl
          have h1 : ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
              (Finsupp.single a 1)).1 x = 1 := by
            simpa [x] using hsingle_val a x
          have hx1 : Order.height x = 1 := a.2
          simp only [hxmem, finsum_true, h1, one_mul, true_and, AlgebraicCycle.mapCoeff, hx1]
          by_cases hy1 : Order.height y = 1
          · simp [y, hy1]
          · have hy1' : (1 : ℕ∞) ≠ Order.height (f x) := Ne.symm hy1
            simp [hy1, hy1']
        · have hxmem : x ∉ f.base ⁻¹' {y'} := fun h => hy' h.symm
          simp [hxmem, hy']
      · intro x' hx'
        have h0 : ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
            (Finsupp.single a 1)).1 x' = 0 := by
          simpa [x, hx'] using hsingle_val a x'
        simp [h0]
    have hpull_comp : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)).eulerDegree K =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g_W).obj M).eulerDegree K := by
      have hm : TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)) =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g_W).obj M) := by
        rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
      have h := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree K) hm
      simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using h
    rw [hpull_comp]
    by_cases hy : Order.height y = 1
    · let b : {p : W // Order.height p = 1} := ⟨y, hy⟩
      obtain ⟨D, hDO, hDC, j, hjc, hjw, hjgen, hvalW⟩ := hbasis_rep w M b
      have hpush_eq : pushHom
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
              (Finsupp.single a 1)) =
          (f.residueDegree x : ℤ) •
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence W).symm
              (Finsupp.single b 1)) := by
        apply Subtype.ext
        ext y'
        rw [hpush_eval y']
        change _ = (f.residueDegree x : ℤ) *
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence W).symm
            (Finsupp.single b 1)).1 y'
        rw [hsingle_val b y']
        by_cases h : y' = y <;> simp [h, hy, b]
      have hrange : ∀ c, g_W c ∈ Set.range j := by
        intro c
        have hgWx0 : g_W x0 = y := by
          change f.base (i.base x0) = y
          rw [higen]
        have hs : y ⤳ g_W c := hgWx0 ▸ (hgen.specializes (Set.mem_univ c)).map g_W.continuous
        exact hs.mem_closed j.isClosedEmbedding.isClosed_range ⟨genericPoint D, hjgen⟩
      let g : C ⟶ D := IsClosedImmersion.lift j g_W (hker j hrange)
      have hfac : g ≫ j = g_W := IsClosedImmersion.lift_fac j g_W (hker j hrange)
      have hgen' : g x0 = genericPoint D := by
        apply j.isClosedEmbedding.injective
        rw [hjgen, ← Scheme.Hom.comp_apply, hfac]
        change f.base (i.base x0) = y
        rw [higen]
      have hdom : IsDominant g := isDominant_iff_genericPoint_eq.mpr hgen'
      have hprop : IsProper g := by
        have : IsProper (g ≫ j) := by rw [hfac]; exact hgW_proper
        exact IsProper.of_comp g j
      have hcurveH : ∀ (X : Scheme) [X.Over (Spec (CommRingCat.of K))] [X.IsCurveOver K],
          Order.height (genericPoint X) = 1 := by
        intro X _ _
        have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton (genericPoint X)
        rw [(genericPoint_spec X).def, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq,
          Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := K)] at h
        exact_mod_cast h
      have hpt0 : ∀ c : C, c ≠ x0 → Order.height c = 0 := by
        intro c hc
        have hle : c ≤ x0 := genericPoint_specializes c
        have hnle : ¬ x0 ≤ c := fun h => hc (Specializes.antisymm hle h).eq.symm
        have hlt : c < x0 := lt_of_le_not_ge hle hnle
        have hctop : Order.height c < ⊤ :=
          lt_of_le_of_lt (Order.height_mono hle)
            (by rw [hx0]; exact_mod_cast ENat.natCast_lt_top 1)
        have h := Order.height_strictMono hlt hctop
        rw [hx0] at h
        exact Order.lt_one_iff.1 h
      have hptcl : ∀ c : C, c ≠ x0 → IsClosed ({c} : Set C) := by
        intro c hc
        have hmin : IsMin c := Order.height_eq_zero.1 (hpt0 c hc)
        rw [← closure_subset_iff_isClosed]
        intro z₀ hz₀
        have hs : c ⤳ z₀ := specializes_iff_mem_closure.2 hz₀
        exact (Specializes.antisymm (hmin (show z₀ ≤ c from hs)) hs).eq
      have hfin : ∀ Z : Set C, IsClosed Z → x0 ∉ Z → Z.Finite := by
        intro Z hZ hx0Z
        obtain ⟨S, hS, hcl, hirr, rfl⟩ :=
          TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
        refine hS.sUnion fun t ht => ?_
        obtain ⟨z₀, hz₀⟩ := QuasiSober.sober (hirr t ht) (hcl t ht)
        have hne : z₀ ≠ x0 := fun h => hx0Z ⟨t, ht, h ▸ hz₀.mem⟩
        have ht' : t = {z₀} := by rw [← hz₀.def, (hptcl z₀ hne).closure_eq]
        rw [ht']
        exact Set.finite_singleton z₀
      have hqf : LocallyQuasiFinite g := by
        refine LocallyQuasiFinite.of_finite_preimage_singleton g fun d => ?_
        by_cases hd : d = genericPoint D
        · refine (Set.finite_singleton x0).subset ?_
          intro c hc
          by_contra hne
          have hcd : g c = genericPoint D := hd ▸ hc
          have hle := SpecializingMap.height_apply_le_height
            g.isClosedMap.specializingMap c
          rw [hcd, hcurveH D, hpt0 c hne] at hle
          exact absurd hle (by norm_num)
        · refine (hfin (g ⁻¹' closure {d}) (isClosed_closure.preimage g.continuous) ?_).subset ?_
          · intro hmem
            have hs : d ⤳ g x0 := specializes_iff_mem_closure.2 hmem
            rw [hgen'] at hs
            exact hd (Specializes.antisymm hs (genericPoint_specializes d)).eq
          · intro c hc
            exact subset_closure hc
      have hfinite : IsFinite g := IsFinite.of_isProper_of_locallyQuasiFinite g
      have hover : g.IsOver (Spec (CommRingCat.of K)) := ⟨by
        rw [← hjw, ← Category.assoc, hfac]
        exact hgW_over⟩
      have hres : f.residueDegree x = g.residueDegree x0 := by
        have h1 : (i ≫ f).residueDegree x0 = f.residueDegree x := by
          rw [Scheme.Hom.residueDegree_comp,
            Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i x0, mul_one, higen]
        have h2 : (g ≫ j).residueDegree x0 = g.residueDegree x0 := by
          rw [Scheme.Hom.residueDegree_comp,
            Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks j (g x0), one_mul]
        rw [← h1, ← h2]
        exact congrArg (fun m : C ⟶ W => m.residueDegree x0) hfac.symm
      have hdeg : (g.residueDegree x0 : ℤ) =
          (Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField : ℤ) := by
        have hbij : ∀ (X : Scheme) [AlgebraicGeometry.IsIntegral X] (c : X), c = genericPoint X →
            Function.Bijective (X.residue c) := by
          rintro X _ c rfl
          exact ⟨(show X.functionField →+* _ from (X.residue (genericPoint X)).hom).injective,
            X.residue_surjective _⟩
        have hss : ∀ (d : D) (h : d = genericPoint D), Function.Bijective
            (D.presheaf.stalkSpecializes (specializes_of_eq h)) := by
          rintro _ rfl
          rw [TopCat.Presheaf.stalkSpecializes_refl]
          exact Function.bijective_id
        let a2 : Algebra (D.residueField (g x0)) (C.residueField x0) :=
          (g.residueFieldMap x0).hom.toAlgebra
        let eD : D.functionField ≃+* D.residueField (g x0) :=
          RingEquiv.ofBijective
            ((D.presheaf.stalkSpecializes (specializes_of_eq hgen')) ≫ D.residue (g x0)).hom
            ((hbij D _ hgen').comp (hss _ hgen'))
        let eC : C.functionField ≃+* C.residueField x0 :=
          RingEquiv.ofBijective (C.residue x0).hom (hbij C x0 rfl)
        let eFR : D.functionField ≃+* (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange :=
          RingEquiv.ofBijective
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.codRestrict (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange fun a => ⟨a, rfl⟩)
            ⟨fun a b hab => (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.injective (congrArg Subtype.val hab),
             fun ⟨y, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
        let eD' : (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange ≃+* D.residueField (g x0) :=
          eFR.symm.trans eD
        have hcompat : (algebraMap (D.residueField (g x0)) (C.residueField x0)).comp
            eD'.toRingHom =
            eC.toRingHom.comp (algebraMap (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField) := by
          have hφ : D.presheaf.stalkSpecializes (specializes_of_eq hgen') ≫ g.stalkMap x0 =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) := by
            rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
              Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
              Scheme.SpecMap_stalkMap_fromSpecStalk]
          ext ⟨y₀, a, rfl⟩
          have heFR : eFR.symm ⟨(AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom a, ⟨a, rfl⟩⟩ = a :=
            eFR.symm_apply_apply a
          have h := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap g x0)
            (D.presheaf.stalkSpecializes (specializes_of_eq hgen') a)
          have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap g a =
              g.stalkMap x0 (D.presheaf.stalkSpecializes (specializes_of_eq hgen') a) := by
            rw [← hφ]
            rfl
          change g.residueFieldMap x0
              (eD (eFR.symm ⟨(AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom a, ⟨a, rfl⟩⟩)) =
            C.residue x0 (AlgebraicGeometry.Scheme.Hom.functionFieldMap g a)
          rw [heFR, h2]
          exact h
        have hf := Algebra.finrank_eq_of_equiv_equiv eD' eC hcompat
        change ((Module.finrank (D.residueField (g x0)) (C.residueField x0) : ℕ) : ℤ) = _
        rw [← hf]
      have hproj := eulerDegree_pullback_finite_dominant K g
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj M)
      have hpull : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g_W).obj M).eulerDegree K =
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj M)).eulerDegree K := by
        have hm : TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g_W).obj M) =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj M)) := by
          rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hfac]
        have h := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree K) hm
        simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using h
      rw [hpush_eq, map_zsmul, hvalW, hpull, hproj, hres, hdeg, smul_eq_mul]
    · have hy0 : Order.height y = 0 := Order.lt_one_iff.1 (lt_of_le_of_ne hyle hy)
      have hmin : IsMin y := Order.height_eq_zero.1 hy0
      have hcl : IsClosed ({y} : Set W) := by
        rw [← closure_subset_iff_isClosed]
        intro z₀ hz₀
        have hs : y ⤳ z₀ := specializes_iff_mem_closure.2 hz₀
        exact (Specializes.antisymm (hmin (show z₀ ≤ y from hs)) hs).eq
      have hgy : ∀ c, g_W c = y := by
        intro c
        have hgWx0 : g_W x0 = y := by
          change f.base (i.base x0) = y
          rw [higen]
        have hs : y ⤳ g_W c := hgWx0 ▸ (hgen.specializes (Set.mem_univ c)).map g_W.continuous
        have : g_W c ∈ closure ({y} : Set W) := specializes_iff_mem_closure.1 hs
        rwa [hcl.closure_eq] at this
      have hi : IsClosedImmersion (W.fromSpecResidueField y) :=
        isClosed_singleton_iff_isClosedImmersion.1 hcl
      have hr : ∀ c, g_W c ∈ Set.range (W.fromSpecResidueField y) := by
        intro c
        rw [Scheme.range_fromSpecResidueField, hgy c]
        rfl
      have hfac := IsClosedImmersion.lift_fac (W.fromSpecResidueField y) g_W (hker _ hr)
      have hpush_zero : pushHom
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
              (Finsupp.single a 1)) = 0 := by
        apply Subtype.ext
        ext y'
        rw [hpush_eval y']
        simp [hy]
      have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g_W).obj M) = 1 := by
        have hsub : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
            (Spec (W.residueField y))) :=
          inferInstanceAs (Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
            (Spec (.of (W.residueField y)))))
        rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, ← hfac,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
          Subsingleton.elim (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
            (W.fromSpecResidueField y) (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)) 1,
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one]
      rw [hpush_zero, map_zero, ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk, hclass,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_one]
  have hproj_all : ∀ (M : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
      (g : {x : V // Order.height x = 1} →₀ ℤ),
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M
        (pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm g)) =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm g) := by
    intro M g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single a n =>
      have hsmul : Finsupp.single a n = n • (Finsupp.single a 1) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_zsmul, map_zsmul, map_zsmul, hbasis M a]
  rw [AddSubgroup.mem_iInf]
  intro M
  rw [AddMonoidHom.mem_ker]
  have hz0 : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) z = 0 :=
    AddMonoidHom.mem_ker.mp
      ((AddSubgroup.mem_iInf.mp hz) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M))
  have hkey := hproj_all M
    ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V) z)
  rw [LinearEquiv.symm_apply_apply] at hkey
  change HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M (pushHom z) = 0
  rw [hkey, hz0]


end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
