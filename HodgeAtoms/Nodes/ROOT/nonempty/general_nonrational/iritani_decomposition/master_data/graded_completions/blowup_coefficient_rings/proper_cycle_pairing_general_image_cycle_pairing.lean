module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.finite_dominant_curve_euler_degree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- For a morphism from a curve over a field to a proper scheme over the field, the degree
pairing of an invertible sheaf with the image cycle is the Euler degree of the pulled-back
sheaf. This is the general-field form of
`curveImageCyclePairing` (stated over the complex numbers). -/
@[blueprint "proper_cycle_pairing_general_image_cycle_pairing"]
theorem properCyclePairing_generalImageCyclePairing
    {k : Type u} [Field k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [C.IsCurveOver k] [IsProper (Y ↘ Spec (.of k))] [AlgebraicGeometry.IsNoetherian C]
    (g : C ⟶ Y) (hg : g ≫ (Y ↘ Spec (.of k)) = (C ↘ Spec (.of k)))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
      (Y ↘ Spec (.of k)) L
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle g) =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj L).eulerDegree k := by
  classical
  let f := Y ↘ Spec (.of k)
  have hgP : IsProper g := by
    have : IsProper (g ≫ f) := by
      change IsProper (g ≫ (Y ↘ Spec (.of k)))
      rw [hg]
      infer_instance
    exact IsProper.of_comp g f
  let x0 : C := genericPoint C
  let y : Y := g x0
  have hgen : IsGenericPoint x0 (Set.univ : Set C) := genericPoint_spec C
  have hx0 : Order.height x0 = 1 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton x0
    rw [hgen.def, (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k)] at h
    exact_mod_cast h
  have hyle : Order.height y ≤ 1 :=
    hx0 ▸ SpecializingMap.height_apply_le_height g.isClosedMap.specializingMap x0
  have hcomp : ∀ x : C, closure {x} ∈ irreducibleComponents C → x = x0 := by
    intro x hx
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hx
    exact IsGenericPoint.eq (x := x) hx hgen
  have hcoef : ∀ y' : Y, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle g).1 y' =
      if y' = y ∧ Order.height y = 1 then (g.residueDegree x0 : ℤ) else 0 := by
    intro y'
    rw [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_apply]
    split_ifs with h
    · obtain ⟨rfl, h1⟩ := h
      have hS : {x : C | g x = y ∧ closure {x} ∈ irreducibleComponents C ∧
          Order.height x = 1 ∧ Order.height (g x) = 1} = {x0} := by
        ext x
        constructor
        · rintro ⟨-, hc, -, -⟩
          exact hcomp x hc
        · rintro rfl
          refine ⟨rfl, ?_, hx0, h1⟩
          rw [hgen.def, irreducibleComponents_eq_singleton]
          rfl
      rw [hS, finsum_mem_singleton]
    · have hS : {x : C | g x = y' ∧ closure {x} ∈ irreducibleComponents C ∧
          Order.height x = 1 ∧ Order.height (g x) = 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxy, hc, -, h2⟩
        obtain rfl := hcomp x hc
        exact h ⟨hxy.symm, h2⟩
      rw [hS, finsum_mem_empty]
  have hker : ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i],
      (∀ x, g x ∈ Set.range i) → i.ker ≤ g.ker := by
    intro Z i _ hr U s hs
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hs ⊢
    rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨z, hz⟩ := hr x
    have hzm : z ∈ i ⁻¹ᵁ Y.basicOpen s := by
      change i z ∈ Y.basicOpen s
      rw [hz]
      exact hx
    rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero] at hzm
    exact hzm
  have hcurveH : ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k],
      Order.height (genericPoint X) = 1 := by
    intro X _ _
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton (genericPoint X)
    rw [(genericPoint_spec X).def, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k)] at h
    exact_mod_cast h
  have hpt0 : ∀ x : C, x ≠ x0 → Order.height x = 0 := by
    intro x hx
    have hle : x ≤ x0 := genericPoint_specializes x
    have hnle : ¬ x0 ≤ x := fun h => hx (Specializes.antisymm hle h).eq.symm
    have hlt : x < x0 := lt_of_le_not_ge hle hnle
    have hxtop : Order.height x < ⊤ :=
      lt_of_le_of_lt (Order.height_mono hle) (by rw [hx0]; exact_mod_cast ENat.natCast_lt_top 1)
    have h := Order.height_strictMono hlt hxtop
    rw [hx0] at h
    exact Order.lt_one_iff.1 h
  have hptcl : ∀ x : C, x ≠ x0 → IsClosed ({x} : Set C) := by
    intro x hx
    have hmin : IsMin x := Order.height_eq_zero.1 (hpt0 x hx)
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hs : x ⤳ z := specializes_iff_mem_closure.2 hz
    exact (Specializes.antisymm (hmin (show z ≤ x from hs)) hs).eq
  have hfin : ∀ Z : Set C, IsClosed Z → x0 ∉ Z → Z.Finite := by
    intro Z hZ hx
    obtain ⟨S, hS, hcl, hirr, rfl⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
    refine hS.sUnion fun t ht => ?_
    obtain ⟨z, hz⟩ := QuasiSober.sober (hirr t ht) (hcl t ht)
    have hne : z ≠ x0 := fun h => hx ⟨t, ht, h ▸ hz.mem⟩
    have ht' : t = {z} := by rw [← hz.def, (hptcl z hne).closure_eq]
    rw [ht']
    exact Set.finite_singleton z
  by_cases hy : Order.height y = 1
  · have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
    let ι0 : {x : Y // Order.height x = 1} := ⟨y, hy⟩
    have hsingle : ∀ y' : Y, ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y).symm (Finsupp.single ι0 1)).1 y' =
        if y' = y then 1 else 0 := by
      intro y'
      simp only [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence, LinearEquiv.symm_symm]
      erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
      change (Function.locallyFinsuppWithin.single y (1 : ℤ)) y' = _
      rw [Function.locallyFinsuppWithin.single_apply]
    have hbasis : ∃ (D : Scheme.{u}) (_ : D.Over (Spec (.of k))) (_ : D.IsCurveOver k)
        (i : D ⟶ Y), IsClosedImmersion i ∧ i ≫ f = (D ↘ Spec (.of k)) ∧
          i (genericPoint D) = y ∧
          Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y).symm (Finsupp.single ι0 1)) =
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L).eulerDegree k := by
      let rep := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative f y hy
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec rep)))
      refine ⟨Classical.choose rep, Classical.choose (Classical.choose_spec rep),
        Classical.choose (Classical.choose_spec (Classical.choose_spec rep)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec rep))), h1, h2, h3, ?_⟩
      simp [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq, FreeAddCommGroup.lift_apply_of, ι0]
    obtain ⟨D, hDO, hDC, i, hic, hif, hig, hval⟩ := hbasis
    have himg : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle g =
        (g.residueDegree x0 : ℤ) • (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y).symm (Finsupp.single ι0 1) := by
      apply Subtype.ext
      ext y'
      have h2 := hsingle y'
      rw [hcoef]
      change _ = (g.residueDegree x0 : ℤ) * ((Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y).symm (Finsupp.single ι0 1)).1 y'
      rw [h2]
      by_cases h : y' = y <;> simp [h, hy]
    have hrange : ∀ x, g x ∈ Set.range i := by
      intro x
      have hs : y ⤳ g x := (hgen.specializes (Set.mem_univ x)).map g.continuous
      exact hs.mem_closed i.isClosedEmbedding.isClosed_range ⟨genericPoint D, hig⟩
    let g' : C ⟶ D := IsClosedImmersion.lift i g (hker i hrange)
    have hfac : g' ≫ i = g := IsClosedImmersion.lift_fac i g (hker i hrange)
    have hgen' : g' x0 = genericPoint D := by
      apply i.isClosedEmbedding.injective
      rw [hig, ← Scheme.Hom.comp_apply, hfac]
    have hdom : IsDominant g' := isDominant_iff_genericPoint_eq.mpr hgen'
    have hprop : IsProper g' := by
      have : IsProper (g' ≫ i) := by rw [hfac]; exact hgP
      exact IsProper.of_comp g' i
    have hqf : LocallyQuasiFinite g' := by
      refine LocallyQuasiFinite.of_finite_preimage_singleton g' fun d => ?_
      by_cases hd : d = genericPoint D
      · refine (Set.finite_singleton x0).subset ?_
        intro x hx
        by_contra hne
        have hxd : g' x = genericPoint D := hd ▸ hx
        have hle := SpecializingMap.height_apply_le_height
          g'.isClosedMap.specializingMap x
        rw [hxd, hcurveH D, hpt0 x hne] at hle
        exact absurd hle (by norm_num)
      · refine (hfin (g' ⁻¹' closure {d}) (isClosed_closure.preimage g'.continuous) ?_).subset ?_
        · intro hmem
          have hs : d ⤳ g' x0 := specializes_iff_mem_closure.2 hmem
          rw [hgen'] at hs
          exact hd (Specializes.antisymm hs (genericPoint_specializes d)).eq
        · intro x hx
          exact subset_closure hx
    have hfinite : IsFinite g' := IsFinite.of_isProper_of_locallyQuasiFinite g'
    have hover : g' ≫ (D ↘ Spec (.of k)) = C ↘ Spec (.of k) := by
      rw [← hif, ← Category.assoc, hfac]
      exact hg
    have hres : g.residueDegree x0 = g'.residueDegree x0 := by
      have : (g' ≫ i).residueDegree x0 = g'.residueDegree x0 := by
        rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks,
          one_mul]
      rw [← this, hfac]
    have hdeg : (g'.residueDegree x0 : ℤ) =
        (letI : Algebra D.functionField C.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom.toAlgebra;
          (Module.finrank D.functionField C.functionField : ℤ)) := by
      have hbij : ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] (x : X), x = genericPoint X →
          Function.Bijective (X.residue x) := by
        rintro X _ x rfl
        exact ⟨(show X.functionField →+* _ from (X.residue (genericPoint X)).hom).injective,
          X.residue_surjective _⟩
      have hss : ∀ (d : D) (h : d = genericPoint D), Function.Bijective
          (D.presheaf.stalkSpecializes (specializes_of_eq h)) := by
        rintro _ rfl
        rw [TopCat.Presheaf.stalkSpecializes_refl]
        exact Function.bijective_id
      let a1 : Algebra D.functionField C.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom.toAlgebra
      let a2 : Algebra (D.residueField (g' x0)) (C.residueField x0) :=
        (g'.residueFieldMap x0).hom.toAlgebra
      let eD : D.functionField ≃+* D.residueField (g' x0) :=
        RingEquiv.ofBijective
          ((D.presheaf.stalkSpecializes (specializes_of_eq hgen')) ≫ D.residue (g' x0)).hom
          ((hbij D _ hgen').comp (hss _ hgen'))
      let eC : C.functionField ≃+* C.residueField x0 :=
        RingEquiv.ofBijective (C.residue x0).hom (hbij C x0 rfl)
      have hcompat : (algebraMap (D.residueField (g' x0)) (C.residueField x0)).comp
          eD.toRingHom = eC.toRingHom.comp (algebraMap D.functionField C.functionField) := by
        have hφ : D.presheaf.stalkSpecializes (specializes_of_eq hgen') ≫ g'.stalkMap x0 =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap g') := by
          rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
            Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
            Scheme.SpecMap_stalkMap_fromSpecStalk]
        ext a
        have h := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap g' x0)
          (D.presheaf.stalkSpecializes (specializes_of_eq hgen') a)
        have h2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap g' a =
            g'.stalkMap x0 (D.presheaf.stalkSpecializes (specializes_of_eq hgen') a) := by
          rw [← hφ]
          rfl
        change g'.residueFieldMap x0
            (D.residue (g' x0) (D.presheaf.stalkSpecializes (specializes_of_eq hgen') a)) =
          C.residue x0 (AlgebraicGeometry.Scheme.Hom.functionFieldMap g' a)
        rw [h2]
        exact h
      have hf := Algebra.finrank_eq_of_equiv_equiv eD eC hcompat
      change ((Module.finrank (D.residueField (g' x0)) (C.residueField x0) : ℕ) : ℤ) = _
      rw [← hf]
    haveI : g'.IsOver (Spec (.of k)) := ⟨hover⟩
    have hproj := HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_finite_dominant
      k g' ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
    have hpull : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj L).eulerDegree k =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g').obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)).eulerDegree k := by
      have hm : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj L) =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g').obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)) := by
        rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hfac]
      have h := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree k) hm
      simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using h
    letI : Algebra D.functionField C.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom.toAlgebra
    have hfieldRange : Module.finrank D.functionField C.functionField =
        Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom.fieldRange C.functionField := by
      let φ : D.functionField →+* C.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom
      let e : D.functionField ≃+* φ.fieldRange :=
        RingEquiv.ofBijective (φ.codRestrict φ.fieldRange fun x => φ.mem_fieldRange_self x)
          ⟨fun x y h => φ.injective (by simpa using congrArg Subtype.val h), fun z => by
            obtain ⟨x, hx⟩ := (RingHom.mem_fieldRange).1 z.property
            exact ⟨x, Subtype.ext hx⟩⟩
      have hcompat : (algebraMap φ.fieldRange C.functionField).comp e.toRingHom =
          (RingEquiv.refl C.functionField).toRingHom.comp
            (algebraMap D.functionField C.functionField) := by
        ext x
        change ((e x : φ.fieldRange) : C.functionField) = algebraMap D.functionField C.functionField x
        rfl
      have hf := Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl C.functionField) hcompat
      exact hf
    rw [himg, map_zsmul, hval, hpull, hproj, hres, hdeg, hfieldRange, smul_eq_mul]
  · have hy0 : Order.height y = 0 := Order.lt_one_iff.1 (lt_of_le_of_ne hyle hy)
    have hmin : IsMin y := Order.height_eq_zero.1 hy0
    have hcl : IsClosed ({y} : Set Y) := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      have hs : y ⤳ z := specializes_iff_mem_closure.2 hz
      exact (Specializes.antisymm (hmin (show z ≤ y from hs)) hs).eq
    have hgy : ∀ x, g x = y := by
      intro x
      have hs : y ⤳ g x := (hgen.specializes (Set.mem_univ x)).map g.continuous
      have : g x ∈ closure ({y} : Set Y) := specializes_iff_mem_closure.1 hs
      rwa [hcl.closure_eq] at this
    have hi : IsClosedImmersion (Y.fromSpecResidueField y) :=
      isClosed_singleton_iff_isClosedImmersion.1 hcl
    have hr : ∀ x, g x ∈ Set.range (Y.fromSpecResidueField y) := by
      intro x
      rw [Scheme.range_fromSpecResidueField, hgy x]
      rfl
    have hfac := IsClosedImmersion.lift_fac (Y.fromSpecResidueField y) g
      (hker _ hr)
    have himg : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle g = 0 := by
      apply Subtype.ext
      ext y'
      rw [hcoef]
      simp [hy]
    have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj L) = 1 := by
      have hsub : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
          (Spec (Y.residueField y))) :=
        inferInstanceAs (Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
          (Spec (.of (Y.residueField y)))))
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, ← hfac,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        Subsingleton.elim (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (Y.fromSpecResidueField y) (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) 1,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one]
    rw [himg, map_zero, ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk, hclass,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_one]


end HodgeAtoms.BlowupCoefficientRings
