module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.effective_divisor_curve_multiplicity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.Modules.Sections

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Splitting a line bundle with a nonzero section off an integral curve: on a smooth
connected projective surface `S` over `ℂ`, any invertible sheaf `L` with a nonzero
global section `s` and any integral curve `C` (with ideal `i.ker`, an effective Cartier
divisor) admit `a ≥ 0` and an effective Cartier divisor `D'` avoiding the generic point of `C`
with `L ≅ O_S(C)^{⊗a} ⊗ O_S(D')`, where `O_S(-)` is
`effective_cartier_divisor_invertible_sheaf`, `O_S(C)^{⊗0}` is the trivial sheaf, and `⊗` is
`InvertibleSheaf.tensorProduct`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split"]
theorem sectionDivisorSplit
    (S : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral S.left] [ConnectedSpace S.left]
    [IsProjective S.hom] [SmoothOfRelativeDimension 2 S.hom]
    (C : Scheme.{0}) [AlgebraicGeometry.IsIntegral C]
    (i : C ⟶ S.left) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.left)
    (s : L.obj.sections)
    (hNonzero : s.val (Opposite.op ⊤) ≠ 0) :
    ∃ a : ℕ, ∃ D' : S.left.IdealSheafData, ∃ hD' : D'.IsEffectiveCartierIdeal,
      i (genericPoint C) ∉ D'.supportSet ∧
      Nonempty (L.obj ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          (TauCeti.tensorPow
            (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
            i.ker (HodgeAtoms.integral_curve_cartier S C i hC)) a)
          (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
            D' hD')).obj) := by
  classical
  have hcartier : i.ker.IsEffectiveCartierIdeal :=
    HodgeAtoms.integral_curve_cartier S C i hC
  -- Affine trivializations of the invertible sheaf `L` at every point.
  have hInv : ∀ x : S.left, ∃ U : S.left.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L.obj ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf) := by
    obtain ⟨ι, W, hWcov, hWe⟩ :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).mp
        L.property
    intro x
    have hx : x ∈ (iSup W : S.left.Opens) := by
      rw [hWcov]; simp
    obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hVaff, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hi₀
    have hrange : Set.range ⇑(V.ι) ⊆ Set.range ⇑((W i₀).ι) := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact hVW
    let v : V.toScheme ⟶ (W i₀).toScheme := IsOpenImmersion.lift (W i₀).ι V.ι hrange
    have hv : v ≫ (W i₀).ι = V.ι := IsOpenImmersion.lift_fac (W i₀).ι V.ι hrange
    obtain ⟨e⟩ := hWe i₀
    refine ⟨⟨V, hVaff⟩, hxV, ?_⟩
    exact ⟨(Scheme.Modules.restrictFunctorCongr hv).symm.app L.obj ≪≫
      (Scheme.Modules.restrictFunctorComp v (W i₀).ι).app L.obj ≪≫
      (Scheme.Modules.restrictFunctor v).mapIso e.symm ≪≫
      Scheme.Modules.restrictUnitIso v⟩
  -- A nonzero section of an invertible sheaf on an integral surface is regular:
  -- in each local trivialization its representative is a nonzero element of a domain.
  have hReg : Mono (L.obj.unitHomEquiv.symm s) := by
    apply (SheafOfModules.forget _).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro V
    suffices h : Function.Injective
        (Scheme.Modules.Hom.app (L.obj.unitHomEquiv.symm s) V.unop) by
      exact h
    apply (injective_iff_map_eq_zero
      (Scheme.Modules.Hom.app (L.obj.unitHomEquiv.symm s) V.unop).hom).mpr
    intro a ha
    by_cases hV : Nonempty V.unop
    · let := hV
      obtain ⟨U, t, hxU⟩ := Scheme.Modules.exists_mem_trivialization L.obj (genericPoint S.left)
      have hVω : Nonempty (V.unop ⊓ U : S.left.Opens) :=
        ⟨⟨genericPoint _,
          TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V.unop), hxU⟩⟩
      let j : V.unop ⊓ U ⟶ V.unop := homOfLE inf_le_left
      let i : V.unop ⊓ U ⟶ U := homOfLE inf_le_right
      have hzero : Scheme.Modules.Hom.app (L.obj.unitHomEquiv.symm s) (V.unop ⊓ U)
          ((Scheme.Modules.presheaf (SheafOfModules.unit S.left.ringCatSheaf)).map j.op a) = 0 := by
        have hnat : Scheme.Modules.Hom.app (L.obj.unitHomEquiv.symm s) (V.unop ⊓ U)
            ((Scheme.Modules.presheaf (SheafOfModules.unit S.left.ringCatSheaf)).map j.op a) =
            L.obj.presheaf.map j.op
              (Scheme.Modules.Hom.app (L.obj.unitHomEquiv.symm s) V.unop a) :=
          (Scheme.Modules.Hom.mapPresheaf (L.obj.unitHomEquiv.symm s)).naturality_apply j.op a
        rwa [ha, map_zero] at hnat
      have hzero' : (L.obj.unitHomEquiv.symm s).val.app (Opposite.op (V.unop ⊓ U))
          ((Scheme.Modules.presheaf (SheafOfModules.unit S.left.ringCatSheaf)).map j.op a) = 0 :=
        hzero
      have hsc := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app s (Opposite.op (V.unop ⊓ U))
        ((Scheme.Modules.presheaf (SheafOfModules.unit S.left.ringCatSheaf)).map j.op a)
      rw [hsc] at hzero'
      have hx : (Scheme.Modules.presheaf (SheafOfModules.unit S.left.ringCatSheaf)).map j.op a =
          (S.left.presheaf.map j.op) a := rfl
      rw [hx] at hzero'
      rw [Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj t i
        (PresheafOfModules.sections.eval s (Opposite.op (V.unop ⊓ U)))] at hzero'
      have hcomb : ((S.left.presheaf.map j.op) a *
          (Scheme.Modules.trivializationCoordinate L.obj t i)
            (PresheafOfModules.sections.eval s (Opposite.op (V.unop ⊓ U)))) •
          (L.obj.presheaf.map i.op) (L.obj.trivializationGenerator t) = 0 :=
        (smul_smul _ _ _).symm.trans hzero'
      have h1 : (S.left.presheaf.map j.op) a *
          (Scheme.Modules.trivializationCoordinate L.obj t i)
            (PresheafOfModules.sections.eval s (Opposite.op (V.unop ⊓ U))) = 0 := by
        have h := congrArg (Scheme.Modules.trivializationCoordinate L.obj t i) hcomb
        rwa [map_smul, map_zero, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
          smul_eq_mul, mul_one] at h
      have hC : (Scheme.Modules.trivializationCoordinate L.obj t i)
          (PresheafOfModules.sections.eval s (Opposite.op (V.unop ⊓ U))) ≠ 0 := by
        intro hc
        have hz : PresheafOfModules.sections.eval s (Opposite.op (V.unop ⊓ U)) = 0 :=
          (Scheme.Modules.trivializationCoordinate L.obj t i).injective
            (hc.trans (map_zero _).symm)
        apply hNonzero
        apply L.map_injective_of_isIntegral (i := homOfLE (show (V.unop ⊓ U : S.left.Opens) ≤ ⊤ from le_top))
        have hsp : L.obj.val.map (homOfLE (show (V.unop ⊓ U : S.left.Opens) ≤ ⊤ from le_top)).op
            (s.val (Opposite.op ⊤)) =
            s.val (Opposite.op (V.unop ⊓ U)) :=
          PresheafOfModules.sections_property s _
        show L.obj.val.map (homOfLE (show (V.unop ⊓ U : S.left.Opens) ≤ ⊤ from le_top)).op
            (s.val (Opposite.op ⊤)) =
          L.obj.val.map (homOfLE (show (V.unop ⊓ U : S.left.Opens) ≤ ⊤ from le_top)).op 0
        rw [hsp]
        exact hz.trans (map_zero _).symm
      have h0 : (S.left.presheaf.map j.op) a = 0 :=
        (mul_eq_zero.mp h1).resolve_right hC
      exact map_injective_of_isIntegral S.left j (h0.trans (map_zero _).symm)
    · let : IsEmpty V.unop := ⟨fun x ↦ hV ⟨x⟩⟩
      exact Scheme.Modules.section_ext_of_isEmpty a 0
  obtain ⟨E, ⟨hE, -, -, ⟨φ, -, -⟩⟩, -⟩ :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor»
      S.left L.obj hInv s hReg
  by_cases hCE : i (genericPoint C) ∈ E.supportSet
  · obtain ⟨a, -, E', hE', haway, hED⟩ :=
      HodgeAtoms.effective_divisor_curve_multiplicity S E hE C i hC hCE
    refine ⟨a, E', hE', haway, ?_⟩
    -- Hironaka effective Cartier implies TauCeti effective Cartier.
    have hconv : ∀ (I : S.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal),
        I.IsEffectiveCartier := by
      intro I hI
      rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
      intro x
      obtain ⟨U, hxU, g, hg, hIg⟩ := hI x
      refine ⟨U, hxU, g, fun x₁ x₂ hxy => ?_, hIg⟩
      simp only [smul_eq_mul] at hxy
      have h0 : g * (x₁ - x₂) = 0 := by rw [mul_sub, hxy, sub_self]
      have hx0 : x₁ - x₂ = 0 := (mem_nonZeroDivisors_iff.mp hg).1 _ h0
      exact sub_eq_zero.mp hx0
    -- The two presentations of an ideal sheaf agree.
    have hSub : ∀ (I : S.left.IdealSheafData), I.toModules ≅ I.sheaf := by
      intro I
      have hvalInj : ∀ (a b : S.left.Modules), a.val = b.val → a = b := by
        intro a b h
        cases a
        cases b
        subst h
        rfl
      have hPre : I.toSubmodule = I.submodule.toSubmodule := by
        apply PresheafOfModules.Submodule.ext
        intro W
        rw [AlgebraicGeometry.Scheme.IdealSheafData.submodule_obj]
        ext s
        constructor
        · intro hs
          have hs' : I.IsLocallyMem W.unop s := hs
          exact I.mem_sections_of_forall_affineOpens (fun V i => hs' V i.le)
        · intro hs
          exact fun U hU => I.map_mem_ideal hs U (homOfLE hU)
      have hIso : IsIso ((SheafOfModules.Submodule.lift I.submodule) I.sheafι (fun U s => by
          rw [AlgebraicGeometry.Scheme.IdealSheafData.submodule_obj]
          exact I.sheafι_app_mem U.unop s)) := by
        apply SheafOfModules.Submodule.isIso_lift
        · intro U
          exact I.sheafι_app_injective U.unop
        · intro U s hs
          rw [AlgebraicGeometry.Scheme.IdealSheafData.submodule_obj] at hs
          exact ⟨I.sectionMk s hs, I.sheafι_app_sectionMk s hs⟩
      have hEq : I.submodule.toSheafOfModules = I.toModules :=
        hvalInj _ _ (congrArg (fun N => N.toPresheafOfModules) hPre).symm
      exact (asIso ((SheafOfModules.Submodule.lift I.submodule) I.sheafι _) ≪≫ eqToIso hEq).symm
    -- The class of O(I) is the inverse of the ideal class.
    have hOclass : ∀ (I : S.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal),
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
            (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» I hI)
          = (TauCeti.AlgebraicGeometry.LineBundleClass.mk
              (hconv I hI).toInvertibleSheaf)⁻¹ := by
      intro I hI
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
      apply TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
      exact ⟨SheafOfModules.dualIso (hSub I)⟩
    -- The ideal class of E splits.
    have hMkE : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (hconv E hE).toInvertibleSheaf
        = TauCeti.AlgebraicGeometry.LineBundleClass.mk
            (hconv i.ker hcartier).toInvertibleSheaf ^ a
          * TauCeti.AlgebraicGeometry.LineBundleClass.mk
            (hconv E' hE').toInvertibleSheaf := by
      have hPow_tau := TauCeti.isEffectiveCartier_pow (hconv i.ker hcartier) a
      have hMul_tau := TauCeti.isEffectiveCartier_mul hPow_tau (hconv E' hE')
      calc
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (hconv E hE).toInvertibleSheaf
            = TauCeti.AlgebraicGeometry.LineBundleClass.mk hMul_tau.toInvertibleSheaf :=
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_congr
                hMul_tau (hconv E hE) hED).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk hPow_tau.toInvertibleSheaf
              * TauCeti.AlgebraicGeometry.LineBundleClass.mk
                (hconv E' hE').toInvertibleSheaf :=
              TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_mul
                hPow_tau (hconv E' hE')
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk
                (hconv i.ker hcartier).toInvertibleSheaf ^ a
              * TauCeti.AlgebraicGeometry.LineBundleClass.mk
                (hconv E' hE').toInvertibleSheaf := by
              rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_pow]
    -- The class of O(E) is the class of the split bundle.
    have hMkEq : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» E hE)
        = TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
            (TauCeti.tensorPow
              (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» i.ker hcartier) a)
            (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» E' hE')) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
        hOclass E hE, hOclass i.ker hcartier, hOclass E' hE', hMkE]
      rw [mul_inv_rev, ← inv_pow]
      exact mul_comm _ _
    obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hMkEq
    exact ⟨φ.symm ≪≫ e⟩
  · refine ⟨0, E, hE, hCE, ?_⟩
    rw [TauCeti.tensorPow_zero]
    exact ⟨φ.symm ≪≫
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S.left).ι.mapIso
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductIsoTensor _
          (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
            E hE) ≪≫
          CategoryTheory.MonoidalCategory.leftUnitor
            (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
              E hE))).symm⟩

end HodgeAtoms
