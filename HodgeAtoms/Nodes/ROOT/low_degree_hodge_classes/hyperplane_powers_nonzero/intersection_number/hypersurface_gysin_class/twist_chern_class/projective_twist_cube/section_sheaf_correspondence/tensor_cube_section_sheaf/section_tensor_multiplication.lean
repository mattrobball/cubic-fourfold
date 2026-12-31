module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.api.chartTransition_coreFiber_coordChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory Bundle
open scoped Manifold ContDiff TensorProduct Topology

namespace HodgeAtoms

/-- Pointwise multiplication of holomorphic sections of two scalar cores extends,
through the sheafification adjunction, to a morphism from the tensor product of
their holomorphic section sheaves. -/
theorem exists_sectionTensorMultiplication {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
    [SecondCountableTopology M] {ι κ : Type}
    (E : VectorBundleCore ℂ M ℂ ι) (D : VectorBundleCore ℂ M ℂ κ)
    [ContMDiffVectorBundle ω ℂ E.Fiber 𝓘(ℂ, Fin d → ℂ)]
    [ContMDiffVectorBundle ω ℂ D.Fiber 𝓘(ℂ, Fin d → ℂ)] :
    let ED := (TauCeti.FiniteRankBundleCore.tensor (lineBundleFiniteRankCore ℂ E.Fiber)
      (lineBundleFiniteRankCore ℂ D.Fiber)).core.congrModel
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
    letI : TopologicalSpace ED.TotalSpace := VectorBundleCore.toTopologicalSpace ED
    letI : ED.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      tensorLineBundleCore_isHolomorphic (X := M) (d := d) E.Fiber D.Fiber
    let Rcomm := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M
    let R := TauCeti.SheafOfModules.ringCatSheaf Rcomm
    letI : MonoidalCategory (SheafOfModules R) := inferInstance
    letI : (SheafOfModules.forget R).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal Rcomm
    ∃ μ : holomorphicSectionSheaf d M ℂ ι E ⊗ holomorphicSectionSheaf d M ℂ κ D ⟶
        holomorphicSectionSheaf d M ℂ M ED,
      ∀ (U : Opens M) (s : (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U))
        (t : (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U)) (x : U),
        (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ ED.Fiber
            ((μ.val.app (op U)).hom
              (((Functor.LaxMonoidal.μ (SheafOfModules.forget R) _ _).app (op U)).hom
                (s ⊗ₜ t))) x) =
          (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ E.Fiber s x) *
            (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ D.Fiber t x) := by
  intro ED Rcomm R
  letI : TopologicalSpace ED.TotalSpace := VectorBundleCore.toTopologicalSpace ED
  letI : ED.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    tensorLineBundleCore_isHolomorphic (X := M) (d := d) E.Fiber D.Fiber
  letI : MonoidalCategory (SheafOfModules R) := inferInstance
  letI : (SheafOfModules.forget R).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal Rcomm
  have hEDindex : ∀ y : M, ED.indexAt y = y :=
    fun y => VectorBundleCore.indexAt_congrModel _ _ y
  -- Scalar evaluation of wrapper sections, as a genuine ℂ-valued function.
  let ev : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (U : Opens M),
      (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U) → (x : U) → ℂ :=
    fun Z _ U s x => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s x
  -- Pointwise formulas for addition, the `O_M`-action and restriction on wrapper
  -- section sheaves, in scalar form, from `holomorphicSectionSheaf_bridge`.
  have hpt_add : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (U : Opens M)
      (s t : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U)) (x : U),
      ev Z U (s + t) x = ev Z U s x + ev Z U t x := by
    intro ι' Z _ U s t x
    exact (holomorphicSectionSheaf_bridge d M ℂ ι' Z).2.2.1 U s t x
  have hpt_smul : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (U : Opens M)
      (r : (Rcomm.obj.obj (op U)))
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U)) (x : U),
      ev Z U (r • s) x =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op U) r x *
          ev Z U s x := by
    intro ι' Z _ U r s x
    exact (holomorphicSectionSheaf_bridge d M ℂ ι' Z).2.2.2 U r s x
  have hpt_restr : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (U W : Opens M)
      (f : (op U : (Opens M)ᵒᵖ) ⟶ op W)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U)) (y : W),
      ev Z W (((holomorphicSectionSheaf d M ℂ ι' Z).val.map f).hom s) y =
        ev Z U s ⟨(y : M), leOfHom f.unop y.property⟩ := by
    intro ι' Z _ U W f s y
    exact (holomorphicSectionSheaf_bridge d M ℂ ι' Z).2.1 U W f.unop s y
  -- The pointwise product of two sections is a holomorphic section of `ED`.
  have hstab : ∀ (U : Opens M)
      (s : (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U))
      (t : (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U)),
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun x : U => TotalSpace.mk' ℂ (x : M)
          (show ED.Fiber (x : M) from
            (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
              E.Fiber s x) *
              (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                D.Fiber t x))) := by
    intro U s t x0
    have hcoordE : ∀ x : U,
        ((trivializationAt ℂ E.Fiber (x0 : M))
          (TotalSpace.mk' ℂ (x : M)
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ E.Fiber
              s x))).2 =
          E.coordChange (E.indexAt (x : M)) (E.indexAt (x0 : M)) (x : M)
            (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
              E.Fiber s x) := by
      intro x
      simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
        VectorBundleCore.localTriv_apply]
    have hcoordD : ∀ x : U,
        ((trivializationAt ℂ D.Fiber (x0 : M))
          (TotalSpace.mk' ℂ (x : M)
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ D.Fiber
              t x))).2 =
          D.coordChange (D.indexAt (x : M)) (D.indexAt (x0 : M)) (x : M)
            (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
              D.Fiber t x) := by
      intro x
      simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
        VectorBundleCore.localTriv_apply]
    have hcoordED : ∀ x : U,
        ((trivializationAt ℂ ED.Fiber (x0 : M))
          (TotalSpace.mk' ℂ (x : M)
            (show ED.Fiber (x : M) from
              (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                E.Fiber s x) *
                (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                  D.Fiber t x)))).2 =
          ED.coordChange (x : M) (x0 : M) (x : M)
            ((show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                E.Fiber s x) *
              (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                D.Fiber t x)) := by
      intro x
      simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
        VectorBundleCore.localTriv_apply, hEDindex]
    have hlin : ∀ (f : ℂ →L[ℂ] ℂ) (v : ℂ), f v = v * f 1 := by
      intro f v
      rw [← smul_eq_mul, ← map_smul]
      simp
    have hcoord : ∀ x : U,
        (x : M) ∈ (trivializationAt ℂ E.Fiber (x0 : M)).baseSet →
        (x : M) ∈ (trivializationAt ℂ D.Fiber (x0 : M)).baseSet →
        ((trivializationAt ℂ ED.Fiber (x0 : M))
          (TotalSpace.mk' ℂ (x : M)
            (show ED.Fiber (x : M) from
              (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                E.Fiber s x) *
                (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
                  D.Fiber t x)))).2 =
          ((trivializationAt ℂ E.Fiber (x0 : M))
            (TotalSpace.mk' ℂ (x : M)
              (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ E.Fiber
                s x))).2 *
            ((trivializationAt ℂ D.Fiber (x0 : M))
              (TotalSpace.mk' ℂ (x : M)
                (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ D.Fiber
                  t x))).2 := by
      intro x hxE hxD
      have hxEself : (x : M) ∈ (trivializationAt ℂ E.Fiber (x : M)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt ℂ E.Fiber (x : M)
      have hxDself : (x : M) ∈ (trivializationAt ℂ D.Fiber (x : M)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt ℂ D.Fiber (x : M)
      have h1ED : ED.coordChange (x : M) (x0 : M) (x : M) (1 : ℂ) =
          E.coordChange (E.indexAt (x : M)) (E.indexAt (x0 : M)) (x : M) (1 : ℂ) *
            D.coordChange (D.indexAt (x : M)) (D.indexAt (x0 : M)) (x : M) (1 : ℂ) := by
        have h := tensorCore_coordChange_one M E.Fiber D.Fiber hxEself hxE hxDself hxD
        rw [chartTransition_coreFiber_coordChange E hxEself hxE,
          chartTransition_coreFiber_coordChange D hxDself hxD] at h
        exact h
      rw [hcoordED x, hcoordE x, hcoordD x,
        hlin _ ((show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
            E.Fiber s x) *
          (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
            D.Fiber t x)),
        h1ED,
        hlin _ (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
          E.Fiber s x),
        hlin _ (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
          D.Fiber t x)]
      ring
    have hsC := (contMDiffAt_totalSpace_iff.mp
      (TauCeti.holomorphicSectionSheaf.contMDiff s x0)).2
    have htC := (contMDiffAt_totalSpace_iff.mp
      (TauCeti.holomorphicSectionSheaf.contMDiff t x0)).2
    have hEvE : ∀ᶠ x : U in 𝓝 x0,
        (x : M) ∈ (trivializationAt ℂ E.Fiber (x0 : M)).baseSet := by
      have hmem : (x0 : M) ∈ (trivializationAt ℂ E.Fiber (x0 : M)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt ℂ E.Fiber (x0 : M)
      exact (continuous_subtypeVal.tendsto x0).eventually
        ((trivializationAt ℂ E.Fiber (x0 : M)).open_baseSet.mem_nhds hmem)
    have hEvD : ∀ᶠ x : U in 𝓝 x0,
        (x : M) ∈ (trivializationAt ℂ D.Fiber (x0 : M)).baseSet := by
      have hmem : (x0 : M) ∈ (trivializationAt ℂ D.Fiber (x0 : M)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt ℂ D.Fiber (x0 : M)
      exact (continuous_subtypeVal.tendsto x0).eventually
        ((trivializationAt ℂ D.Fiber (x0 : M)).open_baseSet.mem_nhds hmem)
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiff_subtypeVal.contMDiffAt, ?_⟩
    refine ContMDiffAt.congr_of_eventuallyEq (hsC.mul htC) ?_
    filter_upwards [hEvE, hEvD] with x hxE hxD
    exact hcoord x hxE hxD
  -- The pointwise product section and its evaluation formula.
  let prod : ∀ (U : Opens M),
      (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U) →
      (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U) →
      (holomorphicSectionSheaf d M ℂ M ED).val.obj (op U) :=
    fun U s t => TauCeti.holomorphicSectionSheaf.ofContMDiff
      (fun x => show ED.Fiber (x : M) from
        (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ E.Fiber
          s x) *
          (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ D.Fiber
            t x))
      (hstab U s t)
  have hprod_apply : ∀ (U : Opens M)
      (s : (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U))
      (t : (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U)) (x : U),
      ev ED U (prod U s t) x = ev E U s x * ev D U t x :=
    fun U s t x => TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  -- The sectionwise bilinear pairing.
  let B : ∀ U : Opens M,
      (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U) →ₗ[(Rcomm.obj.obj (op U))]
        (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U) →ₗ[(Rcomm.obj.obj (op U))]
          (holomorphicSectionSheaf d M ℂ M ED).val.obj (op U) := by
    intro U
    refine { toFun := fun s =>
               { toFun := (fun t => prod U s t)
                 map_add' := ?_
                 map_smul' := ?_ }
             map_add' := ?_
             map_smul' := ?_ }
    · intro t₁ t₂
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      show ev ED U (prod U s (t₁ + t₂)) x = ev ED U (prod U s t₁ + prod U s t₂) x
      simp only [hprod_apply, (hpt_add D U t₁ t₂ x),
        (hpt_add ED U (prod U s t₁) (prod U s t₂) x)]
      rw [mul_add]
    · intro r t
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      show ev ED U (prod U s (r • t)) x = ev ED U (r • prod U s t) x
      simp only [hprod_apply, (hpt_smul D U r t x),
        (hpt_smul ED U r (prod U s t) x)]
      ac_rfl
    · intro s₁ s₂
      apply LinearMap.ext
      intro t
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      show ev ED U (prod U (s₁ + s₂) t) x = ev ED U (prod U s₁ t + prod U s₂ t) x
      simp only [hprod_apply, (hpt_add E U s₁ s₂ x),
        (hpt_add ED U (prod U s₁ t) (prod U s₂ t) x)]
      rw [add_mul]
    · intro r s
      apply LinearMap.ext
      intro t
      apply TauCeti.holomorphicSectionSheaf.ext
      intro x
      show ev ED U (prod U (r • s) t) x = ev ED U (r • prod U s t) x
      simp only [hprod_apply, (hpt_smul E U r s x),
        (hpt_smul ED U r (prod U s t) x)]
      ac_rfl
  -- The presheaf morphism from sectionwise tensor products, by restriction compatibility.
  obtain ⟨q, hq⟩ : ∃ q : (holomorphicSectionSheaf d M ℂ ι E).val ⊗
        (holomorphicSectionSheaf d M ℂ κ D).val ⟶
        (holomorphicSectionSheaf d M ℂ M ED).val,
      ∀ (U : Opens M)
        (s : (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U))
        (t : (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U)),
        (q.app (op U)).hom (s ⊗ₜ t) = prod U s t := by
    refine ⟨{ app := (fun X => ModuleCat.ofHom
        (X := ((holomorphicSectionSheaf d M ℂ ι E).val ⊗
          (holomorphicSectionSheaf d M ℂ κ D).val).obj X)
        (Y := (holomorphicSectionSheaf d M ℂ M ED).val.obj X)
        (TensorProduct.lift (B (unop X))))
              naturality := ?_ }, ?_⟩
    · intro X Y f
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        show prod (unop Y) (((holomorphicSectionSheaf d M ℂ ι E).val.map f).hom a)
            (((holomorphicSectionSheaf d M ℂ κ D).val.map f).hom b) =
          ((holomorphicSectionSheaf d M ℂ M ED).val.map f).hom (prod (unop X) a b)
        apply TauCeti.holomorphicSectionSheaf.ext
        intro x
        show ev ED (unop Y) (prod (unop Y)
            (((holomorphicSectionSheaf d M ℂ ι E).val.map f).hom a)
            (((holomorphicSectionSheaf d M ℂ κ D).val.map f).hom b)) x =
          ev ED (unop Y) (((holomorphicSectionSheaf d M ℂ M ED).val.map f).hom
            (prod (unop X) a b)) x
        simp only [hprod_apply (unop Y)
            (((holomorphicSectionSheaf d M ℂ ι E).val.map f).hom a)
            (((holomorphicSectionSheaf d M ℂ κ D).val.map f).hom b) x,
          hprod_apply (unop X) a b ⟨(x : M), leOfHom f.unop x.property⟩,
          hpt_restr ED (unop X) (unop Y) f (prod (unop X) a b) x,
          hpt_restr E (unop X) (unop Y) f a x,
          hpt_restr D (unop X) (unop Y) f b x]
      | add z₁ z₂ hz₁ hz₂ =>
        exact (map_add _ z₁ z₂).trans
          ((congrArg₂ (· + ·) hz₁ hz₂).trans (map_add _ z₁ z₂).symm)
    · intro U s t
      exact TensorProduct.lift.tmul s t
  -- Transpose along sheafification and identify the pure-tensor formula.
  refine ⟨((holomorphicSectionSheaf d M ℂ ι E).tensorUnderlyingIso
      (holomorphicSectionSheaf d M ℂ κ D)).hom ≫
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction Rcomm).homEquiv ((holomorphicSectionSheaf d M ℂ ι E).val ⊗ (holomorphicSectionSheaf d M ℂ κ D).val) (holomorphicSectionSheaf d M ℂ M ED)).symm q, ?_⟩
  intro U s t x
  have hcomp : CategoryTheory.CategoryStruct.comp
        (Functor.LaxMonoidal.μ (SheafOfModules.forget R)
          (holomorphicSectionSheaf d M ℂ ι E) (holomorphicSectionSheaf d M ℂ κ D))
        ((SheafOfModules.forget R).map
          (CategoryTheory.CategoryStruct.comp
            (((holomorphicSectionSheaf d M ℂ ι E).tensorUnderlyingIso
              (holomorphicSectionSheaf d M ℂ κ D)).hom)
            (((TauCeti.SheafOfModules.sheafificationForgetAdjunction Rcomm).homEquiv
              ((holomorphicSectionSheaf d M ℂ ι E).val ⊗
                (holomorphicSectionSheaf d M ℂ κ D).val)
              (holomorphicSectionSheaf d M ℂ M ED)).symm q))) = q := by
    rw [TauCeti.SheafOfModules.forget_μ_comp_map, ← CategoryTheory.Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have happ : ((((holomorphicSectionSheaf d M ℂ ι E).tensorUnderlyingIso
        (holomorphicSectionSheaf d M ℂ κ D)).hom ≫
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction Rcomm).homEquiv
        ((holomorphicSectionSheaf d M ℂ ι E).val ⊗
          (holomorphicSectionSheaf d M ℂ κ D).val)
        (holomorphicSectionSheaf d M ℂ M ED)).symm q).val.app (op U)).hom
      (((Functor.LaxMonoidal.μ (SheafOfModules.forget R)
          (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).app (op U)).hom (s ⊗ₜ t)) =
    prod U s t := by
    have h0 := congrArg
      (fun k : (holomorphicSectionSheaf d M ℂ ι E).val ⊗
          (holomorphicSectionSheaf d M ℂ κ D).val ⟶
          (holomorphicSectionSheaf d M ℂ M ED).val =>
        (k.app (op U)).hom (s ⊗ₜ t)) hcomp
    rw [hq] at h0
    exact h0
  rw [happ]
  exact hprod_apply U s t x

end HodgeAtoms
