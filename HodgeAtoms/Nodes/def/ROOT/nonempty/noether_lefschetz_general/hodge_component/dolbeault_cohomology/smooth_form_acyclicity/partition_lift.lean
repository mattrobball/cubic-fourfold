module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf
public import TauCeti.Topology.Sheaves.Fine
public import Mathlib.Geometry.Manifold.PartitionOfUnity

public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe u

/-- A smooth partition of unity acts by pointwise multiplication on the smooth forms of type
`(p,r)` and gives a sheaf partition of unity on the degree-`r` Dolbeault sheaf. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity.partition_lift"]
theorem HodgeAtoms.dolbeaultSheafComplex_smoothPartitionLift
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [T2Space Y] [SecondCountableTopology Y]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (p r : ℕ) {ι : Type*} (U : ι → Opens Y)
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Y)
    (hρ : ρ.IsSubordinate (fun i => (U i : Set Y))) :
    ∃ η : ι →
      ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r ⟶
        (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r),
      TopCat.Sheaf.IsPartitionOfUnity ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r)
        U η ∧
      ∀ i (W : Opens Y)
        (α : ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r).obj.obj (Opposite.op W))
        (x : W),
        ((η i).hom.app (Opposite.op W) α).1.1 x =
          ((ρ i (x : Y) : ℝ) : ℂ) • α.1.1 x := by
  let gW : ∀ (i : ι) (W : Opens Y), C^∞⟮𝓘(ℝ, E), ↥W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun i W => (ρ i).comp ⟨Subtype.val, contMDiff_subtypeVal⟩
  have hgW : ∀ (i : ι) (W : Opens Y) (x : W), gW i W x = ρ i (x : Y) :=
    fun i W x => rfl
  -- Pointwise scaling by a real smooth function preserves type `(p,r)`.
  have hclosed : ∀ (W : Opens Y) (i : ι)
      (φ : TauCeti.SmoothForm 𝓘(ℝ, E) ↥W ℂ (p + r)),
      φ.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W) p r →
      (TauCeti.SmoothForm.funSMulₗ (gW i W) φ).IsOfType
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W) p r := by
    intro W i φ hφ
    rw [TauCeti.SmoothForm.isOfType_iff_forall] at hφ ⊢
    refine ⟨hφ.1, fun x => ?_⟩
    have hx := hφ.2 x
    have hval : (TauCeti.SmoothForm.funSMulₗ (gW i W) φ).val x
        = ((gW i W x : ℝ) : ℂ) • (φ.val x) := by
      have h := congrFun (TauCeti.SmoothForm.coe_funSMulₗ (gW i W) φ) x
      refine h.trans ?_
      ext v
      simp [ContinuousAlternatingMap.smul_apply]
    rw [hval]
    exact hx.smul _
  -- Scaling of type-`(p,r)` forms on an open `W` by `ρ i`, as a `ℂ`-linear map.
  let scaled : ∀ (i : ι) (W : Opens Y),
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r) →ₗ[ℂ]
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r) :=
    fun i W =>
      { toFun := fun α => ⟨TauCeti.SmoothForm.funSMulₗ (gW i W) α.1,
          (TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ _ _ _).mpr
            (hclosed W i α.1
              ((TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ _ _ _).mp α.2))⟩
        map_add' := fun α β => Subtype.ext (map_add _ _ _)
        map_smul' := fun c α => Subtype.ext (Subtype.ext (by
          funext x
          ext v
          simp only [TauCeti.SmoothForm.coe_funSMulₗ, TauCeti.SmoothForm.smul_toRoughForm,
            Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Submodule.coe_smul]
          exact smul_comm (gW i W x) c (α.1.val x v))) }
  have hscaled_val : ∀ (i : ι) (W : Opens Y)
      (α : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r)
      (x : W), (scaled i W α).1.1 x = ((ρ i (x : Y) : ℝ) : ℂ) • α.1.1 x := by
    intro i W α x
    have h : (scaled i W α).1.1 x = ((gW i W x : ℝ) : ℂ) • (α.1.1 x) := by
      have hc := congrFun (TauCeti.SmoothForm.coe_funSMulₗ (gW i W) α.1) x
      refine hc.trans ?_
      ext v
      simp
    rwa [hgW] at h
  have hval : ∀ (W V : Opens Y) (f : Opposite.op W ⟶ Opposite.op V)
      (α : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r)
      (y : V),
      ((((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r).obj.map f).hom α).1.1 y
        = α.1.1 ⟨y.1, f.unop.le y.2⟩ := by
    intro W V f α y
    exact HodgeAtoms.dolbeaultFormsPresheaf_map_value (E := E) Y p r W V f.unop.le α y
  let η : ι → ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r ⟶
      (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r) :=
    fun i => ⟨⟨fun W => ModuleCat.ofHom (scaled i W.unop), fun {W V} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      apply Subtype.ext
      apply Subtype.ext
      funext y
      change (scaled i V.unop
          ((((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r).obj.map f).hom α)).1.1 y =
        ((((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r).obj.map f).hom
          (scaled i W.unop α)).1.1 y
      exact (hscaled_val i V.unop _ y).trans
        ((congrArg (fun z => ((ρ i (y : Y) : ℝ) : ℂ) • z)
          (hval W.unop V.unop f α y)).trans
          ((hscaled_val i W.unop α _).symm.trans
            (hval W.unop V.unop f (scaled i W.unop α) y).symm))
⟩⟩
  refine ⟨η, ?_, ?_⟩
  · rw [TopCat.Sheaf.isPartitionOfUnity_iff]
    refine ⟨fun i => ⟨(tsupport (ρ i))ᶜ, isClosed_closure.isOpen_compl⟩, ?_, ?_, ?_⟩
    · intro i
      apply eq_top_iff.mpr
      intro x _
      rw [Opens.mem_sup]
      by_cases hx : x ∈ tsupport (ρ i)
      · exact Or.inl (hρ i hx)
      · exact Or.inr hx
    · intro i W hW
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      apply Subtype.ext
      apply Subtype.ext
      funext y
      have hρ0 : ρ i (y : Y) = 0 := by
        by_contra hne
        have hyV : (y : Y) ∉ tsupport (ρ i) := hW y.2
        exact hyV (subset_tsupport _ (Function.mem_support.mpr hne))
      exact (hscaled_val i W α y).trans (by
        show ((ρ i (y : Y) : ℝ) : ℂ) • α.1.1 y =
          (0 : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms
            (F := ℂ) p r).1.1 y
        simp [hρ0])
    · intro x
      obtain ⟨t, htnhds, htfin⟩ := ρ.locallyFinite' x
      refine ⟨⟨interior t, isOpen_interior⟩, mem_interior_iff_mem_nhds.mpr htnhds,
        htfin.toFinset, ?_, ?_⟩
      · intro i hi y hy
        by_contra hyts
        have hyts2 : y ∈ closure (Function.support (ρ i)) := by
          by_contra hc
          exact hyts hc
        obtain ⟨z, hzint, hzsupp⟩ :=
          mem_closure_iff.mp hyts2 _ isOpen_interior hy
        exact hi ((Set.Finite.mem_toFinset htfin).mpr ⟨z, hzsupp, interior_subset hzint⟩)
      · intro W hW
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        apply Subtype.ext
        apply Subtype.ext
        funext y
        have hsupp : Function.support (fun i => ρ i (y : Y)) ⊆ ↑htfin.toFinset := by
          intro i hi
          exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset htfin).mpr
            ⟨(y : Y), hi, interior_subset (hW y.2)⟩)
        have hsum1 : ∑ i ∈ htfin.toFinset, ρ i (y : Y) = 1 := by
          have h := finsum_eq_sum_of_support_subset (fun i => ρ i (y : Y)) hsupp
          rw [ρ.sum_eq_one (Set.mem_univ _)] at h
          exact h.symm
        have hcast : (∑ i ∈ htfin.toFinset, ((ρ i (y : Y) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, hsum1]
          exact Complex.ofReal_one
        have hterm : ∀ i ∈ htfin.toFinset,
            ((η i).hom.app (Opposite.op W) α).1.1 y =
              ((ρ i (y : Y) : ℝ) : ℂ) • α.1.1 y :=
          fun i _ => hscaled_val i W α y
        exact (show ((∑ i ∈ htfin.toFinset, (η i).hom.app (Opposite.op W)) α).1.1 y =
              ∑ i ∈ htfin.toFinset, ((η i).hom.app (Opposite.op W) α).1.1 y from by
              simp [Finset.sum_apply, Submodule.coe_sum]
              show ((∑ c ∈ htfin.toFinset, scaled c W α).1.1 y) =
                ∑ x ∈ htfin.toFinset, ((scaled x W α).1.1 y)
              simp only [Submodule.coe_sum, Finset.sum_apply]).trans
            ((Finset.sum_congr rfl hterm).trans
              (Finset.sum_smul.symm.trans (by rw [hcast]; exact one_smul _ _)))
  · intro i W α x
    exact hscaled_val i W α x

end

