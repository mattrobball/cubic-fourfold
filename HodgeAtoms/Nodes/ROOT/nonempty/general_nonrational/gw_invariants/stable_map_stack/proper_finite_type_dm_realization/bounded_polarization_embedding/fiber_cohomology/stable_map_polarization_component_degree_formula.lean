module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.cohomology_iso
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The degree of the stable-map polarization on a normalized component of a genus-zero
prestable curve is its log-canonical degree plus three times the degree of the target sheaf. -/
@[blueprint "stable_map_polarization_component_degree_formula"]
theorem stableMapPolarization_componentDegree_formula
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y) (H : InvertibleSheaf Y)
    (hgenus : Stack.GenusZero P.toBase)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
    let s_v := HodgeAtoms.specialPointCount P hv.1.genericPoint
    let d_v := InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
    let a_v := InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H))
    a_v = -2 + (s_v : ℤ) + 3 * d_v := by
  classical
  dsimp only
  let g := P.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
  let s_v := HodgeAtoms.specialPointCount P hv.1.genericPoint
  let d_v := InvertibleSheaf.eulerDegree K
    ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
  let a_v := InvertibleSheaf.eulerDegree K
    ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H))
  let ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) P.toBase P.toBase
    (Category.comp_id P.toBase)).1
  let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
  let H3 : InvertibleSheaf Y :=
    InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
  let A : Set g.normalization := {x : g.normalization | ν x ∉ P.toBase.smoothLocus}
  let B : Set g.normalization :=
    {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (P.marking j)}
  -- instances on the normalization
  have hInt : IsIntegral g.normalization := inferInstance
  haveI hFinν : IsFinite ν :=
    isFinite_fromNormalization_fromSpecResidueField K P.toBase hv.1.genericPoint
  haveI hProp : IsProper (g.normalization ↘ Spec (.of K)) := by
    have h : IsProper (ν ≫ P.toBase) := inferInstance
    exact h
  haveI hRelDim : RelativeDimensionLE 1 (g.normalization ↘ Spec (.of K)) := by
    have h : RelativeDimensionLE (0 + 1) (ν ≫ P.toBase) := inferInstance
    exact h
  haveI hFd1 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K P.toBase
      hv.1.genericPoint
  haveI hFd0 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 0) := by
    have hdim : topologicalKrullDim g.normalization ≤ 1 :=
      (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
        (g.normalization ↘ Spec (.of K))).mp hRelDim
    exact Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      K hdim 0
  -- tensor additivity of euler degree on the normalization
  have hAdd : ∀ L M : InvertibleSheaf g.normalization,
      InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct L M) =
        InvertibleSheaf.eulerDegree K L + InvertibleSheaf.eulerDegree K M := by
    intro L M
    have h := LineBundleClass.eulerDegree_mul_of_isIntegral K
      (LineBundleClass.mk L) (LineBundleClass.mk M)
    simpa only [← LineBundleClass.mk_tensorProduct, LineBundleClass.eulerDegree_mk] using h
  -- the three summands
  have hgenus0 : (g.normalization.genus K : ℤ) = 0 := by
    have hZ : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit
          (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1) :=
      hgenus K (𝟙 (Spec (.of K)))
    haveI : IsIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) := inferInstance
    letI : (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).Over (Spec (.of K)) :=
      ⟨Limits.pullback.snd _ _⟩
    let φ : Limits.pullback P.toBase (𝟙 (Spec (.of K))) ≅ P.total :=
      asIso (Limits.pullback.fst _ _)
    haveI : φ.hom.IsOver (Spec (.of K)) := ⟨by
      show Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))) ≫ P.toBase =
        Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))
      rw [Limits.pullback.condition]
      simp⟩
    obtain ⟨e⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso K φ 1
    haveI hZtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (Limits.pullback P.toBase (𝟙 (Spec (.of K))))).obj 1) := by
      rw [InvertibleSheaf.trivial_obj]
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit
          (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1).mpr hZ
    haveI hPtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial P.total).obj 1) :=
      ⟨fun a b ↦ by
        have hab : e.symm a = e.symm b := Subsingleton.elim _ _
        calc a = e (e.symm a) := (LinearEquiv.apply_symm_apply e a).symm
          _ = e (e.symm b) := by rw [hab]
          _ = b := LinearEquiv.apply_symm_apply e b⟩
    have hPunit : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit P.total.ringCatSheaf) 1) := by
      have h := hPtriv
      rw [InvertibleSheaf.trivial_obj] at h
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf) 1).mp h
    have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
      K P.toBase hPunit hv
    have h0 : g.normalization.genus K = 0 := by
      rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
        Scheme.Modules.finrank_cohomology_congr K
          (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1]
      let := Scheme.Modules.cohomologyBaseModule K g.normalization
        (SheafOfModules.unit g.normalization.ringCatSheaf) 1
      haveI := hsub
      exact Module.finrank_zero_of_subsingleton
    rw [h0]
    simp
  have hωdeg : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj ω) =
      2 * (g.normalization.genus K : ℤ) - 2 + (A.ncard : ℤ) :=
    nodal_dualizing_pullback_component_degree K P.total P.toBase v hv
  have hIdeg : InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)) =
      (B.ncard : ℤ) :=
    marking_divisor_pullback_component_degree K n P v hv
  have hHdeg : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) =
      3 * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H) := by
    have eOuter : ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) ≅
        InvertibleSheaf.tensorProduct
          ((InvertibleSheaf.pullback (ν ≫ f)).obj (InvertibleSheaf.tensorProduct H H))
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H) :=
      InvertibleSheaf.pullbackTensorProductIso (ν ≫ f) (InvertibleSheaf.tensorProduct H H) H
    have eInner : ((InvertibleSheaf.pullback (ν ≫ f)).obj (InvertibleSheaf.tensorProduct H H)) ≅
        InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H) :=
      InvertibleSheaf.pullbackTensorProductIso (ν ≫ f) H H
    have eTot : ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) ≅
        InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
            ((InvertibleSheaf.pullback (ν ≫ f)).obj H))
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H) :=
      eOuter ≪≫ InvertibleSheaf.tensorProductCongrLeft eInner
    have eObj : (((InvertibleSheaf.pullback (ν ≫ f)).obj H3)).obj ≅
        (InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
            ((InvertibleSheaf.pullback (ν ≫ f)).obj H))
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H)).obj :=
      (ObjectProperty.ι _).mapIso eTot
    have hCongr := InvertibleSheaf.eulerDegree_congr K eObj
    have hAdd1 := hAdd
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
        ((InvertibleSheaf.pullback (ν ≫ f)).obj H))
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
    have hAdd2 := hAdd ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
    rw [hCongr, hAdd1, hAdd2]
    ring
  have hstab : a_v = InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj ω) +
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)) +
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) := by
    have eLeft : ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.tensorProduct ω
          (InvertibleSheaf.dual I))) ≅
        InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj ω)
          ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)) :=
      InvertibleSheaf.pullbackTensorProductIso ν ω (InvertibleSheaf.dual I)
    have eRight : ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback f).obj H3)) ≅
        ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) :=
      (InvertibleSheaf.pullbackComp ν f).app H3
    have eTot : ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H)) ≅
        InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj ω)
            ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)))
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H3) := by
      unfold stableMapPolarization
      change ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I))
          ((InvertibleSheaf.pullback f).obj H3))) ≅ _
      exact InvertibleSheaf.pullbackTensorProductIso ν _ _ ≪≫
        InvertibleSheaf.tensorProductCongrLeft eLeft ≪≫
        InvertibleSheaf.tensorProductCongrRight eRight
    have eObj : (((InvertibleSheaf.pullback ν).obj
          (stableMapPolarization P f H))).obj ≅
        (InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj ω)
            ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)))
          ((InvertibleSheaf.pullback (ν ≫ f)).obj H3)).obj :=
      (ObjectProperty.ι _).mapIso eTot
    have hCongr := InvertibleSheaf.eulerDegree_congr K eObj
    have hAdd1 := hAdd
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj ω)
        ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I)))
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H3)
    have hAdd2 := hAdd ((InvertibleSheaf.pullback ν).obj ω)
      ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual I))
    change InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H)) = _
    rw [hCongr, hAdd1, hAdd2]
  -- special point count splits
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x hxA hxB
    obtain ⟨j, hj⟩ := hxB
    exact hxA (P.range_marking_subset_smoothLocus j hj)
  have hfinA : A.Finite := by
    have hfinC : ((P.toBase.smoothLocus : Set P.total)ᶜ).Finite :=
      Scheme.finite_compl_smoothLocus P.total
        P.prestableFamily.atWorstNodalOfRelativeDimensionOne
    have hAeq : A = ν ⁻¹' ((P.toBase.smoothLocus : Set P.total)ᶜ) := rfl
    rw [hAeq]
    exact ν.finite_preimage hfinC
  have hfinB : B.Finite := by
    have hfinRange : (⋃ j : Fin n, Set.range (P.marking j)).Finite :=
      Set.finite_iUnion fun j ↦ Set.finite_range _
    have hsub : B ⊆ ν ⁻¹' (⋃ j : Fin n, Set.range (P.marking j)) := by
      rintro x ⟨j, hj⟩
      exact Set.mem_iUnion_of_mem j hj
    exact (ν.finite_preimage hfinRange).subset hsub
  have hcard : (s_v : ℤ) = (A.ncard : ℤ) + (B.ncard : ℤ) := by
    have hs : s_v = (A ∪ B).ncard := rfl
    rw [hs, Set.ncard_union_eq hdisj hfinA hfinB]
    push_cast
    ring
  change a_v = -2 + (s_v : ℤ) + 3 * d_v
  rw [hstab, hωdeg, hIdeg, hHdeg, hgenus0]
  have hd : d_v = InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H) := rfl
  linarith [hcard, hd]

end HodgeAtoms
