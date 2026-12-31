module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.homeomorphic_closed_immersion_nilpotent_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.nilpotent_picard_lifting_induction
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Fintype.Order
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective"]
theorem HodgeAtoms.picard_class_surjective_for_homeomorphic_closed_immersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [hclosed : IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [hZnoeth : IsNoetherian Z]
    [hXnoeth : IsNoetherian X] (hXdim : topologicalKrullDim X ≤ 1)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk M := by
  obtain ⟨n, hn, hker⟩ :=
    HodgeAtoms.homeomorphic_closed_immersion_kernel_is_nilpotent i hhomeo
  obtain ⟨L, hL, ⟨e⟩⟩ :=
    HodgeAtoms.nilpotent_picard_lifting_induction i hclosed hXdim ⟨n, hn, hker⟩ M.obj M.property
  refine ⟨⟨L, hL⟩, ?_⟩
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
  exact ⟨CategoryTheory.eqToIso
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj i ⟨L, hL⟩) ≪≫ e⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved"]
theorem HodgeAtoms.affine_section_basis_preserved_across_homeomorphic_closed_immersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [hclosed : IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [hZnoeth : IsNoetherian Z]
    [hXnoeth : IsNoetherian X] (_hXdim : topologicalKrullDim X ≤ 1)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z)
    (hM : HodgeAtoms.HasAffineSectionBasis Z M)
    (hclass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M) :
    ∃ n : ℕ, 0 < n ∧
      ∃ Lpow : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        HodgeAtoms.HasAffineSectionBasis X Lpow ∧
          TauCeti.AlgebraicGeometry.LineBundleClass.mk Lpow =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n := by
  have hpreserved :=
    HodgeAtoms.affine_section_basis_invariant_under_homeomorphic_closed_immersion
      i hhomeo L M hclass
  refine ⟨1, by norm_num, L, hpreserved.mpr hM, ?_⟩
  simp

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.pullback_tensor_power_universe_general"]
theorem HodgeAtoms.pullback_tensor_power_universe_general
    {C Y : Scheme.{u}} (j : C ⟶ Y) (n : ℕ) (hn : 1 ≤ n)
    (L L' : Y.Modules)
    (hL : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L)
    (hL' : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L')
    (hIso : L ≅ Nat.rec (motive := fun _ => Y.Modules) L'
      (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') (n - 1)) :
    TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
        ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L) ∧
      TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
        ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L') ∧
      Nonempty
        (((AlgebraicGeometry.Scheme.Modules.pullback j).obj L) ≅
          Nat.rec (motive := fun _ => C.Modules)
              ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L')
            (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P
              ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L')) (n - 1)) := by
  let F := AlgebraicGeometry.Scheme.Modules.pullback j
  have hPullL : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) (F.obj L) :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C Y j L hL
  have hPullL' : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) (F.obj L') :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C Y j L' hL'
  have hpow (k : ℕ) :
      Nonempty
        (F.obj (Nat.rec (motive := fun _ => Y.Modules) L'
          (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') k) ≅
          Nat.rec (motive := fun _ => C.Modules) (F.obj L')
            (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P (F.obj L')) k) := by
    induction k with
    | zero => exact ⟨CategoryTheory.Iso.refl _⟩
    | succ k ih =>
        obtain ⟨θ, _⟩ :=
          «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
            j
            (Nat.rec (motive := fun _ => Y.Modules) L'
              (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') k) L'
        exact ⟨θ ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft C.sheaf ih.some⟩
  refine ⟨hPullL, hPullL', ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)) with ⟨k, rfl⟩
  exact ⟨(F.mapIso hIso) ≪≫ (hpow k).some⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction"]
theorem HodgeAtoms.affine_section_basis_lifts_across_reduction
    {Z X : Scheme.{u}} (i : Z ⟶ X) [hclosed : IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [hZnoeth : IsNoetherian Z]
    [hXnoeth : IsNoetherian X] (hXdim : topologicalKrullDim X ≤ 1)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z)
    (hM : HodgeAtoms.HasAffineSectionBasis Z M) :
    ∃ n : ℕ, 0 < n ∧
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        ∃ Lpow : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
          HodgeAtoms.HasAffineSectionBasis X Lpow ∧
            TauCeti.AlgebraicGeometry.LineBundleClass.mk Lpow =
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n ∧
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
                ((TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n) =
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ n := by
  obtain ⟨L, hclass⟩ :=
    HodgeAtoms.picard_class_surjective_for_homeomorphic_closed_immersion
      i hhomeo hXdim M
  obtain ⟨n, hn, Lpow, hLpow, hLpowClass⟩ :=
    HodgeAtoms.affine_section_basis_preserved_across_homeomorphic_closed_immersion
      i hhomeo hXdim L M hM hclass
  refine ⟨n, hn, L, Lpow, hLpow, hLpowClass, ?_⟩
  let powerBundle : ∀ {Y : Scheme.{u}}, TauCeti.AlgebraicGeometry.InvertibleSheaf Y → ℕ →
      TauCeti.AlgebraicGeometry.InvertibleSheaf Y := fun {Y} A k =>
    Nat.rec A (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P A)
      (k - 1)
  have hpowerClass : ∀ {Y : Scheme.{u}}
      (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (k : ℕ), 1 ≤ k →
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (powerBundle A k) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ k := by
    intro Y A k hk
    have hrec : ∀ m : ℕ,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (Nat.rec A
            (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P A) m) =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        change TauCeti.AlgebraicGeometry.LineBundleClass.mk
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
              (Nat.rec A
                (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P A) m) A) = _
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct, ih]
        exact (pow_succ _ _).symm
    have hk' : k = Nat.succ (k - 1) := by omega
    rw [hk']
    exact hrec (k - 1)
  have hpowerObj : ∀ {Y : Scheme.{u}} (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
      (m : ℕ),
      (Nat.rec (motive := fun _ => TauCeti.AlgebraicGeometry.InvertibleSheaf Y) A
        (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P A) m).obj =
      Nat.rec (motive := fun _ => Y.Modules) A.obj
        (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P A.obj) m := by
    intro Y A m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          (Nat.rec (motive := fun _ => TauCeti.AlgebraicGeometry.InvertibleSheaf Y) A
            (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P A) m) A).obj = _
      simp only [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj, ih]
      rfl
  have hLpowRep : TauCeti.AlgebraicGeometry.LineBundleClass.mk Lpow =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (powerBundle L n) :=
    hLpowClass.trans (hpowerClass L n (by omega)).symm
  have hpowIso : Lpow.obj ≅
      Nat.rec L.obj
        (fun _ P => TauCeti.SheafOfModules.tensorProduct X.sheaf P L.obj) (n - 1) := by
    have hpowIso' : Lpow.obj ≅ (powerBundle L n).obj :=
      Classical.choice (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hLpowRep)
    rw [hpowerObj L (n - 1)] at hpowIso'
    exact hpowIso'
  have hpull := HodgeAtoms.pullback_tensor_power_universe_general i n (by omega)
    Lpow.obj L.obj Lpow.property L.property hpowIso
  have hpullIso : Nonempty
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj Lpow).obj ≅
        (powerBundle ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) n).obj) := by
    simpa only [powerBundle, hpowerObj,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] using hpull.2.2
  have hpullClass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj Lpow) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (powerBundle ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) n) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr hpullIso
  have hclassRep : TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M := by
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i L).symm.trans hclass
  calc
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        ((TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (powerBundle L n)) :=
      congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i) (hpowerClass L n (by omega)).symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk Lpow) :=
      congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i) hLpowRep.symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj Lpow) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (powerBundle ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) n) := hpullClass
    _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)) ^ n :=
      hpowerClass ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) n (by omega)
    _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ n := by rw [hclassRep]

end
