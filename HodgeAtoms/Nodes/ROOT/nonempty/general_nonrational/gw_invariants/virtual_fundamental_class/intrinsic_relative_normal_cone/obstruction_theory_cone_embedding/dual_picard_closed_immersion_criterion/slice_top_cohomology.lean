module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import StacksCore.Algebra.Homology.QuasiIso
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightTExactCohomologyClass
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorDegreeZero
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedPullbackTopDegree
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeTensorNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Top cohomology of the derived pullback and local generators

Let `φ : R ⟶ S` be a morphism of ringed topoi presented on sites `(C, J)` and `(D, K)`, and let
`L = ringedToposTotalLeftPullback R S φ` be the total left derived pullback of module sheaves,
with ordinary pullback `L_0 = modulePullback R S φ`.

For a complex `C` with `H^i C = 0` for `i > n`, we prove naturally in `C` that
`H^n (L C) ≅ L_0 (H^n C)`.  The argument has three parts:

* a sheaf-free lemma: a right t-exact triangulated functor whose degree-zero left derived
  functor is `F` computes `H^n` as `F` on `H^n`, using truncation at `n`;
* the degree-zero comparison `singleFunctor 0 ⋙ L ⋙ H^0 ≅ L_0`, proved using flat K-flat
  resolutions and the comparison with the total left derived functor;
* if `H^n C` is quasi-coherent, then `L_0 (H^n C)` is quasi-coherent, hence carries local
  generators, and the same holds for `H^n (L C)`.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option linter.style.haveILetI false

namespace HodgeAtoms

universe w

section General

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- For a right-exact additive functor `F : A ⥤ B` between abelian categories with a
triangulated left derived functor `L` that is right t-exact (sends `D^{≤ m}` to `D^{≤ m}`) and
whose degree-zero derived functor is `F`, the `n`-th cohomology of `L C` is `F (H^n C)` for
`C ∈ D^{≤ n}`, naturally in `C`. -/
theorem homologyFunctor_leftDerived_of_isLE
    (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (hLE : ∀ (X : DerivedCategory A) (m : ℤ), X.IsLE m → (L.obj X).IsLE m)
    (h0 : DerivedCategory.singleFunctor A 0 ⋙ L ⋙ DerivedCategory.homologyFunctor B 0 ≅ F)
    (n : ℤ) :
    let P : ObjectProperty (DerivedCategory A) := fun X => X.IsLE n
    Nonempty ((P.ι ⋙ L ⋙ DerivedCategory.homologyFunctor B n) ≅
      (P.ι ⋙ DerivedCategory.homologyFunctor A n ⋙ F)) := by
  intro P
  classical
  let e1 : ∀ X : P.FullSubcategory,
      (DerivedCategory.homologyFunctor B n).obj (L.obj X.obj) ≅
        (DerivedCategory.homologyFunctor B n).obj
          (L.obj ((DerivedCategory.TStructure.t.truncGE n).obj X.obj)) := fun X => by
    haveI h : IsIso ((DerivedCategory.homologyFunctor B n).map
        (L.map ((DerivedCategory.TStructure.t.truncGEπ n).app X.obj))) :=
      Stacks.DerivedCategory.isIso_homologyFunctor_map_truncGEπ_of_isLE_obj
        L hLE X.obj n
    exact asIso ((DerivedCategory.homologyFunctor B n).map
      (L.map ((DerivedCategory.TStructure.t.truncGEπ n).app X.obj)))
  let e2 : ∀ X : P.FullSubcategory,
      (DerivedCategory.homologyFunctor B n).obj
          (L.obj ((DerivedCategory.TStructure.t.truncGE n).obj X.obj)) ≅
        (DerivedCategory.homologyFunctor B n).obj
          (L.obj ((DerivedCategory.singleFunctor A n).obj
            ((DerivedCategory.homologyFunctor A n).obj X.obj))) := fun X =>
    (DerivedCategory.homologyFunctor B n).mapIso
      (L.mapIso (Stacks.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology
        X.obj n X.property))
  let e3 : ∀ X : P.FullSubcategory,
      (DerivedCategory.homologyFunctor B n).obj
          (L.obj ((DerivedCategory.singleFunctor A n).obj
            ((DerivedCategory.homologyFunctor A n).obj X.obj))) ≅
        (DerivedCategory.homologyFunctor B 0).obj
          (L.obj ((DerivedCategory.singleFunctor A 0).obj
            ((DerivedCategory.homologyFunctor A n).obj X.obj))) := fun X =>
    (Stacks.DerivedCategory.singleFunctorCompHomologyFunctorShiftIsoOfEq L 0 n n
      (by omega)).app ((DerivedCategory.homologyFunctor A n).obj X.obj)
  let e4 : ∀ X : P.FullSubcategory,
      (DerivedCategory.homologyFunctor B 0).obj
          (L.obj ((DerivedCategory.singleFunctor A 0).obj
            ((DerivedCategory.homologyFunctor A n).obj X.obj))) ≅
        F.obj ((DerivedCategory.homologyFunctor A n).obj X.obj) := fun X =>
    h0.app ((DerivedCategory.homologyFunctor A n).obj X.obj)
  let component : ∀ X : P.FullSubcategory,
      (P.ι ⋙ L ⋙ DerivedCategory.homologyFunctor B n).obj X ≅
        (P.ι ⋙ DerivedCategory.homologyFunctor A n ⋙ F).obj X := fun X =>
    e1 X ≪≫ e2 X ≪≫ e3 X ≪≫ e4 X
  refine ⟨NatIso.ofComponents component ?_⟩
  intro X Y f
  let X₀ : DerivedCategory A := X.obj
  let Y₀ : DerivedCategory A := Y.obj
  have hX : X₀.IsLE n := X.property
  have hY : Y₀.IsLE n := Y.property
  have hnat1 :
      (DerivedCategory.homologyFunctor B n).map (L.map f.hom) ≫
        (e1 Y).hom =
      (e1 X).hom ≫
        (DerivedCategory.homologyFunctor B n).map
          (L.map ((DerivedCategory.TStructure.t.truncGE n).map f.hom)) := by
    have h := (DerivedCategory.TStructure.t.truncGEπ_naturality n f.hom)
    have h' := congrArg (fun g => (DerivedCategory.homologyFunctor B n).map (L.map g)) h
    simp only [Functor.map_comp] at h'
    simpa [e1] using h'.symm
  have hnat2 :
      (DerivedCategory.homologyFunctor B n).map
        (L.map ((DerivedCategory.TStructure.t.truncGE n).map f.hom)) ≫
        (e2 Y).hom =
      (e2 X).hom ≫
        (DerivedCategory.homologyFunctor B n).map
          (L.map ((DerivedCategory.singleFunctor A n).map
            ((DerivedCategory.homologyFunctor A n).map f.hom))) := by
    have h := Stacks.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology_hom_naturality
      f.hom n hX hY
    have h' := congrArg (fun g => (DerivedCategory.homologyFunctor B n).map (L.map g)) h
    simp only [Functor.map_comp] at h'
    simpa [e2] using h'
  have hnat3 :
      (DerivedCategory.homologyFunctor B n).map
        (L.map ((DerivedCategory.singleFunctor A n).map
          ((DerivedCategory.homologyFunctor A n).map f.hom))) ≫
        (e3 Y).hom =
      (e3 X).hom ≫
        (DerivedCategory.homologyFunctor B 0).map
          (L.map ((DerivedCategory.singleFunctor A 0).map
            ((DerivedCategory.homologyFunctor A n).map f.hom))) := by
    have h := (Stacks.DerivedCategory.singleFunctorCompHomologyFunctorShiftIsoOfEq L 0 n n
      (by omega)).hom.naturality ((DerivedCategory.homologyFunctor A n).map f.hom)
    simpa [e3] using h
  have hnat4 :
      (DerivedCategory.homologyFunctor B 0).map
        (L.map ((DerivedCategory.singleFunctor A 0).map
          ((DerivedCategory.homologyFunctor A n).map f.hom))) ≫
        (e4 Y).hom =
      (e4 X).hom ≫ F.map ((DerivedCategory.homologyFunctor A n).map f.hom) := by
    exact h0.hom.naturality ((DerivedCategory.homologyFunctor A n).map f.hom)
  simp only [Functor.comp_map, ObjectProperty.ι_map]
  simp only [component, Iso.trans_hom, Category.assoc]
  calc (DerivedCategory.homologyFunctor B n).map (L.map f.hom) ≫
        ((e1 Y).hom ≫ ((e2 Y).hom ≫ ((e3 Y).hom ≫ (e4 Y).hom)))
      = ((DerivedCategory.homologyFunctor B n).map (L.map f.hom) ≫
          (e1 Y).hom) ≫ ((e2 Y).hom ≫ ((e3 Y).hom ≫ (e4 Y).hom)) := by
        rw [Category.assoc]
    _ = ((e1 X).hom ≫
          (DerivedCategory.homologyFunctor B n).map
            (L.map ((DerivedCategory.TStructure.t.truncGE n).map f.hom))) ≫
          ((e2 Y).hom ≫ ((e3 Y).hom ≫ (e4 Y).hom)) := by
        rw [hnat1]
    _ = (e1 X).hom ≫
          ((DerivedCategory.homologyFunctor B n).map
            (L.map ((DerivedCategory.TStructure.t.truncGE n).map f.hom)) ≫
            ((e2 Y).hom ≫ ((e3 Y).hom ≫ (e4 Y).hom))) := by
        rw [Category.assoc]
    _ = (e1 X).hom ≫
          (((DerivedCategory.homologyFunctor B n).map
            (L.map ((DerivedCategory.TStructure.t.truncGE n).map f.hom)) ≫
            (e2 Y).hom) ≫ ((e3 Y).hom ≫ (e4 Y).hom)) := by
        simp only [Category.assoc]
    _ = (e1 X).hom ≫
          (((e2 X).hom ≫
            (DerivedCategory.homologyFunctor B n).map
              (L.map ((DerivedCategory.singleFunctor A n).map
                ((DerivedCategory.homologyFunctor A n).map f.hom)))) ≫
            ((e3 Y).hom ≫ (e4 Y).hom)) := by
        rw [hnat2]
    _ = (e1 X).hom ≫
          ((e2 X).hom ≫
            ((DerivedCategory.homologyFunctor B n).map
              (L.map ((DerivedCategory.singleFunctor A n).map
                ((DerivedCategory.homologyFunctor A n).map f.hom))) ≫
              ((e3 Y).hom ≫ (e4 Y).hom))) := by
        rw [Category.assoc]
    _ = (e1 X).hom ≫
          ((e2 X).hom ≫
            (((DerivedCategory.homologyFunctor B n).map
              (L.map ((DerivedCategory.singleFunctor A n).map
                ((DerivedCategory.homologyFunctor A n).map f.hom))) ≫
              (e3 Y).hom) ≫ (e4 Y).hom)) := by
        simp only [Category.assoc]
    _ = (e1 X).hom ≫
          ((e2 X).hom ≫
            (((e3 X).hom ≫
              (DerivedCategory.homologyFunctor B 0).map
                (L.map ((DerivedCategory.singleFunctor A 0).map
                  ((DerivedCategory.homologyFunctor A n).map f.hom)))) ≫
              (e4 Y).hom)) := by
        rw [hnat3]
    _ = (e1 X).hom ≫
          ((e2 X).hom ≫
            ((e3 X).hom ≫
              ((DerivedCategory.homologyFunctor B 0).map
                (L.map ((DerivedCategory.singleFunctor A 0).map
                  ((DerivedCategory.homologyFunctor A n).map f.hom))) ≫
                (e4 Y).hom))) := by
        rw [Category.assoc]
    _ = (e1 X).hom ≫
          ((e2 X).hom ≫
            ((e3 X).hom ≫
              ((e4 X).hom ≫
                F.map ((DerivedCategory.homologyFunctor A n).map f.hom)))) := by
        rw [hnat4]

end General

section Pullback

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
  (φ : Sheaf.RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The degree-zero left derived module pullback of `φ` is the ordinary module pullback:
`singleFunctor 0 ⋙ ringedToposTotalLeftPullback R S φ ⋙ H^0 ≅ modulePullback R S φ`. -/
theorem ringedToposTotalLeftPullback_homologyZero :
    Nonempty (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0 ⋙
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ ⋙
      DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0 ≅
      CategoryTheory.Sheaf.modulePullback R S φ) := by
  classical
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let B := SheafOfModules.{w} (ringCatSheaf S)
  let F := CategoryTheory.Sheaf.modulePullback R S φ
  let L := CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ
  let c := ComplexShape.up ℤ
  let qA := HomotopyCategory.quotient A c
  let qB := HomotopyCategory.quotient B c
  let QhA := DerivedCategory.Qh (C := A)
  let QhB := DerivedCategory.Qh (C := B)
  let W := HomotopyCategory.quasiIso A c
  letI hAdd : F.Additive := Classical.choose
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let Fh := F.mapHomotopyCategory c
  let Fder := Fh ⋙ QhB
  letI hDer : Functor.HasLeftDerivedFunctor Fder W :=
    (Classical.choose_spec
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
  let L' : DerivedCategory A ⥤ DerivedCategory B :=
    Functor.totalLeftDerived Fder QhA W
  have hL : L' = L := by rfl
  let ε : QhA ⋙ L' ⟶ Fh ⋙ QhB :=
    Functor.totalLeftDerivedCounit Fder QhA W
  let eSrc : DerivedCategory.singleFunctor A 0 ≅
      HomotopyCategory.singleFunctor A 0 ⋙ QhA :=
    DerivedCategory.singleFunctorIsoCompQh A 0
  haveI : PreservesFiniteColimits F := by
    letI : PreservesColimitsOfSize.{0, 0} F := by
      let adj := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S φ
      exact adj.leftAdjoint_preservesColimits
    infer_instance
  let γ : DerivedCategory.singleFunctor A 0 ⋙ L' ⟶
      F ⋙ DerivedCategory.singleFunctor B 0 :=
    (Functor.isoWhiskerRight eSrc L').hom ≫
    (Functor.associator (HomotopyCategory.singleFunctor A 0) QhA L').hom ≫
    (Functor.whiskerLeft (HomotopyCategory.singleFunctor A 0) ε) ≫
    (Stacks.DerivedFunctor.mapSingleQhIso F 0).hom
  let cNat : DerivedCategory.singleFunctor A 0 ⋙ L' ⋙
      DerivedCategory.homologyFunctor B 0 ⟶ F :=
    (Functor.associator (DerivedCategory.singleFunctor A 0) L'
      (DerivedCategory.homologyFunctor B 0)).inv ≫
    Functor.whiskerRight γ (DerivedCategory.homologyFunctor B 0) ≫
    (Functor.associator F (DerivedCategory.singleFunctor B 0)
      (DerivedCategory.homologyFunctor B 0)).hom ≫
    (Functor.isoWhiskerLeft F
      (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0)).hom ≫
    (Functor.rightUnitor F).hom
  have hIso : ∀ M : A, IsIso (cNat.app M) := by
    intro M
    -- the resolution comparison
    obtain ⟨_, _, e, hcanon, _, _⟩ :=
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison R S φ
    let Kc : CochainComplex A ℤ := (CochainComplex.singleFunctor A 0).obj M
    have hKzero : ∀ i : ℤ, 0 < i → IsZero (Kc.X i) := fun i hi =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i (by omega)
    obtain ⟨r, hrzero⟩ := (FlatKResolution.exists R).2 Kc 0 (fun i hi => hKzero i hi)
    have hPstrict : r.P.IsStrictlyLE 0 :=
      (CochainComplex.isStrictlyLE_iff r.P 0).2 hrzero
    have hKstrict : Kc.IsStrictlyLE 0 :=
      (CochainComplex.isStrictlyLE_iff Kc 0).2 hKzero
    have hhom : IsIso (HomologicalComplex.homologyMap r.toK 0) :=
      (Stacks.quasiIso_iff_isIso_homologyMap r.toK).1 r.quasi_iso 0
    have hFP : IsIso (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK) 0) :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.isIso_homologyMap_map_of_isStrictlyLE
        F r.toK 0 hPstrict hKstrict hhom
    have hY : IsIso ((DerivedCategory.homologyFunctor B 0).map
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient B c).map
          ((F.mapHomologicalComplex c).map r.toK)))) :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.isIso_homologyFunctor_map_Qh_map_quotient_map_of_isIso_homologyMap
        ((F.mapHomologicalComplex c).map r.toK) 0 hFP
    have hFhQ : IsIso ((DerivedCategory.homologyFunctor B 0).map
        (DerivedCategory.Qh.map (Fh.map (qA.map r.toK)))) := by
      have hfac := (F.mapHomotopyCategoryFactors c).hom.naturality r.toK
      have hEq := congrArg (fun g =>
        (DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Qh.map g)) hfac
      simp only [Functor.map_comp] at hEq
      have hv : IsIso ((DerivedCategory.homologyFunctor B 0).map
          (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc))) := by
        infer_instance
      have hu : IsIso ((DerivedCategory.homologyFunctor B 0).map
          (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app r.P))) := by
        infer_instance
      have hXEq : (DerivedCategory.homologyFunctor B 0).map
          (DerivedCategory.Qh.map (Fh.map (qA.map r.toK))) =
          ((DerivedCategory.homologyFunctor B 0).map
            (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app r.P))) ≫
          ((DerivedCategory.homologyFunctor B 0).map
            (DerivedCategory.Qh.map ((HomotopyCategory.quotient B c).map
              ((F.mapHomologicalComplex c).map r.toK)))) ≫
          (CategoryTheory.inv ((DerivedCategory.homologyFunctor B 0).map
            (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc)))) := by
        have hEq' : (DerivedCategory.homologyFunctor B 0).map
            (DerivedCategory.Qh.map (Fh.map (qA.map r.toK))) ≫
            ((DerivedCategory.homologyFunctor B 0).map
              (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc))) =
            ((DerivedCategory.homologyFunctor B 0).map
              (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app r.P))) ≫
            ((DerivedCategory.homologyFunctor B 0).map
              (DerivedCategory.Qh.map ((HomotopyCategory.quotient B c).map
                ((F.mapHomologicalComplex c).map r.toK)))) := hEq
        calc (DerivedCategory.homologyFunctor B 0).map
              (DerivedCategory.Qh.map (Fh.map (qA.map r.toK)))
            = ((DerivedCategory.homologyFunctor B 0).map
                (DerivedCategory.Qh.map (Fh.map (qA.map r.toK))) ≫
                ((DerivedCategory.homologyFunctor B 0).map
                  (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc)))) ≫
                (CategoryTheory.inv ((DerivedCategory.homologyFunctor B 0).map
                  (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc)))) := by
                rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          _ = (((DerivedCategory.homologyFunctor B 0).map
                (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app r.P))) ≫
                ((DerivedCategory.homologyFunctor B 0).map
                  (DerivedCategory.Qh.map ((HomotopyCategory.quotient B c).map
                    ((F.mapHomologicalComplex c).map r.toK))))) ≫
                (CategoryTheory.inv ((DerivedCategory.homologyFunctor B 0).map
                  (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors c).hom.app Kc)))) := by
                rw [hEq']
          _ = _ := by simp only [Category.assoc]
      rw [hXEq]
      infer_instance
    have hQhiso : IsIso (QhA.map (qA.map r.toK)) :=
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.isIso_Qh_map_quotient_map r.toK r.quasi_iso
    have hε : IsIso ((DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj Kc))) := by
      have hnat := ε.naturality (qA.map r.toK)
      have hEq := congrArg (fun g =>
        (DerivedCategory.homologyFunctor B 0).map g) hnat
      simp only [Functor.map_comp] at hEq
      have hXiso : IsIso ((DerivedCategory.homologyFunctor B 0).map
          (L'.map (QhA.map (qA.map r.toK)))) := by
        infer_instance
      have hue : IsIso ((DerivedCategory.homologyFunctor B 0).map
          (ε.app (qA.obj r.P))) := by
        have hcan := hcanon Kc r
        have hcan' : L'.map (QhA.map (qA.map r.toK)) ≫ (e Kc r).hom =
            ε.app (qA.obj r.P) := by
          simpa using hcan
        rw [← hcan']
        infer_instance
      have hEq' : (DerivedCategory.homologyFunctor B 0).map
            (L'.map (QhA.map (qA.map r.toK))) ≫
            ((DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj Kc))) =
          ((DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj r.P))) ≫
            ((DerivedCategory.homologyFunctor B 0).map
              (QhB.map (Fh.map (qA.map r.toK)))) := hEq
      have hveq : (DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj Kc)) =
          (CategoryTheory.inv ((DerivedCategory.homologyFunctor B 0).map
            (L'.map (QhA.map (qA.map r.toK))))) ≫
          ((DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj r.P))) ≫
          ((DerivedCategory.homologyFunctor B 0).map
            (QhB.map (Fh.map (qA.map r.toK)))) := by
        calc (DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj Kc))
            = (CategoryTheory.inv ((DerivedCategory.homologyFunctor B 0).map
                (L'.map (QhA.map (qA.map r.toK))))) ≫
              (((DerivedCategory.homologyFunctor B 0).map
                (L'.map (QhA.map (qA.map r.toK)))) ≫
                ((DerivedCategory.homologyFunctor B 0).map (ε.app (qA.obj Kc)))) := by
                rw [IsIso.inv_hom_id_assoc]
          _ = _ := by rw [hEq']
      rw [hveq]
      infer_instance
    have hH0γ : IsIso ((DerivedCategory.homologyFunctor B 0).map (γ.app M)) := by
      let H := DerivedCategory.homologyFunctor B 0
      have hγfac : γ.app M =
          L'.map (eSrc.hom.app M) ≫
          (Functor.associator (HomotopyCategory.singleFunctor A 0) QhA L').hom.app M ≫
          ε.app (qA.obj Kc) ≫
          (Stacks.DerivedFunctor.mapSingleQhIso F 0).hom.app M := by
        simp [γ, qA, Kc, QhA]
        rfl
      have h1 : IsIso (H.map
          (L'.map (eSrc.hom.app M))) := by infer_instance
      have h2 : IsIso (H.map
          ((Functor.associator (HomotopyCategory.singleFunctor A 0) QhA L').hom.app M)) := by
        infer_instance
      have h4 : IsIso (H.map
          ((Stacks.DerivedFunctor.mapSingleQhIso F 0).hom.app M)) := by
        infer_instance
      have hcomp : H.map (ε.app (qA.obj Kc) ≫
          (Stacks.DerivedFunctor.mapSingleQhIso F 0).hom.app M) =
          H.map (ε.app (qA.obj Kc)) ≫
            H.map ((Stacks.DerivedFunctor.mapSingleQhIso F 0).hom.app M) :=
        H.map_comp _ _
      have hcd : IsIso (H.map (ε.app (qA.obj Kc) ≫
          (Stacks.DerivedFunctor.mapSingleQhIso F 0).hom.app M)) := by
        rw [hcomp]
        exact IsIso.comp_isIso' hε h4
      rw [hγfac, H.map_comp, H.map_comp]
      exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 hcd)
    have hcNatfac : cNat.app M =
        (Functor.associator (DerivedCategory.singleFunctor A 0) L'
          (DerivedCategory.homologyFunctor B 0)).inv.app M ≫
        (DerivedCategory.homologyFunctor B 0).map (γ.app M) ≫
        (Functor.associator F (DerivedCategory.singleFunctor B 0)
          (DerivedCategory.homologyFunctor B 0)).hom.app M ≫
        (Functor.isoWhiskerLeft F
          (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0)).hom.app M ≫
        (Functor.rightUnitor F).hom.app M := by
      simp [cNat, NatTrans.comp_app]
    rw [hcNatfac]
    infer_instance
  let h0 : DerivedCategory.singleFunctor A 0 ⋙ L' ⋙
      DerivedCategory.homologyFunctor B 0 ≅ F :=
    NatIso.ofComponents (fun M => asIso (cNat.app M))
      (fun {M N} f => cNat.naturality f)
  have h0L : DerivedCategory.singleFunctor A 0 ⋙ L ⋙
      DerivedCategory.homologyFunctor B 0 ≅ F := by
    rw [← hL]
    exact h0
  exact ⟨by simpa only [L, F] using h0L⟩

omit [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] in
/-- Pullback of module sheaves along a morphism of ringed topoi preserves quasi-coherence
(in Mathlib's sense). -/
theorem modulePullback_isQuasicoherent
    (M : SheafOfModules.{w} (ringCatSheaf R)) [M.IsQuasicoherent] :
    ((CategoryTheory.Sheaf.modulePullback R S φ).obj M).IsQuasicoherent := by
  classical
  letI : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w} := fun X =>
    (plusPlusAdjunction (J.over X) AddCommGrpCat.{w}).isRightAdjoint
  letI : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w} := fun _ => by
    infer_instance
  letI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w} := fun X =>
    (plusPlusAdjunction (K.over X) AddCommGrpCat.{w}).isRightAdjoint
  letI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w} := fun _ => by
    infer_instance
  have h1 : ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj M).IsQuasicoherent :=
    CategoryTheory.Sheaf.moduleInverseImage_isQuasicoherent φ.geometric R M inferInstance
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have h2 := CategoryTheory.Sheaf.scalarExtension_isQuasicoherent α
    ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj M) h1
  exact h2

/-- Naturality in `C` of the top cohomology comparison
`H^n (ringedToposTotalLeftPullback R S φ C) ≅ modulePullback R S φ (H^n C)` on complexes
with cohomology vanishing in degrees above `n`. -/
theorem homologyFunctor_ringedToposTotalLeftPullback_natural (n : ℤ) :
    let P : ObjectProperty (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :=
      fun X => X.IsLE n
    Nonempty ((P.ι ⋙ CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n) ≅
      (P.ι ⋙ DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙
        CategoryTheory.Sheaf.modulePullback R S φ)) := by
  classical
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let B := SheafOfModules.{w} (ringCatSheaf S)
  let F := CategoryTheory.Sheaf.modulePullback R S φ
  let L := CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ
  haveI hAdd : F.Additive := Classical.choose
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ)
  obtain ⟨⟨hCS, hTri⟩, hLE, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures R S φ
  letI : L.CommShift ℤ := hCS
  letI : L.IsTriangulated := hTri
  have hLE' : ∀ (X : DerivedCategory A) (m : ℤ), X.IsLE m → (L.obj X).IsLE m := by
    intro X m hX
    exact hLE m X hX
  obtain ⟨h0⟩ := ringedToposTotalLeftPullback_homologyZero R S φ
  exact homologyFunctor_leftDerived_of_isLE F L hLE' h0 n

/-- For a complex `C` with `H^i C = 0` for `i > n`, `H^n` of the derived pullback is the
ordinary pullback of `H^n C`. -/
theorem homologyFunctor_ringedToposTotalLeftPullback
    (n : ℤ) (C : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))
    (hC : ∀ i : ℤ, n < i →
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) i).obj C)) :
    Nonempty ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).obj C) ≅
      (CategoryTheory.Sheaf.modulePullback R S φ).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj C)) := by
  have hLE : C.IsLE n := (DerivedCategory.isLE_iff C n).2 hC
  obtain ⟨e⟩ := homologyFunctor_ringedToposTotalLeftPullback_natural (R := R) (S := S) (φ := φ) n
  exact ⟨e.app ⟨C, hLE⟩⟩

omit [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] in
/-- The pullback of a quasi-coherent module sheaf along a morphism of ringed topoi carries
local generators. -/
theorem ringedToposModulePullback_localGeneratorsData
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} (ringCatSheaf R)) [M.IsQuasicoherent] :
    Nonempty (((CategoryTheory.Sheaf.modulePullback R S φ).obj M).LocalGeneratorsData.{w}) := by
  haveI hN : ((CategoryTheory.Sheaf.modulePullback R S φ).obj M).IsQuasicoherent :=
    modulePullback_isQuasicoherent R S φ M
  obtain ⟨q⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M :=
    (CategoryTheory.Sheaf.modulePullback R S φ).obj M)
  exact ⟨q.localGeneratorsData⟩

/-- For `C` in degrees `≤ n` with `H^n C` quasi-coherent, the sheaf
`H^n (ringedToposTotalLeftPullback R S φ C)` carries local generators. -/
theorem homologyFunctor_ringedToposTotalLeftPullback_localGeneratorsData
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (n : ℤ) (C₀ : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))
    (hC₀ : ∀ i : ℤ, n < i →
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) i).obj C₀))
    [((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj C₀).IsQuasicoherent] :
    Nonempty (((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj
      ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).obj C₀)).LocalGeneratorsData.{w}) := by
  obtain ⟨e⟩ := homologyFunctor_ringedToposTotalLeftPullback (R := R) (S := S) (φ := φ) n C₀ hC₀
  obtain ⟨q⟩ := ringedToposModulePullback_localGeneratorsData R S φ
    ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj C₀)
  exact ⟨q.ofIsIso e.inv⟩

end Pullback

end HodgeAtoms

