module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.log_pullback
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.marking_pullback_pow_iso_cotangent.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.Concepts

variable {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n)

/-- Restrict a comparison on an open neighbourhood to the given section. -/
theorem qrrFlowGRRRestrictOpen {X : Scheme.{0}} (s : S ⟶ X) (U : X.Opens)
    (h : Set.range s ⊆ U) (M N : X.Modules)
    (e : (Scheme.Modules.pullback U.ι).obj M ≅ (Scheme.Modules.pullback U.ι).obj N) :
    Nonempty ((Scheme.Modules.pullback s).obj M ≅ (Scheme.Modules.pullback s).obj N) := by
  have hu : Set.range s ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact h
  let t := IsOpenImmersion.lift U.ι s hu
  let c := Scheme.Modules.pullbackComp t U.ι ≪≫
    Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac U.ι s hu)
  exact ⟨(c.app M).symm ≪≫ (Scheme.Modules.pullback t).mapIso e ≪≫ c.app N⟩

/-- The dualizing sheaf along a marking is the marked cotangent line. -/
theorem qrrFlowGRRSectionOmega :
    let ω := (schemeNodalDualizingDescent (𝟙 S) P.toBase P.toBase (Category.comp_id _)).1
    Nonempty ((Scheme.Modules.pullback (P.marking i)).obj ω.obj ≅
      gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
  intro ω
  let U := P.toBase.smoothLocus
  let g := U.ι ≫ P.toBase
  have hu : Set.range (P.marking i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact P.range_marking_subset_smoothLocus i
  let t := IsOpenImmersion.lift U.ι (P.marking i) hu
  let c := Scheme.Modules.pullbackComp t U.ι ≪≫
    Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac U.ι (P.marking i) hu)
  have hg : U.ι ≫ P.toBase = g ≫ 𝟙 S := (Category.comp_id g).symm
  have he := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isOpenImmersion
    U.ι P.toBase g (𝟙 S) hg
  let d := asIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap U.ι P.toBase g (𝟙 S) hg)
  let a : (Scheme.Modules.pullback (P.marking i)).obj ω.obj ≅
      gwMarkedSectionCotangentLine g t :=
    (c.app ω.obj).symm ≪≫ (Scheme.Modules.pullback t).mapIso
      (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) P.toBase P.toBase (Category.comp_id _)) ≪≫
      eqToIso (gwMarkedSectionCotangentLine_eq g t).symm
  rw [gwMarkedSectionCotangentLine_eq_pullback] at a ⊢
  exact ⟨a ≪≫ (Scheme.Modules.pullback t).mapIso
    (gwCotangentΩIsoRelativeDifferentials g ≪≫ d.symm ≪≫
      (Scheme.Modules.pullback U.ι).mapIso (gwCotangentΩIsoRelativeDifferentials P.toBase).symm) ≪≫
    c.app _⟩

/-- Near a given marking, the product ideal restricts to its single factor. -/
theorem qrrFlowGRRMarkingOpen :
    ∃ U : P.total.Opens, Set.range (P.marking i) ⊆ U ∧
      (∏ j, (P.marking j).ker).comap U.ι = (P.marking i).ker.comap U.ι := by
  classical
  let V := fun j : Fin n => ((P.marking j).ker.support.compl : P.total.Opens)
  let U := (Finset.univ.erase i).inf V
  have hu (j : Fin n) (h : j ≠ i) : U ≤ V j :=
    Finset.inf_le (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  refine ⟨U, ?_, ?_⟩
  · intro y hy
    suffices h : ∀ j ∈ Finset.univ.erase i, y ∈ V j by
      simpa [U] using h
    intro j hj
    change y ∉ ((P.marking j).ker.support : Set P.total)
    rw [Stacks.AffineClosedUnion.support_ker_eq_range]
    exact Set.disjoint_left.mp (P.pairwise_disjoint_range (Finset.mem_erase.mp hj).1.symm) hy
  · rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)
    exact Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_eq_top_of_le_support_compl
      (P.marking j).ker (hu j hj)

/-- The full marking ideal restricts to the cotangent line at each mark. -/
theorem qrrFlowGRRMarkingIdeal :
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    Nonempty ((Scheme.Modules.pullback (P.marking i)).obj I.obj ≅
      gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
  intro I
  obtain ⟨U,hU,h⟩ := qrrFlowGRRMarkingOpen P i
  let J := ∏ j, (P.marking j).ker
  have hj : I.obj = J.sheaf :=
    P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf_obj
  obtain ⟨e⟩ := qrrFlowGRRRestrictOpen (P.marking i) U hU J.sheaf (P.marking i).ker.sheaf
    (asIso (J.pullbackSheafHom U.ι) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf h) ≪≫
      (asIso ((P.marking i).ker.pullbackSheafHom U.ι)).symm)
  have a := marking_pullback_pow_iso_cotangent P.toBase (P.marking i) (P.marking_comp_toBase i)
    (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier 1
  rw [pow_one] at a
  rw [hj]
  exact ⟨e ≪≫ a.some⟩

/-- The logarithmic dualizing line has trivial restriction to every marked section. -/
theorem qrrFlowGRRLogSection :
    let ω := (schemeNodalDualizingDescent (𝟙 S) P.toBase P.toBase (Category.comp_id _)).1
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    Nonempty ((InvertibleSheaf.pullback (P.marking i)).obj
      (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)) ≅ InvertibleSheaf.trivial S) := by
  intro ω I
  let f := P.marking i
  let e : (InvertibleSheaf.pullback f).obj ω ≅ (InvertibleSheaf.pullback f).obj I :=
    ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj f ω) ≪≫
      (qrrFlowGRRSectionOmega P i).some ≪≫ (qrrFlowGRRMarkingIdeal P i).some.symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj f I).symm)
  exact ⟨InvertibleSheaf.pullbackTensorProductIso f ω _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft e ≪≫
    InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso f I) ≪≫
    InvertibleSheaf.tensorDualIso _⟩

end HodgeAtoms
