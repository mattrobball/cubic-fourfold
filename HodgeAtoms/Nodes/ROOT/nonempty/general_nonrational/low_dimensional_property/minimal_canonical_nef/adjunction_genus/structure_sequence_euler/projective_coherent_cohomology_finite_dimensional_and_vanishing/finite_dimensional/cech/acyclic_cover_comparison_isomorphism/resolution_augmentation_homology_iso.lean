module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_total_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.cech_column_quasi_iso
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation

@[expose] public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- For a family of opens whose nonempty finite intersections have no higher cohomology for `F`,
the Čech augmentation `b` into the total complex of the Čech bicomplex of an injective resolution
of `F` is an isomorphism on homology in every degree. -/
@[blueprint "cech_resolution_augmentation_homology_iso"]
theorem cechResolutionAugmentation_homology_isIso
    (X : TopCat.{0}) (I : Type) (U : I → TopologicalSpace.Opens X)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (h_acyclic : ∀ (J : Finset I), J.Nonempty → ∀ (q : ℕ), 0 < q →
      Subsingleton (CategoryTheory.Sheaf.H ((⨅ j ∈ J, U j).sheafRestrict.obj F) q))
    (R : CategoryTheory.InjectiveResolution F) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (cechResolutionAugmentation I U F R) n) := by
  let C_U :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
  let : C_U.PreservesZeroMorphisms :=
    cechResolutionAugmentation_preservesZeroMorphisms I U
  let S := ((CochainComplex.single₀
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})).obj F).extend
      ComplexShape.embeddingUpNat
  let B₀ := HomologicalComplex₂.flip
    ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj S)
  let B₁ := HomologicalComplex₂.flip
    ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (R.cocomplex.extend ComplexShape.embeddingUpNat))
  let e : S.X 0 ≅ F := HomologicalComplex.extendXIso
    ((CochainComplex.single₀
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})).obj F)
    ComplexShape.embeddingUpNat (i' := 0) (i := 0) rfl
  let sourceRow : C_U.obj F ⟶ B₀.total (ComplexShape.up ℤ) :=
    { f := fun n =>
        (C_U.mapIso e).inv.f n ≫ B₀.ιTotal (ComplexShape.up ℤ) n 0 n (by simp)
      comm' := fun i j hij => cechResolutionAugmentation_sourceRow_comm I U F i j hij }
  let φ : B₀ ⟶ B₁ := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).map
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat))
  have hdef : cechResolutionAugmentation I U F R =
      sourceRow ≫ HomologicalComplex₂.total.map φ (ComplexShape.up ℤ) := rfl
  have hzero : ∀ {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}},
      IsZero G → ∀ p, IsZero ((C_U.obj G).X p) := fun hG p =>
    (HomologicalComplex.eval _ _ p).map_isZero (C_U.map_isZero hG)
  have hneg : ∀ (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
      (p : ℤ), p < 0 → IsZero ((C_U.obj G).X p) := fun G p hp =>
    HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat p (fun i hi => by
      have : (i : ℤ) = p := hi
      omega)
  have hS : ∀ q : ℤ, q ≠ 0 → IsZero (S.X q) := by
    intro q hq
    by_cases h : ∃ i : ℕ, (i : ℤ) = q
    · obtain ⟨i, rfl⟩ := h
      have hi : i ≠ 0 := by exact_mod_cast hq
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).of_iso
        (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl)
    · exact HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat q
        (fun i hi => h ⟨i, hi⟩)
  have hR : ∀ q : ℤ, q < 0 →
      IsZero ((R.cocomplex.extend ComplexShape.embeddingUpNat).X q) := fun q hq =>
    HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat q (fun i hi => by
      have : (i : ℤ) = q := hi
      omega)
  have hK : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((B₀.X p).X q) := by
    rintro p q (hp | hq)
    · exact hneg _ p hp
    · exact hzero (hS q (by omega)) p
  have hL : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((B₁.X p).X q) := by
    rintro p q (hp | hq)
    · exact hneg _ p hp
    · exact hzero (hR q hq) p
  have hφ : ∀ p, QuasiIso (φ.f p) := fun p =>
    cechResolution_column_quasiIso X I U F h_acyclic R p
  have htot : QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) :=
    quasiIso_total_map_of_firstQuadrant_columns φ hK hL hφ
  have hιiso : ∀ m : ℤ, IsIso (B₀.ιTotal (ComplexShape.up ℤ) m 0 m (by simp)) := by
    intro m
    refine ⟨B₀.totalDesc (fun p q h =>
      if hq : q = 0 then eqToHom (by
        have hp : p = m := by simpa [hq] using h
        subst hp hq; rfl) else 0), ?_, ?_⟩
    · simp
    · refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
      by_cases hq : q = 0
      · subst hq
        have hp : p = m := by simpa using h
        subst hp
        simp
      · exact (hzero (hS q hq) p).eq_of_src _ _
  have hsrc : ∀ m, IsIso (sourceRow.f m) := by
    intro m
    have := hιiso m
    dsimp only [sourceRow]
    infer_instance
  have : IsIso sourceRow := HomologicalComplex.Hom.isIso_of_components _
  have hq : QuasiIso (sourceRow ≫ HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) :=
    inferInstance
  rw [hdef]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)

end HodgeAtoms
