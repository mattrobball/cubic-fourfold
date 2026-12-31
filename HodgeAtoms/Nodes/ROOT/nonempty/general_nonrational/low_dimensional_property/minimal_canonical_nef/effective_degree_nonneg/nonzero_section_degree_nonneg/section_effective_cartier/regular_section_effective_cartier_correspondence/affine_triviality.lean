module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/-- An invertible module is trivial on affine neighborhoods, in the form used by the
zero-scheme Cartier provider. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence.affine_triviality"]
theorem regular_section_cartier_affine_triviality
    (X : Scheme.{0}) (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf) := by
  classical
  intro x
  obtain ⟨ι, W, hW, hTriv⟩ :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover (X := X) (M := L)).mp inferInstance
  obtain ⟨i, hxi⟩ := hW.exists_mem x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxi (W i).2
  let U : X.affineOpens := ⟨V, hV⟩
  have hRange :
      Set.range (U.1.ι : (U : Scheme) ⟶ X) ⊆
        Set.range ((W i).ι : (W i : Scheme) ⟶ X) := by
    rintro y ⟨z, rfl⟩
    exact ⟨⟨z.1, hVW z.2⟩, rfl⟩
  let k : (U : Scheme) ⟶ (W i : Scheme) :=
    IsOpenImmersion.lift (W i).ι U.1.ι hRange
  have hComp : k ≫ (W i).ι = U.1.ι :=
    IsOpenImmersion.lift_fac (W i).ι U.1.ι hRange
  have hTrivialization :
      SheafOfModules.unit U.1.toScheme.ringCatSheaf ≅
        (Scheme.Modules.restrictFunctor U.1.ι).obj L := by
    exact (Scheme.Modules.restrictUnitIso k).symm ≪≫
      ((Scheme.Modules.restrictFunctor k).mapIso (hTriv i).some) ≪≫
        (((Scheme.Modules.restrictFunctorComp k (W i).ι).app L).symm) ≪≫
          ((Scheme.Modules.restrictFunctorCongr hComp).app L)
  exact ⟨U, hxV, ⟨hTrivialization.symm⟩⟩
