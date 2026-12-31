module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For a finite locally free module, the adjunction unit to the closed subscheme agrees with
tensoring the structure-sheaf restriction map under the projection formula. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.second_square"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.second_square»
    {X : Scheme} (I : X.IdealSheafData)
    (F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) :
    let i : I.subscheme ⟶ X := I.subschemeι
    let E : X.Modules := F.obj
    let proj : E ⊗ (Scheme.Modules.pushforward i).obj (𝟙_ I.subscheme.Modules) ≅
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj E) :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i F ≪≫
        (Scheme.Modules.pushforward i).mapIso
          (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj i F))
    (ρ_ E).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app E =
      (tensorLeft E).map I.toPushforwardSubscheme ≫ proj.hom := by
  intro i E proj
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let u : 𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward i).obj (𝟙_ I.subscheme.Modules) :=
    I.toPushforwardSubscheme
  have hproj : proj.hom =
      i.tensorPushforwardHom E (𝟙_ I.subscheme.Modules) ≫
        (Scheme.Modules.pushforward i).map (ρ_ ((Scheme.Modules.pullback i).obj E)).hom := by
    simp only [proj, Iso.trans_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso_hom,
      Functor.mapIso_hom, eqToIso.hom, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    rfl
  rw [hproj]
  apply (adj.homEquiv (E ⊗ 𝟙_ X.Modules) ((Scheme.Modules.pullback i).obj E)).symm.injective
  have hlhs : (adj.homEquiv (E ⊗ 𝟙_ X.Modules) ((Scheme.Modules.pullback i).obj E)).symm
      ((ρ_ E).hom ≫ adj.unit.app E) = (Scheme.Modules.pullback i).map (ρ_ E).hom := by
    simp [adj, Adjunction.homEquiv_symm_apply]
  have hunit : (Scheme.Modules.pullback i).map u ≫ adj.counit.app (𝟙_ I.subscheme.Modules) =
      Functor.OplaxMonoidal.η (Scheme.Modules.pullback i) := by
    have h1 : u = (adj.homEquiv (𝟙_ X.Modules) (𝟙_ I.subscheme.Modules))
        (Scheme.Modules.pullbackObjUnitIso i).hom :=
      I.toPushforwardSubscheme_def.trans
        (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom i).symm
    have h2 : (adj.homEquiv (𝟙_ X.Modules) (𝟙_ I.subscheme.Modules)).symm u =
        (Scheme.Modules.pullbackObjUnitIso i).hom := by
      rw [h1, Equiv.symm_apply_apply]
    exact h2.trans (Scheme.Modules.pullback_η i).symm
  rw [hlhs]
  change (Scheme.Modules.pullback i).map (ρ_ E).hom =
    (adj.homEquiv (E ⊗ 𝟙_ X.Modules) ((Scheme.Modules.pullback i).obj E)).symm
      ((E ◁ u) ≫ i.tensorPushforwardHom E (𝟙_ I.subscheme.Modules) ≫
        (Scheme.Modules.pushforward i).map (ρ_ ((Scheme.Modules.pullback i).obj E)).hom)
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  have htp : (adj.homEquiv (E ⊗ (Scheme.Modules.pushforward i).obj (𝟙_ I.subscheme.Modules))
      ((Scheme.Modules.pullback i).obj E ⊗ 𝟙_ I.subscheme.Modules)).symm
      (i.tensorPushforwardHom E (𝟙_ I.subscheme.Modules)) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i) E
        ((Scheme.Modules.pushforward i).obj (𝟙_ I.subscheme.Modules)) ≫
        (Scheme.Modules.pullback i).obj E ◁ adj.counit.app (𝟙_ I.subscheme.Modules) :=
    Scheme.Hom.homEquiv_symm_tensorPushforwardHom i E (𝟙_ I.subscheme.Modules)
  rw [htp]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc (Scheme.Modules.pullback i) E u,
    ← whiskerLeft_comp_assoc, hunit]
  have hru := Functor.OplaxMonoidal.oplax_right_unitality (Scheme.Modules.pullback i) E
  have hru' := congrArg (fun f => (Scheme.Modules.pullback i).map (ρ_ E).hom ≫ f ≫
      (ρ_ ((Scheme.Modules.pullback i).obj E)).hom) hru
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    Category.comp_id] at hru'
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hru'
  exact hru'

end HodgeAtoms
