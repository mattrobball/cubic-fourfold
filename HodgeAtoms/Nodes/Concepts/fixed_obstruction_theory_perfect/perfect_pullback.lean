module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Pulling back a perfect complex of amplitude `[-1, 0]` along a morphism of Deligne-Mumford
stacks stays perfect of amplitude `[-1, 0]`. -/
theorem perfectAmplitudeComplex_dmPullback {X F : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {E : DerivedCategory (DifferentialStackModules X)}
    (h : PerfectAmplitudeComplex X hX E) :
    PerfectAmplitudeComplex F hF ((dmStackDerivedPullback i hX hF).obj E) := by
  obtain ⟨ι, V, v, hvEt, hvSurj, hvLoc⟩ := h
  have hchart : ∀ j : ι,
      ∃ (W : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack W)
          (twoFibreProductStack i (v j)))
        (d : W ⟶ V j), IsRepresentableWith (HoldsViaSome @Etale) a ∧
        IsRepresentableWith (HoldsViaSome @Surjective) a ∧
        a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i (v j) = schemeStackMap d ∧
        IsRepresentableWith (HoldsViaSome @Etale)
          (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i (v j)) ∧
        (IsRepresentableWith (HoldsViaSome @Surjective) (v j) →
          IsRepresentableWith (HoldsViaSome @Surjective)
            (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i (v j))) :=
    fun j => exists_fibreProduct_chart i hF hX (v j) (hvEt j)
  choose W a d haEt haSurj hd hwEt hsurjW using hchart
  let w : ∀ j : ι, StackInGroupoids.Hom (schemeStack (W j)) F :=
    fun j => a j ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i (v j)
  have hα : ∀ j : ι,
      @Iso ((schemeStack (W j)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (W j)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        ((w j).vcomp i) ((schemeStackMap (d j)).vcomp (v j)) := by
    intro j
    have hsq := chartSquareIso i (v j) (a j)
    exact hsq.trans (eqToIso (by rw [hd j]; rfl))
  have hwEt' : ∀ j : ι, IsRepresentableWith (HoldsViaSome @Etale) (w j) :=
    fun j => hwEt j
  have hwSurj : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F) (x : T),
      ∃ j : ι, ∃ R : SpaceRep (w j) t, ∃ y : Points R.space,
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨j, R₁, y₁, hy₁⟩ := hvSurj T (t.vcomp i) x
    obtain ⟨R₂, hspace, hbase⟩ :=
      spaceRep_twoFiberProduct_fst (X' := F) (S' := X) (F' := schemeStack (V j))
        i (v j) t R₁
    obtain ⟨Q, φ, hQbase, hQclause⟩ :=
      spaceRep_vcomp_of_representable (f := a j)
        (g := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i (v j)) (t := t)
        (P := HoldsViaSome @Surjective) (haSurj j) R₂
    have hφ_surj : Function.Surjective (Points.map φ) := by
      intro p
      obtain ⟨a₀, ha₀⟩ := Points.exists_rep p
      let z : yoneda.obj a₀.S ⟶ R₂.space := yonedaEquiv.symm a₀.x
      obtain ⟨Z', k, q, hpb, hq⟩ := hQclause a₀.S z
      have hq_surj : Function.Surjective (Points.map q) := by
        have h := points_map_comp_etaleAtlas_surjective q hq
          (𝟙 (yoneda.obj a₀.S))
          (TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj a₀.S)))
        simpa using h
      have hfield := isSpecOfField_subsingleton a₀.isSpecOfField
      obtain ⟨s0⟩ := hfield.2
      obtain ⟨w', hw'⟩ := hq_surj (schemePoint a₀.S s0)
      have hcomm : k ≫ φ = q ≫ z := hpb.w
      have hfinal : Points.map φ (Points.map k w') = Points.mk a₀ := by
        rw [← pointsMap_comp k φ w', hcomm, pointsMap_comp q z w', hw']
        rw [schemePoint_eq, Points.map_mk]
        apply Points.sound
        let L0 := Spec (a₀.S.residueField s0)
        let j0 := a₀.S.fromSpecResidueField s0
        refine ⟨L0, IsSpecOfField.ofSpec (a₀.S.residueField s0) (Field.toIsField _),
          𝟙 L0, j0, ?_⟩
        simp [z, L0, j0]
      exact ⟨Points.map k w', hfinal.trans ha₀⟩
    let p₂ : Points R₂.space := Points.map (eqToHom hspace.symm) y₁
    have hp2 : Points.map R₂.toBase p₂ = schemePoint T x := by
      rw [hbase, pointsMap_comp (eqToHom hspace) R₁.toBase p₂]
      have hp₂' : Points.map (eqToHom hspace) p₂ = y₁ := by
        dsimp [p₂]
        rw [← pointsMap_comp (eqToHom hspace.symm) (eqToHom hspace) y₁]
        have hcancel : (eqToHom hspace.symm : R₁.space ⟶ R₂.space) ≫
            (eqToHom hspace : R₂.space ⟶ R₁.space) = 𝟙 R₁.space := by
          rw [CategoryTheory.eqToHom_trans]
          simp
        rw [hcancel, pointsMap_id]
      rw [hp₂', hy₁]
    obtain ⟨yQ, hyQ⟩ := hφ_surj p₂
    refine ⟨j, Q, yQ, ?_⟩
    rw [hQbase, pointsMap_comp φ R₂.toBase yQ, hyQ, hp2]
  have hwLoc : ∀ j : ι,
      HasLocalPresentation hF ((dmStackDerivedPullback i hX hF).obj E) (w j) := by
    intro j
    obtain ⟨hVj, instV, P, hPz, hPf, ⟨ι₀⟩⟩ := hvLoc j
    letI : HasDerivedCategory.{u + 1} (DifferentialStackModules (schemeStack (V j))) := instV
    have hWj : IsDeligneMumford (schemeStack (W j)) :=
      schemeStack_isDeligneMumford (W j)
    have hVj' : IsDeligneMumford (schemeStack (V j)) := hVj
    let R_V := structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor
    let R_W := structureSheafCommRing (schemeStack (W j)).toSchPseudofunctor
    let φ_d := inducedEtaleRingedToposMorphism (schemeStackMap (d j)) hVj' hWj
    let P' : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R_W)) ℤ :=
      ((CategoryTheory.Sheaf.modulePullback R_V R_W φ_d).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P
    refine ⟨hWj, smallEtaleHasDerivedCategory (schemeStack (W j)), P', ?_, ?_, ?_⟩
    · intro n hn1 hn0
      have hobj : P'.X n = (CategoryTheory.Sheaf.modulePullback R_V R_W φ_d).obj (P.X n) := rfl
      rw [hobj]
      exact CategoryTheory.Functor.map_isZero _ (hPz n hn1 hn0)
    · intro n hn
      exact localPresentation_restriction_pullback_isFiniteLocallyFree hVj' hWj
        (schemeStackMap (d j)) (P.X n) (hPf n hn)
    · let cP := (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R_V R_W φ_d).app P
      have hcP : IsIso cP :=
        localPresentation_restriction_cochain_comparison_iso R_V R_W φ_d P hPz hPf
      let compIso :=
        (asIso cP).symm ≪≫
        (dmStackDerivedPullback (schemeStackMap (d j)) hVj' hWj).mapIso ι₀.symm ≪≫
        ((HodgeAtoms.Stack.dmDerivedPullbackCompIso (v j) (schemeStackMap (d j))
          hX hVj' hWj).app E).symm ≪≫
        (HodgeAtoms.Stack.dmEtaleDerivedTwoMorphism hX hWj (hα j).symm).app E ≪≫
        (HodgeAtoms.Stack.dmDerivedPullbackCompIso i (w j) hX hF hWj).app E
      exact ⟨compIso.symm⟩
  exact ⟨ι, W, w, hwEt', hwSurj, hwLoc⟩

end HodgeAtoms
