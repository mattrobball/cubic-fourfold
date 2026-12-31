module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R₀ : Sheaf J CommRingCat.{w}) (R₁ : Sheaf K CommRingCat.{w})
  (φ : Sheaf.RingedToposMorphism R₀ R₁)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]

/-- The unit comparison of the total left derived pullback with respect to the derived
tensor units: inverting the target localization identification, applying the lax unit of the
total left pullback, then the source localization identification, gives the single-complex
comparison followed by the degree-zero image of the lax unit of the module pullback. -/
theorem totalLeftPullback_ε_single :
    letI := derived_monoidal_structure R₀
    letI := derived_monoidal_structure R₁
    letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
    letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
    let Q₀ := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf R₀))).app
      (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₀)) (ComplexShape.up ℤ))
    let Q₁ := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf R₁))).app
      (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))
    let L := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
    let F := Sheaf.modulePullback R₀ R₁ φ
    let χ := ringedToposSinglePullbackComparison φ 0
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf R₀)))
    (Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫ χ =
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0).map
        (Functor.LaxMonoidal.ε F) := by
  letI := derived_monoidal_structure R₀
  letI := derived_monoidal_structure R₁
  letI := (Sheaf.pullback_symmetric_monoidal R₀ R₁ φ).toMonoidal
  letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
  let Q₀ := (DerivedCategory.quotientCompQhIso
    (SheafOfModules.{w} (ringCatSheaf R₀))).app
    (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₀)) (ComplexShape.up ℤ))
  let Q₁ := (DerivedCategory.quotientCompQhIso
    (SheafOfModules.{w} (ringCatSheaf R₁))).app
    (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))
  let L := Sheaf.ringedToposTotalLeftPullback R₀ R₁ φ
  let F := Sheaf.modulePullback R₀ R₁ φ
  let χ := ringedToposSinglePullbackComparison φ 0
    (𝟙_ (SheafOfModules.{w} (ringCatSheaf R₀)))
  change (Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫ χ =
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0).map
      (Functor.LaxMonoidal.ε F)
  let S1 := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0
  have hη := totalLeftPullback_η_single R₀ R₁ φ
  have hχ : χ ≫ S1.map (Functor.OplaxMonoidal.η F) =
      L.map Q₀.inv ≫ Functor.OplaxMonoidal.η L ≫ Q₁.hom := hη.symm
  have hLmap : L.map Q₀.hom ≫ L.map Q₀.inv = 𝟙 _ := by
    rw [← Functor.map_comp, Q₀.hom_inv_id]
    exact L.map_id _
  have hεL : Functor.LaxMonoidal.ε L ≫ Functor.OplaxMonoidal.η L = 𝟙 _ := by
    simpa only [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] using
      (Functor.Monoidal.εIso L).hom_inv_id
  have hηεF : Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε F = 𝟙 _ := by
    simpa only [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] using
      (Functor.Monoidal.εIso F).inv_hom_id
  have hcancel : ((Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫ χ) ≫
      S1.map (Functor.OplaxMonoidal.η F) = 𝟙 _ := by
    calc
      ((Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫ χ) ≫
          S1.map (Functor.OplaxMonoidal.η F)
          = (Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫
              (χ ≫ S1.map (Functor.OplaxMonoidal.η F)) := by rw [Category.assoc]
      _ = (Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫
              (L.map Q₀.inv ≫ Functor.OplaxMonoidal.η L ≫ Q₁.hom) := by rw [hχ]
      _ = Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫
            (L.map Q₀.hom ≫ L.map Q₀.inv) ≫
            Functor.OplaxMonoidal.η L ≫ Q₁.hom := by simp only [Category.assoc]
      _ = Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫
            Functor.OplaxMonoidal.η L ≫ Q₁.hom := by
          rw [hLmap]
          change Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫
              (𝟙 (L.obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₀))))) ≫
                (Functor.OplaxMonoidal.η L ≫ Q₁.hom)) =
            Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ Functor.OplaxMonoidal.η L ≫ Q₁.hom
          rw [Category.id_comp]
      _ = Q₁.inv ≫ (Functor.LaxMonoidal.ε L ≫ Functor.OplaxMonoidal.η L) ≫ Q₁.hom := by
            simp only [Category.assoc]
      _ = Q₁.inv ≫ Q₁.hom := by
          rw [hεL]
          change Q₁.inv ≫
              (𝟙 (((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R₁))
                    (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh).obj
                  (tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))) ≫
                Q₁.hom) = Q₁.inv ≫ Q₁.hom
          rw [Category.id_comp]
      _ = 𝟙 _ := Q₁.inv_hom_id
  have hηε : S1.map (Functor.OplaxMonoidal.η F) ≫ S1.map (Functor.LaxMonoidal.ε F) = 𝟙 _ := by
    rw [← Functor.map_comp, hηεF]
    exact S1.map_id _
  let X := (Q₁.inv ≫ Functor.LaxMonoidal.ε L ≫ L.map Q₀.hom) ≫ χ
  let e := S1.map (Functor.OplaxMonoidal.η F)
  let e' := S1.map (Functor.LaxMonoidal.ε F)
  change X = e'
  change e ≫ e' = 𝟙 _ at hηε
  have hXe : X ≫ e = 𝟙 _ := hcancel
  calc
    X = (X ≫ e) ≫ e' := by
          rw [Category.assoc, hηε]
          exact (Category.comp_id X).symm
    _ = e' := by
          rw [hXe]
          exact Category.id_comp e'

end HodgeAtoms.Stack
