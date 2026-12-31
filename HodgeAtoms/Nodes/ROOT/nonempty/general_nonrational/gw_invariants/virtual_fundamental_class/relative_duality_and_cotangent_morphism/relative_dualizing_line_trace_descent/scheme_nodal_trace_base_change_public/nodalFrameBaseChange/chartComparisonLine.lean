module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison.api
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SectionsClause
import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The chart line comparison for the full lci curve charts respects pullback identity
comparisons. -/
theorem schemeNodalDualizingLine_chartComparison_full_eq
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M'] (c : ℕ)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    {C' : Scheme.{u}} (f' : C' ⟶ Spec (CommRingCat.of R')) [PrestableFamily f']
    (i' : C' ⟶ Proj (homogeneousSubmodule R' M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R' M' = f')
    (hr' : IsRegularClosedImmersion i') (hs' : SmoothOfRelativeDimension (c + 1) (projToSpec R' M'))
    (rank' : ∀ x : C', ∃ U : C'.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C'.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i'.conormal.obj.over U))
    (g' : C' ⟶ C)
    (lam : (pullback g').obj
        (schemeNodalDualizingLine (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f)) ≅
      schemeNodalDualizingLine (𝟙 (Spec (CommRingCat.of R'))) f' f'
        (Category.comp_id f')) :
    (pullback g').mapIso (nodalChartLineIso c f i hi hr hs rank) ≪≫
        schemeNodalDualizingLine_chartComparison (S := Spec (CommRingCat.of R))
          (S' := Spec (CommRingCat.of R')) ‹PrestableFamily f› ‹PrestableFamily f'› lam
          ({ W := C, e := 𝟙 C, etale := inferInstance, P := Proj (homogeneousSubmodule R M),
             p := projToSpec R M, d := c + 1, positive := Nat.succ_pos c, smooth := hs, i := i,
             regular := hr, comm := hi.trans (Category.id_comp f).symm, conormalRank := rank } :
            LCICurveChart f)
          ({ W := C', e := 𝟙 C', etale := inferInstance,
             P := Proj (homogeneousSubmodule R' M'), p := projToSpec R' M', d := c + 1,
             positive := Nat.succ_pos c, smooth := hs', i := i', regular := hr',
             comm := hi'.trans (Category.id_comp f').symm, conormalRank := rank' } :
            LCICurveChart f')
          g' (by dsimp only; rw [Category.comp_id g', Category.id_comp g']) =
      lam ≪≫ nodalChartLineIso c f' i' hi' hr' hs' rank' := by
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := Proj (homogeneousSubmodule R M),
      p := projToSpec R M, d := c + 1, positive := Nat.succ_pos c, smooth := hs, i := i,
      regular := hr, comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let chart' : LCICurveChart f' :=
    { W := C', e := 𝟙 C', etale := inferInstance, P := Proj (homogeneousSubmodule R' M'),
      p := projToSpec R' M', d := c + 1, positive := Nat.succ_pos c, smooth := hs', i := i',
      regular := hr', comm := hi'.trans (Category.id_comp f').symm, conormalRank := rank' }
  let L := schemeNodalDualizingLine (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f)
  let L' := schemeNodalDualizingLine (𝟙 (Spec (CommRingCat.of R'))) f' f'
    (Category.comp_id f')
  let φ := schemeNodalDualizingLine_chartIso (𝟙 (Spec (CommRingCat.of R))) f f
    (Category.comp_id f) chart
  let φ' := schemeNodalDualizingLine_chartIso (𝟙 (Spec (CommRingCat.of R'))) f' f'
    (Category.comp_id f') chart'
  let α := ((Scheme.Modules.pullbackId C).app L).symm ≪≫ φ
  let α' := ((Scheme.Modules.pullbackId C').app L').symm ≪≫ φ'
  have hα : nodalChartLineIso c f i hi hr hs rank = α := by
    simpa only [L, α, φ, chart] using nodalChartLineIso_eq c f i hi hr hs rank
  have hα' : nodalChartLineIso c f' i' hi' hr' hs' rank' = α' := by
    simpa only [L', α', φ', chart'] using nodalChartLineIso_eq c f' i' hi' hr' hs' rank'
  have hφeq : schemeNodalDualizingLine_chartIso (𝟙 (Spec (CommRingCat.of R))) f f
      (Category.comp_id f)
      ({ W := C, e := 𝟙 C, etale := inferInstance, P := Proj (homogeneousSubmodule R M),
         p := projToSpec R M, d := c + 1, positive := Nat.succ_pos c, smooth := hs, i := i,
         regular := hr, comm := hi.trans (Category.id_comp f).symm, conormalRank := rank } :
        LCICurveChart f) = φ := by
    unfold φ chart
    rfl
  have hφeq' : schemeNodalDualizingLine_chartIso (𝟙 (Spec (CommRingCat.of R'))) f' f'
      (Category.comp_id f')
      ({ W := C', e := 𝟙 C', etale := inferInstance,
         P := Proj (homogeneousSubmodule R' M'), p := projToSpec R' M', d := c + 1,
         positive := Nat.succ_pos c, smooth := hs', i := i', regular := hr',
         comm := hi'.trans (Category.id_comp f').symm, conormalRank := rank' } :
        LCICurveChart f') = φ' := by
    unfold φ' chart'
    rfl
  rw [hα, hα', schemeNodalDualizingLine_chartComparison_def]
  rw [hφeq, hφeq']
  dsimp only [α, α']
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Functor.map_comp]
  rw [Stacks.Conormal.pullback_map_pullbackId_inv_app g' L]
  simp only [Category.assoc]
  have hcancelφ : (pullback g').map φ.hom ≫ (pullback g').map φ.inv =
      𝟙 ((pullback g').obj ((pullback (𝟙 C)).obj L)) := by
    simpa only [Functor.mapIso_hom, Functor.mapIso_inv] using
      (Functor.mapIso (pullback g') φ).hom_inv_id
  rw [← Category.assoc ((pullback g').map φ.hom) ((pullback g').map φ.inv)]
  rw [hcancelφ]
  have hcancelComp : (Scheme.Modules.pullbackComp g' (𝟙 C)).inv.app L ≫
      ((Scheme.Modules.pullbackComp g' (𝟙 C)).app L).hom = 𝟙 _ := by
    simpa only [Iso.app_hom, Iso.app_inv] using
      Iso.inv_hom_id ((Scheme.Modules.pullbackComp g' (𝟙 C)).app L)
  rw [← Category.assoc ((Scheme.Modules.pullbackComp g' (𝟙 C)).inv.app L)
    (𝟙 ((pullback g').obj ((pullback (𝟙 C)).obj L)))]
  erw [Category.comp_id ((Scheme.Modules.pullbackComp g' (𝟙 C)).inv.app L)]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp g' (𝟙 C)).inv.app L)
    ((Scheme.Modules.pullbackComp g' (𝟙 C)).app L).hom]
  rw [hcancelComp]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr (Category.comp_id g').symm).hom.app L)
    (𝟙 ((pullback (g' ≫ 𝟙 C)).obj L))]
  erw [Category.comp_id ((Scheme.Modules.pullbackCongr (Category.comp_id g').symm).hom.app L)]
  have hk : g' ≫ 𝟙 C = 𝟙 C' ≫ g' := by rw [Category.comp_id g', Category.id_comp g']
  have hcongr := Stacks.Groupoids.pullbackCongr_hom_app_comp
    ((Category.comp_id g').symm) hk L
  rw [show ((Scheme.Modules.pullbackCongr hk).app L).hom =
      (Scheme.Modules.pullbackCongr hk).hom.app L from rfl]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr (Category.comp_id g').symm).hom.app L)
    ((Scheme.Modules.pullbackCongr hk).hom.app L)]
  rw [hcongr]
  have hp : ((Category.comp_id g').symm).trans hk = (Category.id_comp g').symm :=
    Subsingleton.elim _ _
  rw [hp]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr (Category.id_comp g').symm).hom.app L)
    ((Scheme.Modules.pullbackComp (𝟙 C') g').inv.app L)]
  rw [← Stacks.Conormal.pullbackId_inv_app_pullback_obj g' L]
  change (pullbackId C').inv.app ((pullback g').obj L) ≫
      (pullback (𝟙 C')).map lam.hom ≫ φ'.hom = lam.hom ≫
      (pullbackId C').inv.app L' ≫ φ'.hom
  have hnat := (NatTrans.naturality (pullbackId C').inv lam.hom).symm
  rw [← Category.assoc ((pullbackId C').inv.app ((pullback g').obj L))
    ((pullback (𝟙 C')).map lam.hom)]
  rw [hnat]
  rw [Functor.id_map]
  rw [Category.assoc]

end HodgeAtoms
