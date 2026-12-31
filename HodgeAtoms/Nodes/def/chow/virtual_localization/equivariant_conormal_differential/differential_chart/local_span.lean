module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_surj_conormal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.AlgebraicGeometry.Sites.Big.Module

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A family spanning on affine test schemes locally spans the étale realization. -/
theorem etaleRealization_local_span {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (M : Z.Modules) (hM : M.IsQuasicoherent)
    {I : Type u} (s : I → Γ(M, ⊤))
    (hs : ∀ (A : Scheme.{u}) [IsAffine A] (q : A ⟶ Z),
      Submodule.span Γ(A, ⊤) (Set.range fun i =>
        (show Γ((Scheme.Modules.pullback q).obj M, ⊤) from q.pullbackSections M ⊤ (s i))) = ⊤)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object))
    (m : (etaleModuleRealization X Z g M hM).val.obj (op T)) :
    let L := etaleModuleRealization X Z g M hM
    ∃ S ∈ schemeObjectSite (ofAlgSpace X).toSchPseudofunctor T,
      ∀ ⦃V⦄ (a : V ⟶ T), S a →
        L.val.map a.op m ∈ Submodule.span
          ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).obj (op V))
          (Set.range fun i => (show L.val.obj (op V) from ULift.up
            ((schemeChartToBase V (ofPresheafHom g.hom)).pullbackSections M ⊤ (s i)))) := by
  let L := etaleModuleRealization X Z g M hM
  obtain ⟨S, hS, hfac⟩ := exists_dmSite_sieve_of_openCover T T.U.affineCover
  refine ⟨S, hS, fun V a ha => ?_⟩
  obtain ⟨j, k, hk⟩ := hfac a ha
  let p := T.U.affineCover.f j
  let q := schemeChartToBase T (ofPresheafHom g.hom)
  let v := schemeChartToBase V (ofPresheafHom g.hom)
  have hw : k ≫ p ≫ q = v := by
    rw [← Category.assoc, show k ≫ p = _ from hk]
    exact dmEtaleChartMap_comp_schemeChartToBase a (ofPresheafHom g.hom)
  let b := Over.homMk (U := Over.mk v) (V := Over.mk (p ≫ q)) k hw
  let r := Scheme.Modules.bigSectionsRestrict M b
  let z := Scheme.Modules.bigSectionsRestrict M
    (Over.homMk (U := Over.mk (p ≫ q)) (V := Over.mk q) p rfl)
    (show Γ((Scheme.Modules.pullback q).obj M, ⊤) from m.down)
  have hm : L.val.map a.op m = (show L.val.obj (op V) from ULift.up (r z)) :=
    ULift.down_injective (etaleModuleRealization_map_down_eq_comp X Z g M hM a m p k hk hw)
  rw [hm]
  let G := Set.range fun i => (show Γ((Scheme.Modules.pullback (p ≫ q)).obj M, ⊤) from
    (p ≫ q).pullbackSections M ⊤ (s i))
  have hz : z ∈ Submodule.span Γ(T.U.affineCover.X j, ⊤) G := by
    rw [show Submodule.span Γ(T.U.affineCover.X j, ⊤) G = ⊤ from hs _ (p ≫ q)]
    trivial
  have hz' : r z ∈ Submodule.span Γ(V.U, ⊤) (r '' G) :=
    (Submodule.span_le (p := (Submodule.span Γ(V.U, ⊤) (r '' G)).comap r)).mpr
      (fun t ht => Submodule.subset_span (Set.mem_image_of_mem r ht)) hz
  generalize r z = t at hz' ⊢
  induction hz' using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := ht
    have hr := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M b ⊤ le_rfl le_rfl (s i)
    erw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at hr
    change r ((p ≫ q).pullbackSections M ⊤ (s i)) = v.pullbackSections M ⊤ (s i) at hr
    rw [hr]
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul d x _ hx =>
    let u : L.val.obj (op V) := ULift.up x
    let l : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (op V) := globalFunctionsMap V.chart.hom.hom ((representedGlobalSectionsEvaluation V.U).symm d)
    have hid : V.chart.inv.hom ≫ V.chart.hom.hom = 𝟙 _ :=
      congrArg (fun φ => φ.hom) V.chart.inv_hom_id
    have hd : globalFunctionsMap V.chart.inv.hom l = (representedGlobalSectionsEvaluation V.U).symm d :=
      (HodgeAtoms.Stack.globalFunctionsMap_comp_apply _ _ _).trans
        ((congrArg (fun φ => globalFunctionsMap φ
          ((representedGlobalSectionsEvaluation V.U).symm d)) hid).trans
            (HodgeAtoms.Stack.globalFunctionsMap_id_apply _))
    have hsm : (show L.val.obj (op V) from ULift.up (d • x)) = l • u := by
      apply ULift.down_injective
      have h := etaleModuleRealization_smul_down X Z g M hM V l u
      rw [hd, RingEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hsm]
    exact Submodule.smul_mem _ l hx

end HodgeAtoms
