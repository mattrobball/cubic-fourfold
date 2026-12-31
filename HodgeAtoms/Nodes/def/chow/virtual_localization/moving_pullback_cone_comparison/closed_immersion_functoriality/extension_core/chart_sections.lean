module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped Classical
set_option backward.isDefEq.respectTransparency false
/-- Étale sections of a bundle on a scheme chart are exactly its carrier
at the chart point, with chart scalars acting by their identity values. -/
theorem coneSpecialization_chartSections {Z S : StackInGroupoids.{0}}
    {p : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hZ : IsDeligneMumford Z)
    (F : StackFiniteLocallyFreeModule Z) (W : RelativeConeEmbeddingChart p) :
    let V := (normalSheafChartEtaleObject W).object
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom
    ∃ l : ↥((R.obj (stackFiniteLocallyFree_toEtale F)).val.obj (op V)) ≃+
        ↥(F.carrier.val.obj (op W.point)),
      (∀ (r : Γ(W.U, ⊤)) v, l (chartRingSection Z V
        ((representedGlobalSectionsEvaluation W.U).symm r) • v) = r • l v) ∧
      ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V),
        l (stackFiniteLocallyFree_toEtaleSection F (op V) s) =
          s.1 (Functor.elementsMk V.V.obj (op W.U) (𝟙 W.U)) := by
  intro V R
  let J := etaleTopology Z.toSchPseudofunctor
  let C := structureSheafCommRing Z.toSchPseudofunctor
  let R₀ := structurePresheaf Z.toSchPseudofunctor
  let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom
  have hr : Presheaf.IsSheaf J (R₀ ⋙ forget₂ CommRingCat RingCat) := structurePresheaf_isSheaf Z
  have hc : Presheaf.IsSheaf J R₀ :=
    Presheaf.isSheaf_of_isSheaf_comp J _ (forget₂ CommRingCat RingCat) hr
  let α (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
      globalFunctions U.V.obj →+* C.obj.obj (op U) := ((toSheafify J R₀).app (op U)).hom
  have hαc (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (r : globalFunctions U.V.obj) :
      ((structureSheafComparison Z).hom.hom.app (op U)).hom (α U r) =
        ((toSheafify J (R₀ ⋙ forget₂ CommRingCat RingCat)).app (op U)).hom r := by
    have h := structureSheafComparison_hom_inv_app_apply hZ hr hc U (α U r)
    have h1 : (isoSheafify J hc).inv.app (op U) (α U r) = r :=
      congrArg (fun k => (k.app (op U)).hom r) (isoSheafify J hc).hom_inv_id
    have h2 := congrArg (fun z => ((isoSheafify J hr).hom.app (op U)).hom z) (h.trans h1)
    refine Eq.trans ?_ h2
    exact (congrArg (fun k => (k.app (op U)).hom
      (((structureSheafComparison Z).hom.hom.app (op U)).hom (α U r)))
      (isoSheafify J hr).inv_hom_id).symm
  -- the étale module of a bundle has the compatible sections as its sections
  let θ (F : StackFiniteLocallyFreeModule Z) (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier U) ≃+
        ↥((toComm.obj (stackFiniteLocallyFree_toEtale F)).val.obj (op U)) :=
    { Equiv.ofBijective (stackFiniteLocallyFree_toEtaleSection F (op U))
        (stackFiniteLocallyFree_toEtaleSection_bijective F (op U)) with
      map_add' := stackFiniteLocallyFree_toEtaleSection_add F (op U) }
  have θs (F : StackFiniteLocallyFreeModule Z) (U) (r : globalFunctions U.V.obj) (s) :
      θ F U (r • s) = α U r • θ F U s := by
    refine (stackFiniteLocallyFree_toEtaleSection_smul F (op U) r s).trans ?_
    exact congrArg (fun z : ↥((structureSheaf Z.toSchPseudofunctor).obj.obj (op U)) =>
      z • stackFiniteLocallyFree_toEtaleSection F (op U) s) (hαc U r).symm
  let j := Functor.elementsMk V.V.obj (op W.U) (𝟙 W.U)
  let i : IsInitial j := Functor.Elements.isInitialYonedaObj W.U
  let G := etaleSectionsFunctor F.carrier V
  let e : ModuleCat.sectionsSubmodule G ≃+ ↥(F.carrier.val.obj (op W.point)) :=
    { toFun := fun s => s.1 j
      invFun := fun t => ⟨fun k => G.map (i.to k) t, by
        intro k k' f
        change G.map f (G.map (i.to k) t) = G.map (i.to k') t
        rw [← ConcreteCategory.comp_apply, ← G.map_comp, i.hom_ext (i.to k ≫ f) (i.to k')]⟩
      left_inv := fun s => Subtype.ext (funext fun k => s.2 (i.to k))
      right_inv := fun t => by
        change G.map (i.to j) t = t
        rw [i.hom_ext (i.to j) (𝟙 j), G.map_id]
        rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(θ F V).symm.trans e, ?_, ?_⟩
  · intro r v
    obtain ⟨s,rfl⟩ := (θ F V).surjective v
    let g := (representedGlobalSectionsEvaluation W.U).symm r
    rw [chartRingSection_eq]
    change e ((θ F V).symm (α V g • θ F V s)) = r • e ((θ F V).symm (θ F V s))
    rw [← θs, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    have hg : g.1 j = r := (representedGlobalSectionsEvaluation_apply W.U g).symm.trans
      ((representedGlobalSectionsEvaluation W.U).apply_symm_apply r)
    exact congrArg (fun a : Γ(W.U, ⊤) => a • e s) hg
  · intro s
    exact congrArg e ((θ F V).symm_apply_apply s)
end HodgeAtoms.Stack
