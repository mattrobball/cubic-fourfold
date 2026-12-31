module

public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

/-!
# Changing the differential of a map of pairs along a 2-isomorphism
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The value of a section of a direct image at a point is unchanged when the point and the
section are transported along an isomorphism of morphisms of topoi. -/
private theorem evaluateDirectImageSection_geometricIso {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f g : GeometricMorphism J K} (e : GeometricMorphism.Iso f g)
    {W : C} {V' : D} {F : Sheaf K (Type w)}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
    (x : (f.R.obj F).obj.obj (op W)) :
    evaluateDirectImageSection (F := F) g
        ((e.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).hom.app (op V') p)
        ((e.beta.hom.app F).hom.app (op W) x) =
      evaluateDirectImageSection (F := F) f p x := by
  unfold evaluateDirectImageSection
  set u : (presheafToSheaf J (Type w)).obj (yoneda.obj W) ⟶ f.R.obj F :=
    ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  have hY : ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
      (yonedaEquiv.symm ((e.beta.hom.app F).hom.app (op W) x)) = u ≫ e.beta.hom.app F := by
    refine Eq.trans (congrArg ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm ?_)
      ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm
        (yonedaEquiv.symm x) (e.beta.hom.app F))
    exact (yonedaEquiv_symm_naturality_right _ _ _).symm
  rw [hY]
  have hComm : e.alpha.hom.app _ ≫ (g.adj.homEquiv _ _).symm (u ≫ e.beta.hom.app F) =
      (f.adj.homEquiv _ _).symm u := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      ← Category.assoc, ← e.alpha.hom.naturality_assoc u, Category.assoc]
    have hc := congrArg (fun τ => τ.app F) e.counit_compat
    simpa [Category.assoc] using congrArg (fun k => f.L.map u ≫ k) hc
  exact congrArg (fun m => m.hom.app (op V') p) hComm

/-- Pulling back a section of the structure sheaf at a point agrees for 2-isomorphic morphisms of
ringed topoi, when the point is transported. -/
private theorem pulledBackRingSections_twoIso {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {R : Sheaf J CommRingCat.{w}}
    {S : Sheaf K CommRingCat.{w}} {f g : Sheaf.RingedToposMorphism R S}
    (e : Sheaf.RingedToposMorphism.Iso f g) {V : C} {U : D}
    (a : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (b : R.obj.obj (op V)) :
    cotangentPulledBackRingSections f.geometric f.structureMap a b =
      cotangentPulledBackRingSections g.geometric g.structureMap
        ((e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).hom.app (op U) a) b := by
  refine (pulledBackRingSections_eval f.geometric f.structureMap a b).symm.trans
    (Eq.trans ?_ (pulledBackRingSections_eval g.geometric g.structureMap _ b))
  have hc : (sheafCompose K (forget CommRingCat.{w})).map f.structureMap =
      e.toGeometricIso.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        (sheafCompose K (forget CommRingCat.{w})).map g.structureMap := by
    refine (congrArg (fun k => (sheafCompose K (forget CommRingCat.{w})).map k)
      e.structureMap_compat).symm.trans ?_
    rw [Functor.map_comp]
    rfl
  have hn := e.toGeometricIso.alpha.hom.naturality
    (((sheafificationAdjunction J (Type w)).homEquiv
      (yoneda.obj V) ((sheafCompose J (forget CommRingCat.{w})).obj R)).symm (yonedaEquiv.symm b))
  have h := congrArg (fun k => k ≫ (sheafCompose K (forget CommRingCat.{w})).map g.structureMap) hn
  rw [Category.assoc, Category.assoc, ← hc] at h
  exact congrArg (fun m => m.hom.app (op U) a) h

/-- Transposing a map precomposed with a map of left adjoints is the transpose followed by the
mate. -/
private theorem homEquiv_app_comp_mate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₁ ⟶ L₂)
    (d : C) {c : D} (k : L₂.obj d ⟶ c) :
    adj₁.homEquiv _ _ (α.app d ≫ k) =
      adj₂.homEquiv _ _ k ≫ (conjugateEquiv adj₂ adj₁ α).app c := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv adj₂ adj₁ α).naturality k, ← Category.assoc (adj₂.unit.app d),
    unit_conjugateEquiv adj₂ adj₁ α d, Functor.map_comp, Category.assoc]

/-- The differential of a map of pairs, precomposed with the comparison of pullbacks along a
2-isomorphism of the top maps, is the differential for the other top map. -/
theorem dmRelativeDifferentialOnSections_twoIso
    {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    {g₁ g₂ : StackInGroupoids.Hom Y' Y} (η : Cell(Y', Y; g₁, g₂))
    (e₂ : (dmModulePullback g₂ hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (he₂ : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g₂ e₂) :
    DmRelativeDifferentialOnSections hX hY hX' hY' p p' g₁
      ((etalePullbackTwoIso hY hY' η).hom.app _ ≫ e₂) := by
  rw [dmRelativeDifferentialOnSections_iff] at he₂ ⊢
  intro V U a b
  let eη := etaleRingedToposTwoCellIso hY hY' η
  let a₂ := (eη.toGeometricIso.alpha.hom.app ((presheafToSheaf
    (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))).hom.app (op U) a
  have hm := (homEquiv_app_comp_mate (dmModulePullbackAdj g₁ hY hY')
    (dmModulePullbackAdj g₂ hY hY') (etalePullbackTwoIso hY hY' η).hom _ e₂).trans
    (congrArg (fun k => (dmModulePullbackAdj g₂ hY hY').homEquiv _ _ e₂ ≫ NatTrans.app k _)
      (etalePullbackTwoIso_mate hY hY' η))
  rw [hm]
  refine Eq.trans ?_ ((he₂ V U a₂ b).trans
    (congrArg _ (pulledBackRingSections_twoIso eη a b).symm))
  refine (evaluateDirectImageSection_geometricIso eη.toGeometricIso a _).symm.trans ?_
  refine congrArg (evaluateDirectImageSection _ a₂) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun k => k.hom)
    (eη.toGeometricIso.beta.inv_hom_id_app _)) (op V)) _

end HodgeAtoms
