module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.label_cells_core
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.triple
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_action_cells
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_laws
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action_public.sliceExtensionDmStackGroupAction_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_translation.api

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2
local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
variable {S : Scheme.{0}} {T : Grp (Over S)}

theorem bigJFixed_group_one (F : FppfSliceStack S) (V : Scheme.{0})
    (y : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (h : y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    sliceExtensionActionGroupPoint (T := T) F.property.1 F.property.2 V y = 1 := by
  let g : y.snd.1.base ⟶ T.X := sliceExtensionActionGroupPoint F.property.1 F.property.2 V y
  refine Over.OverMorphism.ext ?_
  change g.left = y.snd.1.base.hom ≫ (MonObj.one (X:=T.X)).left
  rw [← Over.w g, Category.assoc]
  change eqToHom y.snd.2 ≫ y.fst.down.as = (eqToHom y.snd.2 ≫ y.fst.down.as) ≫ _
  exact (congrArg (fun f => eqToHom y.snd.2 ≫ f) h).trans (Category.assoc _ _ _).symm

variable {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{0,1}}
local notation "X₀" => (J T).toPseudofunctor.comp B
local notation "I₀" => labelledTotalInclusion B (J T)

theorem bigJFixed_theta_unit (x : (X₀).CoGrothendieck)
    (g : (yonedaGrp.obj T).obj (op x.base)) (hg : g = 1)
    (k : (X₀).obj ⟨op x.base⟩ ⥤ (X₀).obj ⟨op x.base⟩) (hk : k = 𝟭 _)
    {a b : (X₀).CoGrothendieck}
    (ha : a = ⟨x.base, (B.map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj x.fiber⟩)
    (hb : b = ⟨x.base, k.obj x.fiber⟩)
    (f : a ⟶ b) (hf : HEq f ((CoGrothendieck.ι X₀ x.base).map
      (k.map (((X₀).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber)))) :
    ∃ e : b = x, (I₀).map f ≫ (I₀).map (eqToHom e) =
      (I₀).map (eqToHom ha) ≫ labelArrow B g x.fiber := by
  subst g k a b
  obtain rfl := eq_of_heq hf
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact bigJFixed_unit_translation x

theorem bigJFixed_reflect_unit {V : Scheme.{0}}
    {a b c d : (totalProj X₀).Fiber V} (f : a ⟶ b) (g : b ⟶ c)
    (t : (I₀).obj b.1 ⟶ (I₀).obj d.1)
    (e : a.1 = d.1) (h : (I₀).map f.1 ≫ t = (I₀).map (eqToHom e))
    (e' : c.1 = d.1) (h' : (I₀).map g.1 ≫ (I₀).map (eqToHom e') = t) :
    ∃ p : a = c, f ≫ g = eqToHom p := by
  have p : a = c := Subtype.ext (e.trans e'.symm)
  subst c
  refine ⟨rfl, Subtype.ext ((I₀).map_injective ?_)⟩
  change (I₀).map (f.1 ≫ g.1) = (I₀).map (𝟙 _)
  rw [CategoryTheory.Functor.map_comp]
  apply (cancel_mono ((I₀).map (eqToHom e'))).mp
  rw [Category.assoc, h', h, CategoryTheory.Functor.map_id, Category.id_comp]

theorem bigJFixed_fix_target
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X; coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩, sliceExtensionActionMorphism hGX hSX s))
    (hθ : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let y := z.snd.1
      let t := sliceExtensionActionGroupPoint hGX hSX V z
      let actFun := ((s.fiberAction_V y.base ▸ (s.fiberAction y.base).ρ t).asHom).toFunctor
      HEq ((sliceExtensionTotalComparison X₀).map ((CoGrothendieck.ι (sliceExtension X₀) V).map
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι X₀ y.base).map
          (actFun.map (((X₀).mapId ⟨op y.base⟩).hom.toNatTrans.app y.fiber))))
    (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (hz : z.fst.down.as = z.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    ∃ e : (((sliceExtensionActionMorphism hGX hSX s).app ⟨op V⟩).toFunctor.obj z).1 = z.snd.1,
      (I₀).map ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1 ≫ (I₀).map (eqToHom e) =
        (coherentActionTranslation hGX hSX).hom.app ⟨V, z⟩ := by
  have hg := bigJFixed_group_one (T := T) ⟨_, hGX, hSX⟩ V z hz
  let x := z.snd.1
  let g := sliceExtensionActionGroupPoint hGX hSX V z
  let k := ((s.fiberAction_V x.base ▸ (s.fiberAction x.base).ρ g).asHom).toFunctor
  have hk : k = 𝟭 _ := by
    have key : ∀ (D E : Cat.{0,1}) (p : D = E) (r : End D), r = 1 →
        ((p ▸ r : End E).asHom).toFunctor = 𝟭 _ := by
      rintro D _ rfl _ rfl
      rfl
    exact key _ _ (s.fiberAction_V x.base) _ ((congrArg (s.fiberAction x.base).ρ hg).trans
      (map_one _))
  obtain ⟨ha, ht⟩ := coherentActionTranslation_app hGX hSX V z
  have hh := hθ V z
  have hv := sliceExtensionTotalComparison_map_vertical X₀
    ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)
  obtain ⟨e, he⟩ := bigJFixed_theta_unit (B := B) x g hg k hk ha
    (pointTotal_sliceExtensionActionMorphism hGX hSX s V z) _ ((heq_of_eq hv.symm).trans hh)
  exact ⟨e, he.trans ht.symm⟩
local notation "Src" K:max => (J T).toPseudofunctor.comp (Trv[T,K])
theorem bigJFixed_fix_source
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Src K).obj ⟨U⟩))
    (hSF : (Src K).IsStack (Scheme.fppfTopology.over S))
    (α : Trv[T,K] ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X₀ ≅
      sliceExtensionTotalComparison (Src K) ⋙ CoGrothendieck.map
        ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X₀).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison (Src K)).obj z).base) (e.hom.app z))
    {aF : StackInGroupoids.Hom (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X
      (StackOver.ofSlice _ hGF hSF).X}
    (haF : aF = coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice (Src K) hGF hSF)).X,
      (StackOver.ofSlice (Src K) hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice (Src K) hGF hSF),
      aF))
    (hc : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice (Src K) hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice (Src K) hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison (Src K)
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice (Src K) hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι (Src K) y.base).map (((Src K).mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice (Src K) hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩) cell V z)
    (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (hy : y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    cellTotal I₀ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c i.left ≪≫ cell) V y ≫
      (coherentActionTranslation hGX hSX).hom.app
        ⟨V, ((groupSchemeActionProductMap T.X i).left.app ⟨op V⟩).toFunctor.obj y⟩ =
      cellTotal I₀ (productMapSndCell hGF hSF hGX hSX i) V y := by
  subst aF
  have h1 := bigJFixed_group_one (T := T) ⟨_, hGF, hSF⟩ V y hy
  have hl := coherentActionTranslation_hasVerticalLabel hGF hSF V y
  rw [h1] at hl
  exact fixingCell_comp_of_eq_id α e (productMapSndCell hGF hSF hGX hSX i)
    (coherentActionTranslation hGF hSF) (coherentActionTranslation hGX hSX) c cell
    (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e vertical cell V z).mp (hcell V z))
    (fixingArrow_eq_id _ c (fun V z => labelledTotalForget_fixingArrow hGF hSF c V z (hc V z)) hl)
theorem bigJFixed_fix_core
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Src K).obj ⟨U⟩))
    (hSF : (Src K).IsStack (Scheme.fppfTopology.over S))
    (α : Trv[T,K] ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X₀ ≅
      sliceExtensionTotalComparison (Src K) ⋙ CoGrothendieck.map
        ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X₀).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison (Src K)).obj z).base) (e.hom.app z))
    {aF : StackInGroupoids.Hom (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X
      (StackOver.ofSlice _ hGF hSF).X}
    {aX aS : StackInGroupoids.Hom (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X
      (StackOver.ofSlice _ hGX hSX).X}
    (haF : aF = coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
    (haX : aX = coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
    (haS : aS = sliceExtensionActionMorphism hGX hSX s)
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice (Src K) hGF hSF)).X,
      (StackOver.ofSlice (Src K) hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice (Src K) hGF hSF),
      aF))
    (hc : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice (Src K) hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice (Src K) hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison (Src K)
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice (Src K) hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι (Src K) y.base).map (((Src K).mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice (Src K) hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF aX cell V z)
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X; aX, aS))
    (hθ : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let y := z.snd.1
      let t := sliceExtensionActionGroupPoint hGX hSX V z
      let actFun := ((s.fiberAction_V y.base ▸ (s.fiberAction y.base).ρ t).asHom).toFunctor
      HEq ((sliceExtensionTotalComparison X₀).map ((CoGrothendieck.ι (sliceExtension X₀) V).map
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι X₀ y.base).map
          (actFun.map (((X₀).mapId ⟨op y.base⟩).hom.toNatTrans.app y.fiber))))
    (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (hy : y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    ∃ p, ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c i.left ≪≫ cell) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (groupSchemeActionProductMap T.X i).left θ
      ).hom.as.app ⟨op V⟩).toNatTrans.app y) = eqToHom p := by
  subst aX aS
  let m := (groupSchemeActionProductMap T.X i).left
  let z := (m.app ⟨op V⟩).toFunctor.obj y
  have hz : z.fst.down.as = y.fst.down.as :=
    congrArg (fun k => ((k.app ⟨op V⟩).toFunctor.obj y).down.as)
      (groupSchemeActionProductMap_projections T.X i).1
  obtain ⟨ep, ht⟩ := bigJFixed_fix_target hGX hSX (s := s) θ hθ V z
    (hz.trans (hy.trans (congrArg (fun k => k ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) hz.symm)))
  have hf := bigJFixed_fix_source hGX hSX K hGF hSF α i e vertical haF c hc cell hcell V y hy
  let fix := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c i.left ≪≫ cell
  exact bigJFixed_reflect_unit (B := B) (V := V) (d := z.snd)
    ((fix.hom.as.app ⟨op V⟩).toNatTrans.app y) ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)
    _ _ (hf.trans (cellTotal_eqToIso_apply I₀
      (groupSchemeActionProductMap_projections T.X i).2.symm V y)) ep ht
theorem bigJFixed_fix_components
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩).left,
      (sliceExtensionDmStackGroupAction hGX hSX s).smul))
    (hθ : IsStrictCoherentActionComparison (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ s
      (sliceExtensionDmStackGroupAction hGX hSX s).smul θ)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) (hK : B₀.action = Trv[T,K])
    (α : B₀.action ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ (J T).toPseudofunctor.comp B from
          B₀.restrict ▸ (J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF),
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left))
    (hc : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F y.base).map ((F.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩).left))
    (hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) B₀ ⟨B, rfl⟩ α i
      e cell)
    (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X
      (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (hy : y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    ∃ p, ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c i.left ≪≫ cell) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (groupSchemeActionProductMap T.X i).left θ
      ).hom.as.app ⟨op V⟩).toNatTrans.app y) = eqToHom p := by
  obtain ⟨B₁, hB⟩ := B₀
  subst hB
  change B₁ = _ at hK
  subst B₁
  exact bigJFixed_fix_core hGX hSX (s := s) K hGF hSF α i e vertical
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩)
    (sliceExtensionDmStackGroupAction_smul hGX hSX s)
    c hc cell ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cell).mp hcell)
    θ ((IsStrictCoherentActionComparison_def (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ s _ θ).mp hθ) V y hy

/-- At a unit group point the coherent fixing cell followed by the strict comparison
is the equality arrow between the two evaluations. -/
theorem bigJFixed_fix_unit (T : Grp (Over S)) (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (s : StrictSliceGroupAction T X.val)
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left,
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul))
    (hθ : IsStrictCoherentActionComparison A s
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul θ)
    (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (hy : y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X:=T.X)).left) :
    let i := coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val) X A α
    let m := (groupSchemeActionProductMap T.X i).left
    ∃ p, (((coherentFixingCell T F X A α ≪≫ Bicategory.whiskerLeftIso
      (B := SchPseudofunctor.{0}) m θ).hom.as.app ⟨op V⟩).toNatTrans.app y) = eqToHom p := by
  obtain ⟨X, hGX, hSX⟩ := X
  obtain ⟨B, hB⟩ := A
  change _ = X at hB
  subst X
  exact bigJFixed_fix_components hGX hSX (s := s) θ hθ F.val F.property.1 F.property.2
    (trivialCoherentAction (yonedaGrp.obj T) F.val) F.val rfl α _
    (coherentActionUnderlyingMapComparison T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
      ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α)
    (coherentActionUnderlyingMapComparison_vertical T F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α)
    (trivialCoherentActionUnitCell T F) (trivialCoherentActionUnitCell_spec T F) _
    (coherentActionMorphismCell_components (trivialCoherentAction (yonedaGrp.obj T) F.val)
      (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ α _ _ _) V y hy
end HodgeAtoms
