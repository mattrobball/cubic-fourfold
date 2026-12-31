module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_homology_cartesian_face.cech_face_rm_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_repr_etale_canonical
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
import StacksFrontier.AlgebraicGeometry.Recovery04IH.LocalizedToposStructureMap

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "DiagramS" S:max hS:max a:max =>
  representedSmoothCech S hS a

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
private theorem algCechSourceAugmentationNaturality_app
    {Y : StackInGroupoids.{u}} (hY : IsAlgebraicStack Y)
    (a : SmoothAtlas Y.toSchPseudofunctor)
    {m n : SemiSimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (W : Scheme.{u}ᵒᵖ) (x : ((DiagramS Y hY a).obj n).obj.obj W) :
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdY := stackIdentity_isRepresentable Y
    let nat := relativeCechSourceAugmentationNaturality hY idY hIdY a φ
    let Am := (relativeCechAlgebraicSpaceModels hY idY hIdY a m).1.2
    let An := (relativeCechAlgebraicSpaceModels hY idY hIdY a n).1.2
    let rφ : Fin (m.unop.len + 1) → Fin (n.unop.len + 1) :=
      fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map φ.unop k
    let Re := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) rφ idY a.map
    let obj := (Re.app ⟨W⟩).toFunctor.obj ((An.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
    ((nat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((Am.unit.inv.as.app ⟨W⟩).toNatTrans.app obj).fst) ∧
    ((nat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((Am.unit.hom.as.app ⟨W⟩).toNatTrans.app obj).fst) := by
  intro idY hIdY nat Am An rφ Re obj
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (y₀ : F₀.obj ⟨W⟩),
      ((η ≫ μ).as.app ⟨W⟩).toNatTrans.app y₀ =
        ((η.as.app ⟨W⟩).toNatTrans.app y₀) ≫ ((μ.as.app ⟨W⟩).toNatTrans.app y₀) :=
    fun _ _ _ => rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (ψ : G₀ ⟶ Y₀) (y₀ : F₀.obj ⟨W⟩),
      (((η ▷ ψ).as.app ⟨W⟩).toNatTrans.app y₀) =
        ((ψ.app ⟨W⟩).toFunctor.map ((η.as.app ⟨W⟩).toNatTrans.app y₀)) :=
    fun _ _ _ => rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (ψ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (y₀ : F₀.obj ⟨W⟩),
      (((ψ ◁ η).as.app ⟨W⟩).toNatTrans.app y₀) =
        ((η.as.app ⟨W⟩).toNatTrans.app ((ψ.app ⟨W⟩).toFunctor.obj y₀)) :=
    fun _ _ _ => rfl
  have hAssocComp : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
      (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ _ _ => rfl
  have hAssocInvComp : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
      (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ _ _ => rfl
  have hLeftUnitorComp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.leftUnitor f₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hLeftUnitorInvComp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.leftUnitor f₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hMapNatComp : ∀ {A₀ B₀ : Scheme.{u}ᵒᵖ ⥤ Type u}
      (ψ : (Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (y₀ : (Pseudofunctor.ofPresheaf.{u + 1} A₀).obj ⟨W⟩),
      ((((mapNatTransHomOfStrongTransIso ψ).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hMapNatInvComp : ∀ {A₀ B₀ : Scheme.{u}ᵒᵖ ⥤ Type u}
      (ψ : (Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (y₀ : (Pseudofunctor.ofPresheaf.{u + 1} A₀).obj ⟨W⟩),
      ((((mapNatTransHomOfStrongTransIso ψ).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hProjReindexHom : ∀ {F₀ G₀ H₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (t₀ : H₀ ⟶ G₀)
      {I₀ J₀ : Type} (r₀ : J₀ → I₀)
      (y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I₀ f₀ t₀).obj ⟨W⟩),
      ((((relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r₀ f₀ t₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ := by
    intro _ _ _ _ _ _ _ _ _
    simp only [relativeCechLevelProjectionReindex, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Iso.refl_hom]
    rfl
  have hProjReindexInv : ∀ {F₀ G₀ H₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (t₀ : H₀ ⟶ G₀)
      {I₀ J₀ : Type} (r₀ : J₀ → I₀)
      (y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I₀ f₀ t₀).obj ⟨W⟩),
      ((((relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r₀ f₀ t₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ := by
    intro _ _ _ _ _ _ _ _ _
    simp only [relativeCechLevelProjectionReindex, Pseudofunctor.StrongTrans.isoMk_inv_as_app,
      Iso.refl_inv]
    rfl
  constructor
  · simp only [nat, relativeCechSourceAugmentationNaturality_eq, Iso.trans_hom, Iso.symm_hom,
      hcompapp, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, hWRm, hWLm,
      hAssocComp, hAssocInvComp, hLeftUnitorComp, hMapNatComp, hProjReindexHom,
      Category.id_comp]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    rfl
  · simp only [nat, relativeCechSourceAugmentationNaturality_eq, Iso.trans_inv, Iso.symm_inv,
      hcompapp, Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv, hWRm, hWLm,
      hAssocComp, hAssocInvComp, hLeftUnitorInvComp, hMapNatInvComp, hProjReindexInv,
      Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.comp_id]
    rfl

/-- Purely categorical cancellation for a groupoid cell equation `cm = π ≫ q ≫ cn ≫ fp`. -/
private theorem algGroupoid_cell_cancel {C : Type (u + 1)} [Category.{u} C]
    {a b c d e : C} (cm : a ⟶ b) (θm : b ⟶ a) (cn : c ⟶ d) (θn : d ⟶ c)
    (π : a ⟶ e) (q : e ⟶ c) (fp : d ⟶ b)
    [IsIso cn] [IsIso q] [IsIso π]
    (hcm : cm ≫ θm = 𝟙 a) (hcn : cn ≫ θn = 𝟙 c)
    (hMain : cm = π ≫ q ≫ cn ≫ fp) :
    fp ≫ θm ≫ π ≫ q = θn := by
  apply (cancel_epi cn).1
  rw [hcn]
  apply (cancel_epi q).1
  rw [Category.comp_id]
  apply (cancel_epi π).1
  have h1 : π ≫ q ≫ cn ≫ fp ≫ θm ≫ π ≫ q = (π ≫ q ≫ cn ≫ fp) ≫ θm ≫ π ≫ q := by
    simp only [Category.assoc]
  rw [h1, ← hMain, ← Category.assoc, hcm, Category.id_comp]

/-- Action of a composite functor on `eqToHom` matches the outer functor on the transported equality. -/
private theorem algFunctor_comp_map_eqToHom {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C ⥤ D) (F : D ⥤ E) {a b : C} (h : a = b) :
    F.map (eqToHom (congrArg G.obj h)) = (G ⋙ F).map (eqToHom h) := by
  subst h
  simp

/-- The first projection of a reindexed Čech morphism agrees with the first projection of the
original morphism. -/
private theorem algCechFace_fst_reindex_map
    {S : StackInGroupoids.{u}} (a : SmoothAtlas S.toSchPseudofunctor)
    {I J : Type} (r : J → I) (W : Scheme.{u}ᵒᵖ)
    {u₁ u₂ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
        I (𝟙 S.toSchPseudofunctor) a.map).obj ⟨W⟩}
    (g : u₁ ⟶ u₂) :
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal J S.toSchPseudofunctor)
        (relativeCechPowerHom J a.map)).app ⟨W⟩).toFunctor.map
      (((relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r (𝟙 S.toSchPseudofunctor) a.map).app ⟨W⟩).toFunctor.map g) =
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
        (relativeCechPowerHom I a.map)).app ⟨W⟩).toFunctor.map g :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Comparison isomorphism in the degree-`m` Čech level between the lift of a face-map image
and the reindexed lift of the original point, together with the first projections of its
forward and inverse maps. -/
private theorem algRelativeCech_reindex_unit_iso
    {Y : StackInGroupoids.{u}} (hY : IsAlgebraicStack Y)
    (a : SmoothAtlas Y.toSchPseudofunctor)
    {m n : SemiSimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (W : Scheme.{u}ᵒᵖ) (x : ((DiagramS Y hY a).obj n).obj.obj W) :
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdY := stackIdentity_isRepresentable Y
    let Am := (relativeCechAlgebraicSpaceModels hY idY hIdY a m).1.2
    let An := (relativeCechAlgebraicSpaceModels hY idY hIdY a n).1.2
    let rφ : Fin (m.unop.len + 1) → Fin (n.unop.len + 1) :=
      fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map φ.unop k
    let Re := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) rφ idY a.map
    let zn := (An.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    let zm := (Am.inv.app ⟨W⟩).toFunctor.obj ⟨⟨((DiagramS Y hY a).map φ).hom.app W x⟩⟩
    let nat := relativeCechSourceAugmentationNaturality hY idY hIdY a φ
    ∃ α : zm ≅ (Re.app ⟨W⟩).toFunctor.obj zn,
      α.hom.fst = (nat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ ∧
      α.inv.fst = (nat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ := by
  intro idY hIdY Am An rφ Re zn zm nat
  have hnat := algCechSourceAugmentationNaturality_app hY a φ W x
  refine ⟨
    { hom := (Am.unit.inv.as.app ⟨W⟩).toNatTrans.app ((Re.app ⟨W⟩).toFunctor.obj zn)
      inv := (Am.unit.hom.as.app ⟨W⟩).toNatTrans.app ((Re.app ⟨W⟩).toFunctor.obj zn)
      hom_inv_id := congrArg (fun t => (Cat.Hom₂.toNatTrans (t.as.app ⟨W⟩)).app _) Am.unit.inv_hom_id
      inv_hom_id := congrArg (fun t => (Cat.Hom₂.toNatTrans (t.as.app ⟨W⟩)).app _) Am.unit.hom_inv_id },
    hnat.1.symm, hnat.2.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of the concrete Čech square point in an isomorphism of level-`m` source
points, together with its first projection. -/
private theorem algCechFace_sqPtM_tail_iso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (K : Type) (W : Scheme.{u}ᵒᵖ)
    (u₁ u₂ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
        K (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨W⟩)
    (α : u₂ ≅ u₁) :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let sqPt (u : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
          K (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨W⟩) :
        (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
          K idS A.base.map).obj ⟨W⟩ :=
      let θ (i : K) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).app u.fst ≪≫
          (f.app ⟨W⟩).toFunctor.mapIso
            ⟨u.iso.hom i, u.iso.inv i, congrFun u.iso.hom_inv_id i, congrFun u.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app (u.snd i)).symm
      ⟨(f.app ⟨W⟩).toFunctor.obj u.fst,
       fun i => ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.obj (u.snd i),
       ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩
    ∃ κ : sqPt u₁ ≅ sqPt u₂,
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (idS ≫ relativeCechPowerDiagonal K S.toSchPseudofunctor)
          (relativeCechPowerHom K A.base.map)).app ⟨W⟩).toFunctor.map κ.hom =
        (f.app ⟨W⟩).toFunctor.map α.inv.fst := by
  intro cellF idS sqPt
  refine ⟨CategoricalPullback.mkIso
    ((f.app ⟨W⟩).toFunctor.mapIso
      { hom := α.inv.fst
        inv := α.hom.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst α.inv_hom_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst α.hom_inv_id })
    ⟨fun i => ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map
        (α.inv.snd i),
     fun i => ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map
        (α.hom.snd i),
     funext fun i => by
       change ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map (α.inv.snd i) ≫
         ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map (α.hom.snd i) = 𝟙 _
       have hi : α.inv.snd i ≫ α.hom.snd i = 𝟙 _ :=
         congrFun (congrArg CategoricalPullback.Hom.snd α.inv_hom_id) i
       rw [← CategoryTheory.Functor.map_comp, hi, CategoryTheory.Functor.map_id],
     funext fun i => by
       change ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map (α.hom.snd i) ≫
         ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map (α.inv.snd i) = 𝟙 _
       have hi : α.hom.snd i ≫ α.inv.snd i = 𝟙 _ :=
         congrFun (congrArg CategoricalPullback.Hom.snd α.hom_inv_id) i
       rw [← CategoryTheory.Functor.map_comp, hi, CategoryTheory.Functor.map_id]⟩
    (funext fun i => by
      dsimp only [sqPt, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
      have hnatC : (f.app ⟨W⟩).toFunctor.map α.inv.fst ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).hom.app u₂.fst =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).hom.app u₁.fst ≫
          (f.app ⟨W⟩).toFunctor.map α.inv.fst :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).hom.naturality α.inv.fst
      have hnatE : (f.app ⟨W⟩).toFunctor.map ((A.source.map.app ⟨W⟩).toFunctor.map (α.inv.snd i)) ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).inv.app (u₂.snd i) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).inv.app (u₁.snd i) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map
              (α.inv.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).inv.naturality
          (α.inv.snd i)
      have hαcomm : α.inv.fst ≫ u₂.iso.hom i =
          u₁.iso.hom i ≫ (A.source.map.app ⟨W⟩).toFunctor.map (α.inv.snd i) :=
        congrFun α.inv.w i
      have hfm : (f.app ⟨W⟩).toFunctor.map α.inv.fst ≫ (f.app ⟨W⟩).toFunctor.map (u₂.iso.hom i) =
          (f.app ⟨W⟩).toFunctor.map (u₁.iso.hom i) ≫
          (f.app ⟨W⟩).toFunctor.map ((A.source.map.app ⟨W⟩).toFunctor.map (α.inv.snd i)) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hαcomm]
      change (f.app ⟨W⟩).toFunctor.map α.inv.fst ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).hom.app u₂.fst ≫
            (f.app ⟨W⟩).toFunctor.map (u₂.iso.hom i) ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).inv.app (u₂.snd i)) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).hom.app u₁.fst ≫
            (f.app ⟨W⟩).toFunctor.map (u₁.iso.hom i) ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).inv.app (u₁.snd i)) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.map (α.inv.snd i))
      rw [reassoc_of% hnatC, reassoc_of% hfm, hnatE]
      simp only [Category.assoc]), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise compatibility of the Čech square source augmentation cell with face maps. -/
private theorem algCechFace_cell_nat
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsAlgebraicStack X)
    (hS : IsAlgebraicStack S) {m n : SemiSimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (W : Scheme.{u}ᵒᵖ) (x : ((representedSmoothCech X hX A.source).obj n).obj.obj W) :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let D := representedSmoothCech X hX A.source
    let E := DiagramS S hS A.base
    let hw : (D.map φ) ≫ d.app m = d.app n ≫ (E.map φ) := d.naturality φ
    let πm := relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) A.base m
    let θm := (relativeCechSquareSourceAugmentationCell hS hX
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm m).symm
    let θn := (relativeCechSquareSourceAugmentationCell hS hX
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm n).symm
    let pNat := relativeCechSourceAugmentationNaturality hX
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source φ
    let qNat := relativeCechSourceAugmentationNaturality hS
      (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base φ
    let y := (D.map φ).hom.app W x
    let z := (d.app n).hom.app W x
    have hy : (d.app m).hom.app W y = (E.map φ).hom.app W z :=
      congrFun (congrArg (fun t => t.app W) (congrArg InducedCategory.Hom.hom hw)) x
    (f.app ⟨W⟩).toFunctor.map ((pNat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
      (θm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
      (πm.app ⟨W⟩).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hy)) ≫
      (qNat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨z⟩⟩ =
    (θn.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ := by
  intro cellF d D E hw πm θm θn pNat qNat y z hy
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdS := stackIdentity_isRepresentable S
  let cellm := relativeCechSquareSourceAugmentationCell hS hX idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm m
  let celln := relativeCechSquareSourceAugmentationCell hS hX idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
  let AmX := (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.2
  let AnX := (relativeCechAlgebraicSpaceModels hX idX hIdX A.source n).1.2
  let AmS := (relativeCechAlgebraicSpaceModels hS idS hIdS A.base m).1.2
  let rφ : Fin (m.unop.len + 1) → Fin (n.unop.len + 1) :=
    fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map φ.unop k
  let ReX := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) rφ idX A.source.map
  let ReS := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) rφ idS A.base.map
  let zn : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
      (Fin (n.unop.len + 1)) idX A.source.map).obj ⟨W⟩ :=
    (AnX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let zm : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
      (Fin (m.unop.len + 1)) idX A.source.map).obj ⟨W⟩ :=
    (AmX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩
  have hκn_ne := ((relativeCechSquareHasPoints_iff.mp
    (relativeCechSquareMaps_hasPoints hS hX idS idX hIdS hIdX
      f f cellF A.base A.source A.chartMap A.chartComm) n W).1 x)
  let κn_raw := Classical.choice hκn_ne
  let κn := κn_raw ≪≫ eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}
    cellF A.chartComm (Fin (n.unop.len + 1)) ⟨W⟩ zn)
  have hCellN := relativeCechSquareSourceAugmentationCell_app
    (hS := hS) (hS' := hX) (f := idS) (f' := idX)
    (hf := hIdS) (hf' := hIdX) (h := f) (h' := f) (comm := cellF)
    (a := A.base) (a' := A.source) (b := A.chartMap) (e := A.chartComm)
    (n := n) (W := W) x κn
  have hαX_ex := algRelativeCech_reindex_unit_iso hX A.source φ W x
  let αX := hαX_ex.choose
  have hαX_inv := hαX_ex.choose_spec.2
  have hαS_ex := algRelativeCech_reindex_unit_iso hS A.base φ W z
  let αS := hαS_ex.choose
  have hαS_hom := hαS_ex.choose_spec.1
  let κm_mid := (ReS.app ⟨W⟩).toFunctor.mapIso κn
  have htail_ex := algCechFace_sqPtM_tail_iso A (Fin (m.unop.len + 1)) W
    ((ReX.app ⟨W⟩).toFunctor.obj zn) zm αX
  let κm_tail := htail_ex.choose
  have hκm_tail := htail_ex.choose_spec
  let hy' : (⟨⟨(d.app m).hom.app W y⟩⟩ :
      ((ofAlgSpace (E.obj m)).toSchPseudofunctor).obj ⟨W⟩) = ⟨⟨(E.map φ).hom.app W z⟩⟩ :=
    congrArg (fun t => ULift.up (Discrete.mk t)) hy
  let i₁ := eqToIso (congrArg (AmS.inv.app ⟨W⟩).toFunctor.obj hy')
  let κm := i₁ ≪≫ (αS ≪≫ (κm_mid ≪≫ κm_tail))
  have hCellM := relativeCechSquareSourceAugmentationCell_app
    (hS := hS) (hS' := hX) (f := idS) (f' := idX)
    (hf := hIdS) (hf' := hIdX) (h := f) (h' := f) (comm := cellF)
    (a := A.base) (a' := A.source) (b := A.chartMap) (e := A.chartComm)
    (n := m) (W := W) y κm
  let Fm := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (idS ≫ relativeCechPowerDiagonal (Fin (m.unop.len + 1)) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (m.unop.len + 1)) A.base.map)).app ⟨W⟩).toFunctor
  have hSplit : Fm.map κm.hom =
      Fm.map i₁.hom ≫ Fm.map αS.hom ≫ Fm.map κm_mid.hom ≫ Fm.map κm_tail.hom := rfl
  have e₁ : Fm.map i₁.hom = (πm.app ⟨W⟩).toFunctor.map (eqToHom hy') :=
    algFunctor_comp_map_eqToHom (AmS.inv.app ⟨W⟩).toFunctor Fm hy'
  have e₂ : Fm.map αS.hom = (qNat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨z⟩⟩ := hαS_hom
  have e₃ : Fm.map κm_mid.hom = (celln.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ :=
    (algCechFace_fst_reindex_map A.base rφ W κn.hom).trans hCellN.symm
  have e₄ : Fm.map κm_tail.hom =
      (f.app ⟨W⟩).toFunctor.map ((pNat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) :=
    hκm_tail.trans (congrArg (f.app ⟨W⟩).toFunctor.map hαX_inv)
  have hMain := (hCellM.trans hSplit).trans (Stacks.CategoryTheory.comp_congr₄ e₁ e₂ e₃ e₄)
  have hcm_inv : (cellm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
      (θm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩ = 𝟙 _ :=
    congrArg (fun t : _ ⟶ _ => (t.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩) cellm.hom_inv_id
  have hcn_inv : (celln.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
      (θn.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ :=
    congrArg (fun t : _ ⟶ _ => (t.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) celln.hom_inv_id
  have _ : IsIso ((celln.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) :=
    (S.isGroupoid W.unop).all_isIso _
  have _ : IsIso ((qNat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨z⟩⟩) :=
    (S.isGroupoid W.unop).all_isIso _
  have _ : IsIso ((πm.app ⟨W⟩).toFunctor.map (eqToHom hy')) :=
    (S.isGroupoid W.unop).all_isIso _
  exact algGroupoid_cell_cancel
    ((cellm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩)
    ((θm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩)
    ((celln.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩)
    ((θn.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩)
    ((πm.app ⟨W⟩).toFunctor.map (eqToHom hy'))
    ((qNat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨z⟩⟩)
    ((f.app ⟨W⟩).toFunctor.map ((pNat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩))
    hcm_inv hcn_inv hMain

set_option backward.isDefEq.respectTransparency false in
/-- Abstract assembly: given a commutative square of algebraic spaces over a stack morphism
`f : X → S` whose horizontal maps to `X ×_S V_m` and `X ×_S V_n` are representable étale and
whose 2-cells satisfy pointwise compatibility, the induced lift `U_n ⟶ U_m ×_{V_m} V_n` is étale. -/
private theorem algCechFace_lift_isEtale_of_data
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {Um Un Vm Vn : AlgSpace.{u}}
    (dm : Um ⟶ Vm) (dn : Un ⟶ Vn) (p : Un ⟶ Um) (q : Vn ⟶ Vm)
    (hw : p ≫ dm = dn ≫ q)
    (εm : (ofAlgSpace Um).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (εn : (ofAlgSpace Un).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (πm : (ofAlgSpace Vm).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (πn : (ofAlgSpace Vn).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (θm : εm ≫ f ≅ SpaceMap dm ≫ πm)
    (θn : εn ≫ f ≅ SpaceMap dn ≫ πn)
    (pNat : SpaceMap p ≫ εm ≅ εn)
    (qNat : SpaceMap q ≫ πm ≅ πn)
    (hrm : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFibreProductLift.{u, u + 1} f πm εm (SpaceMap dm) θm))
    (hrn : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFibreProductLift.{u, u + 1} f πn εn (SpaceMap dn) θn))
    (hcompat : ∀ (W : Scheme.{u}ᵒᵖ) (x : Un.obj.obj W),
      (f.app ⟨W⟩).toFunctor.map ((pNat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        (θm.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨p.hom.app W x⟩⟩ ≫
        (πm.app ⟨W⟩).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
          (congrFun (congrArg (fun t => t.app W) (congrArg InducedCategory.Hom.hom hw)) x))) ≫
        (qNat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨dn.hom.app W x⟩⟩ =
      (θn.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) :
    IsEtaleSpaceHom
      (ObjectProperty.homMk
        (CategoryTheory.Limits.pullback.lift p.hom dn.hom (congrArg InducedCategory.Hom.hom hw)) :
        Un ⟶ ⟨CategoryTheory.Limits.pullback dm.hom q.hom,
          isAlgebraicSpace_pullback dm.hom q.hom Um.property Vn.property Vm.property⟩) := by
  let rm := twoFibreProductLift.{u, u + 1} f πm εm (SpaceMap dm) θm
  let rn := twoFibreProductLift.{u, u + 1} f πn εn (SpaceMap dn) θn
  let Z₀ : AlgSpace.{u} := ⟨pullback dm.hom q.hom,
    isAlgebraicSpace_pullback dm.hom q.hom Um.property Vn.property Vm.property⟩
  let pr1 : Z₀ ⟶ Um := ObjectProperty.homMk (pullback.fst dm.hom q.hom)
  let pr2 : Z₀ ⟶ Vn := ObjectProperty.homMk (pullback.snd dm.hom q.hom)
  let liftHom : Un ⟶ Z₀ := ObjectProperty.homMk
    (pullback.lift p.hom dn.hom (congrArg InducedCategory.Hom.hom hw))
  have hw1 : pr1 ≫ dm = pr2 ≫ q := InducedCategory.hom_ext pullback.condition
  have hlift1 : liftHom ≫ pr1 = p := InducedCategory.hom_ext (pullback.lift_fst _ _ _)
  have hlift2 : liftHom ≫ pr2 = dn := InducedCategory.hom_ext (pullback.lift_snd _ _ _)
  have hComp1 : SpaceMap pr1 ≫ SpaceMap dm = SpaceMap pr2 ≫ SpaceMap q := by
    change (SpaceMap pr1).vcomp (SpaceMap dm) = (SpaceMap pr2).vcomp (SpaceMap q)
    rw [← ofPresheafHom_comp_algSpace, ← ofPresheafHom_comp_algSpace]
    exact congrArg (fun k : Z₀ ⟶ Vm => SpaceMap k) hw1
  let θZ : (SpaceMap pr1 ≫ εm) ≫ f ≅ SpaceMap pr2 ≫ πn :=
    Bicategory.associator (SpaceMap pr1) εm f ≪≫
    Bicategory.whiskerLeftIso (SpaceMap pr1) θm ≪≫
    (Bicategory.associator (SpaceMap pr1) (SpaceMap dm) πm).symm ≪≫
    Bicategory.whiskerRightIso (eqToIso hComp1) πm ≪≫
    Bicategory.associator (SpaceMap pr2) (SpaceMap q) πm ≪≫
    Bicategory.whiskerLeftIso (SpaceMap pr2) qNat
  have hθZ : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Z₀.obj.obj W.as),
      (θZ.hom.as.app W).toNatTrans.app ⟨⟨z⟩⟩ =
        (θm.hom.as.app W).toNatTrans.app ⟨⟨(pullback.fst dm.hom q.hom).app W.as z⟩⟩ ≫
        (πm.app W).toFunctor.map
          (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
            (congrFun (congrArg (fun t => t.app W.as)
              (pullback.condition (f := dm.hom) (g := q.hom))) z))) ≫
        (qNat.hom.as.app W).toNatTrans.app ⟨⟨(pullback.snd dm.hom q.hom).app W.as z⟩⟩ := by
    intro W z
    have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
        (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (y₀ : F₀.obj W),
        ((η ≫ μ).as.app W).toNatTrans.app y₀ =
          ((η.as.app W).toNatTrans.app y₀) ≫ ((μ.as.app W).toNatTrans.app y₀) := fun _ _ _ => rfl
    have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
        (η : f₀ ⟶ g₀) (ψ : G₀ ⟶ Y₀) (y₀ : F₀.obj W),
        (((η ▷ ψ).as.app W).toNatTrans.app y₀) =
          ((ψ.app W).toFunctor.map ((η.as.app W).toNatTrans.app y₀)) := fun _ _ _ => rfl
    have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
        (ψ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (y₀ : F₀.obj W),
        (((ψ ◁ η).as.app W).toNatTrans.app y₀) =
          ((η.as.app W).toNatTrans.app ((ψ.app W).toFunctor.obj y₀)) := fun _ _ _ => rfl
    have hAC : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
        (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj W),
        ((((Bicategory.associator f₀ g₀ h₀).hom).as.app W).toNatTrans.app y₀) = 𝟙 _ :=
      fun _ _ _ _ => rfl
    have hAI : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
        (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj W),
        ((((Bicategory.associator f₀ g₀ h₀).inv).as.app W).toNatTrans.app y₀) = 𝟙 _ :=
      fun _ _ _ _ => rfl
    simp only [θZ, Iso.trans_hom, Iso.symm_hom, hcompapp, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, hWLm, hWRm, hAC, hAI, Category.id_comp]
    congr 2
    exact congrArg (πm.app W).toFunctor.map (Subsingleton.elim _ _)
  let rm' : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (twoFibreProductStack f πn).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} f πn (SpaceMap pr1 ≫ εm) (SpaceMap pr2) θZ
  have hrm' : IsRepresentableWith (HoldsViaSome @Etale) rm' :=
    cechFace_rm'_repEtale dm q πm πn qNat εm θm hrm θZ hθZ
  have hrn_iso : rn ≅ SpaceMap liftHom ≫ rm' := by
    refine Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x =>
          let hl1 : (pullback.fst dm.hom q.hom).app W.as (liftHom.hom.app W.as x.down.as) =
              p.hom.app W.as x.down.as :=
            congrFun (congrArg (fun t => t.app W.as) (congrArg InducedCategory.Hom.hom hlift1)) x.down.as
          let hl2 : (pullback.snd dm.hom q.hom).app W.as (liftHom.hom.app W.as x.down.as) =
              dn.hom.app W.as x.down.as :=
            congrFun (congrArg (fun t => t.app W.as) (congrArg InducedCategory.Hom.hom hlift2)) x.down.as
          CategoricalPullback.mkIso
            ({ hom := (pNat.inv.as.app W).toNatTrans.app x
               inv := (pNat.hom.as.app W).toNatTrans.app x
               hom_inv_id := congrArg (fun t : εn ⟶ εn => (t.as.app W).toNatTrans.app x) pNat.inv_hom_id
               inv_hom_id := congrArg (fun t : SpaceMap p ≫ εm ⟶ SpaceMap p ≫ εm =>
                 (t.as.app W).toNatTrans.app x) pNat.hom_inv_id } ≪≫
              (εm.app W).toFunctor.mapIso
                (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hl1.symm)))
            (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm))
            (by
              have hθ := hθZ W (liftHom.hom.app W.as x.down.as)
              change (f.app W).toFunctor.map ((pNat.inv.as.app W).toNatTrans.app x ≫
                  (εm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl1.symm))) ≫
                (θZ.hom.as.app W).toNatTrans.app ⟨⟨liftHom.hom.app W.as x.down.as⟩⟩ =
                (θn.hom.as.app W).toNatTrans.app x ≫
                  (πn.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm))
              rw [hθ, CategoryTheory.Functor.map_comp, Category.assoc]
              have hθm_nat' : (f.app W).toFunctor.map
                  ((εm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl1.symm))) ≫
                  (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ =
                (θm.hom.as.app W).toNatTrans.app ⟨⟨p.hom.app W.as x.down.as⟩⟩ ≫
                  (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (dm.hom.app W.as t))) hl1.symm)) :=
                (θm.hom.as.app W).toNatTrans.naturality
                  (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl1.symm))
              have hqNat_nat' : (πm.app W).toFunctor.map
                  (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (q.hom.app W.as t))) hl2.symm)) ≫
                  (qNat.hom.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ =
                (qNat.hom.as.app W).toNatTrans.app ⟨⟨dn.hom.app W.as x.down.as⟩⟩ ≫
                  (πn.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm)) :=
                (qNat.hom.as.app W).toNatTrans.naturality
                  (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm))
              have hmid_map :
                  (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (dm.hom.app W.as t))) hl1.symm)) ≫
                  (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                      (congrFun (congrArg (fun t => t.app W.as)
                        (pullback.condition (f := dm.hom) (g := q.hom))) (liftHom.hom.app W.as x.down.as)))) =
                  (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                      (congrFun (congrArg (fun t => t.app W.as) (congrArg InducedCategory.Hom.hom hw)) x.down.as))) ≫
                  (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (q.hom.app W.as t))) hl2.symm)) := by
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg (πm.app W).toFunctor.map (Subsingleton.elim _ _)
              have hchain : (f.app W).toFunctor.map ((pNat.inv.as.app W).toNatTrans.app x) ≫
                  (f.app W).toFunctor.map ((εm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl1.symm))) ≫
                  (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ ≫
                  (πm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                    (congrFun (congrArg (fun t => t.app W.as)
                      (pullback.condition (f := dm.hom) (g := q.hom))) (liftHom.hom.app W.as x.down.as)))) ≫
                  (qNat.hom.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ =
                ((f.app W).toFunctor.map ((pNat.inv.as.app W).toNatTrans.app x) ≫
                  (θm.hom.as.app W).toNatTrans.app ⟨⟨p.hom.app W.as x.down.as⟩⟩ ≫
                  (πm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                    (congrFun (congrArg (fun t => t.app W.as) (congrArg InducedCategory.Hom.hom hw)) x.down.as))) ≫
                  (qNat.hom.as.app W).toNatTrans.app ⟨⟨dn.hom.app W.as x.down.as⟩⟩) ≫
                  (πn.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm)) := by
                rw [reassoc_of% hθm_nat', reassoc_of% hmid_map, hqNat_nat']
                simp only [Category.assoc]
              exact hchain.trans (congrArg (· ≫ (πn.app W).toFunctor.map
                (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hl2.symm)))
                (hcompat W.as x.down.as))))
        (fun {x₁ x₂} g => by
          cases x₁ with | up x₁ => cases x₂ with | up x₂ =>
          cases x₁ with | mk x₁ => cases x₂ with | mk x₂ =>
          obtain rfl : x₁ = x₂ := Discrete.eq_of_hom g
          have hg : g = 𝟙 _ := rfl
          subst hg; simp)))
      (fun {W V} u => by
        apply Cat.Hom₂.ext
        ext x
        apply CategoricalPullback.hom_ext
        · let pW : ((SpaceMap p).app W).toFunctor.obj x =
              ⟨⟨pr1.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ :=
            congrArg (fun t => ULift.up (Discrete.mk t))
              (congrFun (congrArg (fun t => t.app W.as) (congrArg InducedCategory.Hom.hom hlift1.symm))
                x.down.as)
          let pV : ((SpaceMap p).app V).toFunctor.obj (((ofAlgSpace Un).toSchPseudofunctor.map u).toFunctor.obj x) =
              ⟨⟨pr1.hom.app V.as (liftHom.hom.app V.as (Un.obj.map u.as x.down.as))⟩⟩ :=
            congrArg (fun t => ULift.up (Discrete.mk t))
              (congrFun (congrArg (fun t => t.app V.as) (congrArg InducedCategory.Hom.hom hlift1.symm))
                (Un.obj.map u.as x.down.as))
          have hnat := congrArg (fun t => (Cat.Hom₂.toNatTrans t).app x) (pNat.inv.as.naturality u)
          change ((pNat.inv.as.app V).toNatTrans.app _ ≫ (εm.app V).toFunctor.map (eqToHom pV)) ≫
              (((SpaceMap liftHom ≫ rm').naturality u).hom.toNatTrans.app x).fst =
            ((rn.naturality u).hom.toNatTrans.app x).fst ≫
              (X.toSchPseudofunctor.map u).toFunctor.map
                ((pNat.inv.as.app W).toNatTrans.app x ≫ (εm.app W).toFunctor.map (eqToHom pW))
          rw [CategoryTheory.Functor.map_comp]
          have hrmNat : (((SpaceMap liftHom ≫ rm').naturality u).hom.toNatTrans.app x).fst =
              (εm.app V).toFunctor.map
                (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                  ((NatTrans.naturality_apply pr1.hom u.as (liftHom.hom.app W.as x.down.as)).symm.trans
                    (congrArg (pr1.hom.app V.as) (NatTrans.naturality_apply liftHom.hom u.as x.down.as).symm)).symm)) ≫
              (εm.naturality u).hom.toNatTrans.app ⟨⟨pr1.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ := by
            simp only [rm', twoFibreProductLift, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
            change (εm.app V).toFunctor.map
                (((SpaceMap pr1).app V).toFunctor.map (((SpaceMap liftHom).naturality u).hom.toNatTrans.app x)) ≫
                ((SpaceMap pr1 ≫ εm).naturality u).hom.toNatTrans.app (((SpaceMap liftHom).app W).toFunctor.obj x) = _
            rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, ← CategoryTheory.Functor.map_comp_assoc]
            congr 1
            exact congrArg (εm.app V).toFunctor.map (Subsingleton.elim _ _)
          rw [hrmNat, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
          have hsub : (eqToHom pV ≫
              eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
                ((NatTrans.naturality_apply pr1.hom u.as (liftHom.hom.app W.as x.down.as)).symm.trans
                  (congrArg (pr1.hom.app V.as) (NatTrans.naturality_apply liftHom.hom u.as x.down.as).symm)).symm)) =
              ((SpaceMap p).naturality u).hom.toNatTrans.app x ≫
              ((ofAlgSpace Um).toSchPseudofunctor.map u).toFunctor.map (eqToHom pW) :=
            Subsingleton.elim _ _
          have hpcomp : ((SpaceMap p ≫ εm).naturality u).hom.toNatTrans.app x =
              (εm.app V).toFunctor.map (((SpaceMap p).naturality u).hom.toNatTrans.app x) ≫
                (εm.naturality u).hom.toNatTrans.app (((SpaceMap p).app W).toFunctor.obj x) := by
            rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          have hεnat' :
              (εm.app V).toFunctor.map
                (((ofAlgSpace Um).toSchPseudofunctor.map u).toFunctor.map (eqToHom pW)) ≫
              (εm.naturality u).hom.toNatTrans.app
                ⟨⟨pr1.hom.app W.as (liftHom.hom.app W.as x.down.as)⟩⟩ =
              (εm.naturality u).hom.toNatTrans.app (((SpaceMap p).app W).toFunctor.obj x) ≫
              (X.toSchPseudofunctor.map u).toFunctor.map ((εm.app W).toFunctor.map (eqToHom pW)) :=
            (εm.naturality u).hom.toNatTrans.naturality (eqToHom pW)
          have hStep : (pNat.inv.as.app V).toNatTrans.app
                (((ofAlgSpace Un).toSchPseudofunctor.map u).toFunctor.obj x) ≫
              (εm.app V).toFunctor.map (((SpaceMap p).naturality u).hom.toNatTrans.app x) ≫
              (εm.naturality u).hom.toNatTrans.app (((SpaceMap p).app W).toFunctor.obj x) =
              ((rn.naturality u).hom.toNatTrans.app x).fst ≫
                (X.toSchPseudofunctor.map u).toFunctor.map ((pNat.inv.as.app W).toNatTrans.app x) := by
            rw [← hpcomp]
            exact hnat
          rw [hsub, CategoryTheory.Functor.map_comp, Category.assoc, hεnat']
          have hStep' :
              ((pNat.inv.as.app V).toNatTrans.app
                  (((ofAlgSpace Un).toSchPseudofunctor.map u).toFunctor.obj x) ≫
                (εm.app V).toFunctor.map (((SpaceMap p).naturality u).hom.toNatTrans.app x)) ≫
                (εm.naturality u).hom.toNatTrans.app (((SpaceMap p).app W).toFunctor.obj x) =
              ((rn.naturality u).hom.toNatTrans.app x).fst ≫
                (X.toSchPseudofunctor.map u).toFunctor.map ((pNat.inv.as.app W).toNatTrans.app x) := by
            rw [Category.assoc]
            exact hStep
          rw [← Category.assoc, ← Category.assoc]
          erw [hStep']
          exact Category.assoc _ _ _
        · exact Subsingleton.elim _ _)
  exact isEtaleSpaceHom_of_stackMaps_repEtale liftHom rn rm' hrn_iso hrn hrm'

/-- In a compatible presentation of `f : X → S`, the induced morphism from the `n`-th
source Čech space to the fibre product of the `m`-th source Čech space with the `n`-th
target Čech space over the `m`-th target Čech space along a face map `φ : n ⟶ m` is étale. -/
theorem relativeCotangentPresentation_cechFace_lift_isEtale_algebraic
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsAlgebraicStack X)
    (hS : IsAlgebraicStack S) {m n : SemiSimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let D := representedSmoothCech X hX A.source
    let E := DiagramS S hS A.base
    let hw : (D.map φ) ≫ d.app m = d.app n ≫ (E.map φ) := d.naturality φ
    IsEtaleSpaceHom
      (ObjectProperty.homMk
        (CategoryTheory.Limits.pullback.lift (D.map φ).hom (d.app n).hom
          (congrArg InducedCategory.Hom.hom hw)) :
        D.obj n ⟶ ⟨CategoryTheory.Limits.pullback (d.app m).hom (E.map φ).hom,
          isAlgebraicSpace_pullback (d.app m).hom (E.map φ).hom
            (D.obj m).property (E.obj n).property (E.obj m).property⟩) := by
  intro cellF d D E hw
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdS := stackIdentity_isRepresentable S
  let εm := relativeCechSourceAugmentation hX idX hIdX A.source m
  let εn := relativeCechSourceAugmentation hX idX hIdX A.source n
  let πm := relativeCechSourceAugmentation hS idS hIdS A.base m
  let πn := relativeCechSourceAugmentation hS idS hIdS A.base n
  let θm : εm ≫ f ≅ SpaceMap (d.app m) ≫ πm :=
    (relativeCechSquareSourceAugmentationCell hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm m).symm
  let θn : εn ≫ f ≅ SpaceMap (d.app n) ≫ πn :=
    (relativeCechSquareSourceAugmentationCell hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n).symm
  let rm := twoFibreProductLift.{u, u + 1} f πm εm (SpaceMap (d.app m)) θm
  let rn := twoFibreProductLift.{u, u + 1} f πn εn (SpaceMap (d.app n)) θn
  have hrm : IsRepresentableWith (HoldsViaSome @Etale) rm :=
    relativeDmCotangentPresentation_cechSourceMap_reprEtale hX hS A m rm
      (twoFibreProductLift_fstIso.{u, u + 1} f πm εm (SpaceMap (d.app m)) θm)
      (twoFibreProductLift_sndIso.{u, u + 1} f πm εm (SpaceMap (d.app m)) θm)
      (twoFibreProductLift_comm.{u, u + 1} f πm εm (SpaceMap (d.app m)) θm)
  have hrn : IsRepresentableWith (HoldsViaSome @Etale) rn :=
    relativeDmCotangentPresentation_cechSourceMap_reprEtale hX hS A n rn
      (twoFibreProductLift_fstIso.{u, u + 1} f πn εn (SpaceMap (d.app n)) θn)
      (twoFibreProductLift_sndIso.{u, u + 1} f πn εn (SpaceMap (d.app n)) θn)
      (twoFibreProductLift_comm.{u, u + 1} f πn εn (SpaceMap (d.app n)) θn)
  let pNat : SpaceMap (D.map φ) ≫ εm ≅ εn :=
    relativeCechSourceAugmentationNaturality hX idX hIdX A.source φ
  let qNat : SpaceMap (E.map φ) ≫ πm ≅ πn :=
    relativeCechSourceAugmentationNaturality hS idS hIdS A.base φ
  exact algCechFace_lift_isEtale_of_data (d.app m) (d.app n) (D.map φ) (E.map φ) hw
    εm εn πm πn θm θn pNat qNat hrm hrn (fun W x => algCechFace_cell_nat A hX hS φ W x)


end HodgeAtoms.Stack
