module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.map_extension
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalContinuousMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {F P Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F Q)
  (p a : StackInGroupoids.Hom P F)
  (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)

/-- The component of the cell of a square on the total category is the inclusion of its component
in the fibre. -/
theorem squareCellComponent_eq_fibre (w : P.toSchPseudofunctor.CoGrothendieck) :
    squareCellComponent p t a t cell w =
      (ι Q.toSchPseudofunctor w.base).map (cellAt cell.hom ⟨op w.base⟩ w.fiber) :=
  (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom cell w))

/-- Every arrow of the total category between images of the atlas is, after an isomorphism of the
atlas at its source and an arrow of the atlas at its target, a component of the cell. -/
theorem exists_cell_factorization
    (cart : IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p a cell)
    (x y : F.toSchPseudofunctor.CoGrothendieck) (k : (map t).obj x ⟶ (map t).obj y) :
    ∃ (w : P.toSchPseudofunctor.CoGrothendieck) (α : (map p).obj w ⟶ x)
      (β : (map a).obj w ⟶ y), IsIso α ∧
        (map t).map α ≫ k = squareCellComponent p t a t cell w ≫ (map t).map β := by
  have := F.isGroupoid
  let e := (Cat.Hom.toNatIso (t.naturality k.base.op.toLoc)).app y.fiber
  obtain ⟨z, f, g, hz⟩ := (isTwoCartesianWithCell_iff_points.mp cart).2.2 ⟨op x.base⟩ x.fiber
    ((F.toSchPseudofunctor.map k.base.op.toLoc).toFunctor.obj y.fiber) (k.fiber ≫ e.inv)
  refine ⟨⟨x.base, z⟩, (ι F.toSchPseudofunctor x.base).map f, ⟨k.base, g⟩,
    (ι F.toSchPseudofunctor x.base).map_isIso f, ?_⟩
  rw [squareCellComponent_eq_fibre,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  refine (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_mk
    (F := Q.toSchPseudofunctor) x.base ((t.app ⟨op x.base⟩).toFunctor.map f)
    (Y := (map t).obj y) k.base k.fiber).trans
    (Eq.trans ?_ (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_mk
      (F := Q.toSchPseudofunctor) x.base (cellAt cell.hom ⟨op x.base⟩ z)
      (Y := (map t).obj y) k.base ((t.app ⟨op x.base⟩).toFunctor.map g ≫ e.hom)).symm)
  refine congrArg (fun m => (⟨k.base, m⟩ : Pseudofunctor.CoGrothendieck.Hom
    (⟨x.base, (t.app ⟨op x.base⟩).toFunctor.obj ((p.app ⟨op x.base⟩).toFunctor.obj z)⟩ :
      Q.toSchPseudofunctor.CoGrothendieck) ((map t).obj y))) ?_
  calc (t.app ⟨op x.base⟩).toFunctor.map f ≫ k.fiber
    _ = ((t.app ⟨op x.base⟩).toFunctor.map f ≫ k.fiber ≫ e.inv) ≫ e.hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := (congrArg (fun m => m ≫ e.hom) hz).trans (Category.assoc _ _ _)

/-- The tests of the target which come from an fppf atlas cover every test. -/
theorem isCoverDense_inducedAtlas
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) :
    (inducedFunctor (map t).obj).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y, m, hf, hp, hs⟩ := cover x
  have hm : Sieve.generate (Presieve.singleton m) ∈
      (Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology x := by
    refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
    have h : Presieve.ofArrows (fun _ : Unit => y.base) (fun _ => m.base) ∈
        Scheme.fppfPrecoverage x.base :=
      (Scheme.ofArrows_mem_precoverage_iff _).mpr
        ⟨fun s => ⟨(), hs.surj s⟩, fun _ => ⟨hf, hp⟩⟩
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨j⟩
    exact ⟨_, m, 𝟙 _, Sieve.le_generate _ _ _ (Presieve.singleton_self m),
      (Category.id_comp _).symm⟩
  refine GrothendieckTopology.superset_covering _ ?_ hm
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact Presieve.in_coverByImage (inducedFunctor (map t).obj)
    (Y := (y : InducedCategory _ (map t).obj)) m

/-- A map between the pullbacks of two bundles to an fppf atlas which commutes with the
canonical maps of the cell of the self-intersection square descends to a map of the bundles. -/
theorem exists_carrierMap_of_atlasMap
    (cart : IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p a cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (D₁ D₂ : StackFiniteLocallyFreeModule Q)
    (φ : (stackFiniteLocallyFree_pullback t D₁).carrier ⟶
      (stackFiniteLocallyFree_pullback t D₂).carrier)
    (hφ : stackFiniteLocallyFree_pullbackMap a φ ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₂ =
      stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₁ ≫
        stackFiniteLocallyFree_pullbackMap p φ) :
    ∃ ψ : D₁.carrier ⟶ D₂.carrier, stackFiniteLocallyFree_pullbackMap t ψ = φ := by
  have := isCoverDense_inducedAtlas t cover
  have hv := congrArg (fun f => f.val) hφ
  simp only [SheafOfModules.comp_val, stackFiniteLocallyFree_pullbackMap_val] at hv
  obtain ⟨ψ, hψ⟩ := exists_presheafMap_of_restriction (map t)
    ((Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) (M := D₁.carrier.val) (N := D₂.carrier.val) D₂.carrier.isSheaf φ.val
    fun x y k => restriction_naturality_of_factorization (map t) φ.val k <| by
      obtain ⟨w, α, β, hα, hk⟩ := exists_cell_factorization t p a cell cart x y k
      refine ⟨_, _, α, β, squareCellComponent p t a t cell w, hα, hk, fun z => ?_⟩
      have h := congrArg (fun f => f.app (op w)) hv
      rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, stackModuleCellMap_val_app,
        stackModuleCellMap_val_app] at h
      exact (ConcreteCategory.congr_hom h z).symm
  exact ⟨⟨ψ⟩, SheafOfModules.hom_ext
    ((stackFiniteLocallyFree_pullbackMap_val t (M := D₁) (N := D₂) ⟨ψ⟩).trans hψ)⟩

/-- Maps of bundles which agree on an fppf atlas agree. -/
theorem carrierMap_ext_of_atlas
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    {D₁ D₂ : StackFiniteLocallyFreeModule Q} {ψ ψ' : D₁.carrier ⟶ D₂.carrier}
    (h : stackFiniteLocallyFree_pullbackMap t ψ = stackFiniteLocallyFree_pullbackMap t ψ') :
    ψ = ψ' := by
  have := isCoverDense_inducedAtlas t cover
  have hv := congrArg (fun f => f.val) h
  simp only [stackFiniteLocallyFree_pullbackMap_val] at hv
  exact SheafOfModules.hom_ext (presheafMap_ext_of_restriction (map t)
    ((Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) D₂.carrier.isSheaf hv)

/-- An isomorphism between the pullbacks of two bundles to an fppf atlas which commutes with the
canonical maps of the cell of the self-intersection square descends to an isomorphism of the
bundles. The ranks play no role. -/
theorem exists_carrierIso_of_atlasIso
    (cart : IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p a cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (D₁ D₂ : StackFiniteLocallyFreeModule Q)
    (φ : (stackFiniteLocallyFree_pullback t D₁).carrier ≅
      (stackFiniteLocallyFree_pullback t D₂).carrier)
    (hφ : stackFiniteLocallyFree_pullbackMap a φ.hom ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₂ =
      stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₁ ≫
        stackFiniteLocallyFree_pullbackMap p φ.hom) :
    ∃ e : D₁.carrier ≅ D₂.carrier, stackFiniteLocallyFree_pullbackMap t e.hom = φ.hom := by
  obtain ⟨f, hf⟩ := exists_carrierMap_of_atlasMap t p a cell cart cover D₁ D₂ φ.hom hφ
  have ha : stackFiniteLocallyFree_pullbackMap a φ.inv ≫
      stackFiniteLocallyFree_pullbackMap a φ.hom = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, φ.inv_hom_id,
      stackFiniteLocallyFree_pullbackMap_id]
  have hp : stackFiniteLocallyFree_pullbackMap p φ.hom ≫
      stackFiniteLocallyFree_pullbackMap p φ.inv = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, φ.hom_inv_id,
      stackFiniteLocallyFree_pullbackMap_id]
  obtain ⟨g, hg⟩ := exists_carrierMap_of_atlasMap t p a cell cart cover D₂ D₁ φ.inv (by
    have h := congrArg (fun m => stackFiniteLocallyFree_pullbackMap a φ.inv ≫ m ≫
      stackFiniteLocallyFree_pullbackMap p φ.inv) hφ
    simp only [Category.assoc, hp, Category.comp_id] at h
    rw [← h, ← Category.assoc, ← Category.assoc, ha, Category.id_comp])
  refine ⟨⟨f, g, carrierMap_ext_of_atlas t cover ?_, carrierMap_ext_of_atlas t cover ?_⟩, hf⟩
  · rw [stackFiniteLocallyFree_pullbackMap_comp, hf, hg, φ.hom_inv_id,
      stackFiniteLocallyFree_pullbackMap_id]
  · rw [stackFiniteLocallyFree_pullbackMap_comp, hf, hg, φ.inv_hom_id,
      stackFiniteLocallyFree_pullbackMap_id]

end HodgeAtoms.Stack
