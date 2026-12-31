module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.scheme_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The component of a cell `(j ≫ f) ≅ f'` at an object `y` of the source stack, as an arrow
between the images of `y` under `f ∘ j` and `f'` in the total category of the target. -/
@[blueprint "conormal_cell_component"]
def conormalCellComponent {F' F X : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F' F}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    (Pseudofunctor.CoGrothendieck.map f).obj
        ((Pseudofunctor.CoGrothendieck.map j).obj y) ⟶
      (Pseudofunctor.CoGrothendieck.map f').obj y :=
  (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y ≫
    (totalModificationComponent cell y).hom

/-- The component of a cell lies over the identity of the base scheme. -/
@[blueprint "conormal_cell_component_base"]
theorem conormalCellComponent_base {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    (conormalCellComponent cell y).base = 𝟙 _ := by
  have h1 : ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y).base = 𝟙 y.base := rfl
  have h2 : ((totalModificationComponent cell y).hom).base = 𝟙 y.base := rfl
  show ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y).base ≫
      ((totalModificationComponent cell y).hom).base = 𝟙 y.base
  rw [h1, h2]
  exact Category.id_comp _

/-- The component of a cell is the inverse comparison for the composite followed by the
component of the cell modification. -/
@[blueprint "conormal_cell_component_eq"]
theorem conormalCellComponent_eq {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    conormalCellComponent cell y =
      (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y ≫
        (totalModificationComponent cell y).hom := by
  simp only [conormalCellComponent]

/-- The components of a cell are natural in the object of the source stack. -/
@[blueprint "conormal_cell_component_naturality"]
theorem conormalCellComponent_naturality {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    {y' y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor} (k : y' ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map f).map
        ((Pseudofunctor.CoGrothendieck.map j).map k) ≫ conormalCellComponent cell y =
      conormalCellComponent cell y' ≫ (Pseudofunctor.CoGrothendieck.map f').map k := by
  have h1 := (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.naturality k
  have h2 := totalModificationComponent_naturality cell k
  simp only [Functor.comp_map] at h1
  show (Pseudofunctor.CoGrothendieck.map f).map
        ((Pseudofunctor.CoGrothendieck.map j).map k) ≫
        ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y ≫
          (totalModificationComponent cell y).hom) =
      ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y' ≫
        (totalModificationComponent cell y').hom) ≫
        (Pseudofunctor.CoGrothendieck.map f').map k
  calc (Pseudofunctor.CoGrothendieck.map f).map
          ((Pseudofunctor.CoGrothendieck.map j).map k) ≫
          ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y ≫
            (totalModificationComponent cell y).hom) =
        (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y' ≫
          (Pseudofunctor.CoGrothendieck.map (j ≫ f)).map k ≫
          (totalModificationComponent cell y).hom := by
        rw [← Category.assoc, h1, Category.assoc]
    _ = (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y' ≫
          (totalModificationComponent cell y').hom ≫
          (Pseudofunctor.CoGrothendieck.map f').map k := by
        rw [h2]
    _ = ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y' ≫
          (totalModificationComponent cell y').hom) ≫
          (Pseudofunctor.CoGrothendieck.map f').map k := by
        rw [Category.assoc]
/-- The inverse of the component of a cell `(j ≫ f) ≅ f'` at an object `y`. -/
@[blueprint "conormal_cell_component_inv"]
def conormalCellComponentInv {F' F X : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F' F}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    (Pseudofunctor.CoGrothendieck.map f').obj y ⟶
      (Pseudofunctor.CoGrothendieck.map f).obj
        ((Pseudofunctor.CoGrothendieck.map j).obj y) :=
  (totalModificationComponent cell y).inv ≫
    (Pseudofunctor.CoGrothendieck.mapCompIso j f).hom.app y

/-- The component of a cell followed by its inverse is the identity. -/
@[blueprint "conormal_cell_component_comp_inv"]
theorem conormalCellComponent_comp_inv {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    conormalCellComponent cell y ≫ conormalCellComponentInv cell y = 𝟙 _ := by
  calc conormalCellComponent cell y ≫ conormalCellComponentInv cell y
      = (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y ≫
          ((totalModificationComponent cell y).hom ≫
            (totalModificationComponent cell y).inv) ≫
          (Pseudofunctor.CoGrothendieck.mapCompIso j f).hom.app y := by
        simp only [conormalCellComponent, conormalCellComponentInv, Category.assoc]
    _ = 𝟙 _ := by
        rw [Iso.hom_inv_id, Category.id_comp]
        exact Iso.inv_hom_id_app _ _

/-- The inverse of the component of a cell followed by the component is the identity. -/
@[blueprint "conormal_cell_component_inv_comp"]
theorem conormalCellComponent_inv_comp {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    conormalCellComponentInv cell y ≫ conormalCellComponent cell y = 𝟙 _ := by
  calc conormalCellComponentInv cell y ≫ conormalCellComponent cell y
      = (totalModificationComponent cell y).inv ≫
          ((Pseudofunctor.CoGrothendieck.mapCompIso j f).hom.app y ≫
            (Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app y) ≫
          (totalModificationComponent cell y).hom := by
        simp only [conormalCellComponent, conormalCellComponentInv, Category.assoc]
    _ = 𝟙 _ := by
        rw [Iso.hom_inv_id_app, Category.id_comp, Iso.inv_hom_id]

instance {F' F X : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F' F}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor) :
    IsIso (conormalCellComponent cell y) :=
  ⟨conormalCellComponentInv cell y, conormalCellComponent_comp_inv cell y,
    conormalCellComponent_inv_comp cell y⟩

/-- Pulling a conormal surjection back along a composite of two chart arrows is pulling it back
along each arrow in turn, when the second square is Cartesian. -/
@[blueprint "conormal_surjection_formula_comp"]
theorem conormalSurjection_formula_comp {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    (A' : ClosedBaseChangeChart f') (A0 A : ClosedBaseChangeChart f)
    (hA0 : IsRepresentableWith (HoldsViaSome @Smooth) A0.t)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a0 : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ A0.u)
    (b0 : schemePointObject A'.t ⟶ schemePointObject A0.t)
    (comm0 : A'.immersion ≫ b0.base = a0.base ≫ A0.immersion)
    (c : A0.u ⟶ A.u) (b : schemePointObject A0.t ⟶ schemePointObject A.t)
    (hc : (Pseudofunctor.CoGrothendieck.map f).map c ≫ A.arrow = A0.arrow ≫ b)
    (sqc : IsPullback A0.immersion c.base b.base A.immersion)
    (comm : A'.immersion ≫ (b0.base ≫ b.base) = (a0.base ≫ c.base) ≫ A.immersion) :
    (dualPullbackIsoOfIso (a0 ≫ c).base (N.pullback A.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N (a0 ≫ c))).inv ≫
      (Scheme.Modules.pullback (a0 ≫ c).base).map (q.map A hA) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A)
          (ClosedBaseChangeChart.immersion_closed A') comm =
    (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N a0)).inv ≫
      (Scheme.Modules.pullback a0.base).map (q.map A0 hA0) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A0)
          (ClosedBaseChangeChart.immersion_closed A') comm0 := by
  haveI := ClosedBaseChangeChart.immersion_closed A'
  haveI := ClosedBaseChangeChart.immersion_closed A0
  haveI := ClosedBaseChangeChart.immersion_closed A
  have hnat := q.naturality A0 A hA0 hA c b hc sqc
  have hCS : @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed A)
        (ClosedBaseChangeChart.immersion_closed A0) sqc.w =
      @conormalCartesianMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed A)
        (ClosedBaseChangeChart.immersion_closed A0) sqc :=
    (@conormalCartesianMap_eq_conormalSquareMap _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed A)
      (ClosedBaseChangeChart.immersion_closed A0) sqc).symm
  have hpaste := @HodgeAtoms.conormalSquareMap_pasting _ _ _ _ _ _ _ _ _ _ _ _ _
    (ClosedBaseChangeChart.immersion_closed A)
    (ClosedBaseChangeChart.immersion_closed A0)
    (ClosedBaseChangeChart.immersion_closed A') sqc.w comm0 comm
  have hdual : (dualPullbackIsoOfIso (a0 ≫ c).base (N.pullback A.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N (a0 ≫ c))).inv =
      (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N a0)).inv ≫
        (Scheme.Modules.pullback a0.base).map
          (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
        (Scheme.Modules.pullbackComp a0.base c.base).hom.app
          (N.pullback A.u).dual.obj := by
    have h := dualPullbackIsoOfIso_trans_comp N a0 c
    have hiso : dualPullbackIsoOfIso (a0 ≫ c).base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N (a0 ≫ c)) =
        (Scheme.Modules.pullbackComp a0.base c.base).symm.app _ ≪≫
          (Scheme.Modules.pullback a0.base).mapIso
            (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)) ≪≫
          dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0) := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      exact h
    rw [hiso]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]
    rfl
  have hinner : ((dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
        (stackFiniteLocallyFree_trans N c)).inv ≫
      (Scheme.Modules.pullback c.base).map (q.map A hA)) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A0) sqc.w = q.map A0 hA0 := by
    calc ((dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
          (Scheme.Modules.pullback c.base).map (q.map A hA)) ≫
          @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A)
            (ClosedBaseChangeChart.immersion_closed A0) sqc.w
        = (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
            ((Scheme.Modules.pullback c.base).map (q.map A hA) ≫
              @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A)
                (ClosedBaseChangeChart.immersion_closed A0) sqc.w) :=
          Category.assoc _ _ _
      _ = (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
            ((Scheme.Modules.pullback c.base).map (q.map A hA) ≫
              @conormalCartesianMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A)
                (ClosedBaseChangeChart.immersion_closed A0) sqc) :=
          congrArg (fun φ => (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
            ((Scheme.Modules.pullback c.base).map (q.map A hA) ≫ φ)) hCS
      _ = (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫
            ((dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)).hom ≫ q.map A0 hA0) :=
          congrArg (fun φ => (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
            (stackFiniteLocallyFree_trans N c)).inv ≫ φ) hnat
      _ = q.map A0 hA0 :=
          (Category.assoc _ _ _).symm.trans (by
            rw [Iso.inv_hom_id]
            exact Category.id_comp _)
  calc (dualPullbackIsoOfIso (a0 ≫ c).base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N (a0 ≫ c))).inv ≫
        (Scheme.Modules.pullback (a0 ≫ c).base).map (q.map A hA) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A)
          (ClosedBaseChangeChart.immersion_closed A') comm
      = (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (Scheme.Modules.pullback a0.base).map
            (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)).inv ≫
          (((Scheme.Modules.pullback c.base ⋙ Scheme.Modules.pullback a0.base).map
              (q.map A hA)) ≫
            ((Scheme.Modules.pullbackComp a0.base c.base).hom.app
                A.immersion.conormal.obj ≫
              @conormalSquareMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A)
                (ClosedBaseChangeChart.immersion_closed A') comm)) := by
        rw [hdual]
        exact congrArg (fun φ => (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (Scheme.Modules.pullback a0.base).map
            (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)).inv ≫ φ)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ @conormalSquareMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A)
                (ClosedBaseChangeChart.immersion_closed A') comm)
              ((Scheme.Modules.pullbackComp a0.base c.base).hom.naturality
                (q.map A hA)).symm).trans (Category.assoc _ _ _)))
    _ = (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (Scheme.Modules.pullback a0.base).map
            (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)).inv ≫
          (((Scheme.Modules.pullback c.base ⋙ Scheme.Modules.pullback a0.base).map
              (q.map A hA)) ≫
            ((Scheme.Modules.pullback a0.base).map
                (@conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed A)
                  (ClosedBaseChangeChart.immersion_closed A0) sqc.w) ≫
              @conormalSquareMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A0)
                (ClosedBaseChangeChart.immersion_closed A') comm0)) :=
        congrArg (fun φ => (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (Scheme.Modules.pullback a0.base).map
            (dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
              (stackFiniteLocallyFree_trans N c)).inv ≫ φ)
          (congrArg (fun ψ => ((Scheme.Modules.pullback c.base ⋙
              Scheme.Modules.pullback a0.base).map (q.map A hA)) ≫ ψ) hpaste.symm)
    _ = (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (((Scheme.Modules.pullback a0.base).map
              ((dualPullbackIsoOfIso c.base (N.pullback A.u) (N.pullback A0.u)
                (stackFiniteLocallyFree_trans N c)).inv ≫
                (Scheme.Modules.pullback c.base).map (q.map A hA))) ≫
            ((Scheme.Modules.pullback a0.base).map
                (@conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed A)
                  (ClosedBaseChangeChart.immersion_closed A0) sqc.w) ≫
              @conormalSquareMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A0)
                (ClosedBaseChangeChart.immersion_closed A') comm0)) :=
        congrArg (fun φ => (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫ φ)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((Scheme.Modules.pullback a0.base).map
                (@conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed A)
                  (ClosedBaseChangeChart.immersion_closed A0) sqc.w) ≫
                @conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed A0)
                  (ClosedBaseChangeChart.immersion_closed A') comm0))
              (Functor.map_comp _ _ _).symm))
    _ = (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫
          (Scheme.Modules.pullback a0.base).map (q.map A0 hA0) ≫
          @conormalSquareMap _ _ _ _ _ _ _ _
            (ClosedBaseChangeChart.immersion_closed A0)
            (ClosedBaseChangeChart.immersion_closed A') comm0 :=
        congrArg (fun φ => (dualPullbackIsoOfIso a0.base (N.pullback A0.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a0)).inv ≫ φ)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ @conormalSquareMap _ _ _ _ _ _ _ _
                (ClosedBaseChangeChart.immersion_closed A0)
                (ClosedBaseChangeChart.immersion_closed A') comm0)
              ((Functor.map_comp _ _ _).symm.trans
                (congrArg (Scheme.Modules.pullback a0.base).map hinner))))
end HodgeAtoms.Stack
