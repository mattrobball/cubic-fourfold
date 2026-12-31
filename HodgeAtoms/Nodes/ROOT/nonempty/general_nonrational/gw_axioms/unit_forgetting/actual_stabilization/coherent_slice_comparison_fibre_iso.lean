module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibrewise natural isomorphism underlying a vertical total-category comparison:
for each base change `g : R ⟶ S`, the components of `totalComparison` at the fibre
objects assemble into a natural isomorphism from the fibre inclusion followed by
`qLeft` applied at `R` to `qSlice` applied at `Over.mk g` followed by the fibre
inclusion. -/
@[blueprint "coherent_slice_comparison_fibre_iso"]
theorem coherentSliceComparison_fibreIso
    {S : Scheme.{u}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (qSlice : F ⟶ G)
    (qLeft : sliceExtension F ⟶ sliceExtension G)
    (totalComparison :
      Pseudofunctor.CoGrothendieck.map qLeft ⋙ sliceExtensionTotalComparison G ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map qSlice)
    (comparisonOverIdentity : ∀ x,
      (Pseudofunctor.CoGrothendieck.forget G).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base)
        (totalComparison.hom.app x)) :
    ∃ e : ∀ (R : Scheme.{u}) (g : R ⟶ S),
        inclFibre (F := F) R g ⋙ (qLeft.app ⟨op R⟩).toFunctor ≅
          (qSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g,
      ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
        ((e R g).hom.app x).1 = totalComparison.hom.app
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
  have liftTotal : ∀ {a b : Pseudofunctor.CoGrothendieck G} {R : Scheme.{u}}
      {B : Over S}, B.left = R → ∀ φ : a ⟶ b,
      (Pseudofunctor.CoGrothendieck.forget G).IsHomLift (𝟙 B) φ →
      (totalProj G).IsHomLift (𝟙 R) φ := by
    intro a b R B hB φ hφ
    haveI := hφ
    have hfac := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ
    refine IsHomLift.of_fac' (totalProj G) (𝟙 R) φ
      ((congrArg Over.left (IsHomLift.domain_eq
        (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ)).trans hB)
      ((congrArg Over.left (IsHomLift.codomain_eq
        (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ)).trans hB) ?_
    simp only [totalProj, Functor.comp_map, hfac, Functor.map_comp, Functor.map_id,
      eqToHom_map, Over.forget_obj, eqToHom_trans, Category.comp_id,
      Category.id_comp]
  have hLiftHom : ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (totalProj G).IsHomLift (𝟙 R) (totalComparison.hom.app
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))) := by
    intro R g x
    exact liftTotal (B := ((sliceExtensionTotalComparison F).obj
      (⟨R, (inclFibre (F := F) R g).obj x⟩ :
        Pseudofunctor.CoGrothendieck (sliceExtension F))).base) rfl _
      (comparisonOverIdentity _)
  have hLiftInv : ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (totalProj G).IsHomLift (𝟙 R) (totalComparison.inv.app
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))) := by
    intro R g x
    haveI : (Pseudofunctor.CoGrothendieck.forget G).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F))).base)
        (totalComparison.app
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F))).hom :=
      comparisonOverIdentity _
    exact liftTotal (B := ((sliceExtensionTotalComparison F).obj
      (⟨R, (inclFibre (F := F) R g).obj x⟩ :
        Pseudofunctor.CoGrothendieck (sliceExtension F))).base) rfl _
      (IsHomLift.lift_id_inv _ _ (totalComparison.app
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))))
  have hαL : ∀ (R : Scheme.{u}) (g : R ⟶ S)
      {X Y : F.obj ⟨op (Over.mk g)⟩} (u : X ⟶ Y),
      (Pseudofunctor.CoGrothendieck.map qLeft).map
          (⟨𝟙 R, (inclFibre (F := F) R g).map u ≫
            ((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
              ((inclFibre (F := F) R g).obj Y)⟩ :
            (⟨R, (inclFibre (F := F) R g).obj X⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
            ⟨R, (inclFibre (F := F) R g).obj Y⟩) =
          (⟨𝟙 R, (qLeft.app ⟨op R⟩).toFunctor.map ((inclFibre (F := F) R g).map u) ≫
            ((sliceExtension G).mapId ⟨op R⟩).inv.toNatTrans.app
              ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj Y))⟩ :
            (⟨R, (qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj X)⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension G)) ⟶
            ⟨R, (qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj Y)⟩) := by
    intro R g X Y u
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [Pseudofunctor.CoGrothendieck.map_map_fiber]
    simp only [CategoryTheory.op_id, Quiver.Hom.id_toLoc]
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app qLeft ⟨op R⟩
      ((inclFibre (F := F) R g).obj Y)]
    rw [← Category.assoc _ _ _, ← Functor.map_comp ((qLeft.app ⟨op R⟩).toFunctor)
      ((inclFibre (F := F) R g).map u ≫
        ((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
          ((inclFibre (F := F) R g).obj Y))
      (((sliceExtension F).mapId ⟨op R⟩).hom.toNatTrans.app
        ((inclFibre (F := F) R g).obj Y))]
    erw [Category.assoc ((inclFibre (F := F) R g).map u)
      (((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
        ((inclFibre (F := F) R g).obj Y))
      (((sliceExtension F).mapId ⟨op R⟩).hom.toNatTrans.app
        ((inclFibre (F := F) R g).obj Y)),
      Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    exact (Category.comp_id _).symm
  have hαR : ∀ (R : Scheme.{u}) (g : R ⟶ S)
      {X Y : F.obj ⟨op (Over.mk g)⟩} (u : X ⟶ Y),
      (Pseudofunctor.CoGrothendieck.map qSlice).map
          ((sliceExtensionTotalComparison F).map
            (⟨𝟙 R, (inclFibre (F := F) R g).map u ≫
              ((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
                ((inclFibre (F := F) R g).obj Y)⟩ :
              (⟨R, (inclFibre (F := F) R g).obj X⟩ :
                Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
              ⟨R, (inclFibre (F := F) R g).obj Y⟩)) =
          ((inclFibre (F := G) R g).map
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map u)).val := by
    intro R g X Y u
    rw [sliceExtensionTotalComparison_map_vertical]
    show (Pseudofunctor.CoGrothendieck.map qSlice).map
        ((Pseudofunctor.CoGrothendieck.ι F (Over.mk g)).map u) =
      (Pseudofunctor.CoGrothendieck.ι G (Over.mk g)).map
        ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map u)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [Pseudofunctor.CoGrothendieck.map_map_fiber,
      Pseudofunctor.CoGrothendieck.ι_map_fiber,
      Pseudofunctor.CoGrothendieck.ι_map_fiber]
    show (qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map
          (u ≫ (F.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app Y) ≫
        (qSlice.naturality (𝟙 ⟨op (Over.mk g)⟩)).hom.toNatTrans.app Y =
      ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map u ≫
        (G.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app
          ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj Y)) ≫ 𝟙 _
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app qSlice ⟨op (Over.mk g)⟩ Y]
    rw [← Category.assoc _ _ _, ← Functor.map_comp ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor)
      (u ≫ (F.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app Y)
      ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app Y),
      Category.assoc u
      ((F.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app Y)
      ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app Y),
      Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    erw [Category.comp_id u]
  refine ⟨fun R g => ?_, ?_⟩
  · show inclFibre (F := F) R g ⋙ (qLeft.app ⟨op R⟩).toFunctor ≅
      (qSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g
    refine Iso.mk ?_ ?_ ?_ ?_
    · refine NatTrans.mk ?_ ?_
      · intro x
        exact ⟨totalComparison.hom.app
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩
      · intro X Y u
        apply Functor.Fiber.hom_ext
        have hnat := totalComparison.hom.naturality
          (⟨𝟙 R, (inclFibre (F := F) R g).map u ≫
            ((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
              ((inclFibre (F := F) R g).obj Y)⟩ :
            (⟨R, (inclFibre (F := F) R g).obj X⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
            ⟨R, (inclFibre (F := F) R g).obj Y⟩)
        simp only [Functor.comp_map, hαL R g u, hαR R g u] at hnat
        show ((qLeft.app ⟨op R⟩).toFunctor.map
            ((inclFibre (F := F) R g).map u)).val ≫
          totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj Y⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) =
          totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj X⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) ≫
          ((inclFibre (F := G) R g).map
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map u)).val
        rw [← sliceExtensionTotalComparison_map_vertical G
          ((qLeft.app ⟨op R⟩).toFunctor.map ((inclFibre (F := F) R g).map u))]
        exact hnat
    · refine NatTrans.mk ?_ ?_
      · intro x
        exact ⟨totalComparison.inv.app
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftInv R g x⟩
      · intro X Y u
        apply Functor.Fiber.hom_ext
        have hnat := totalComparison.inv.naturality
          (⟨𝟙 R, (inclFibre (F := F) R g).map u ≫
            ((sliceExtension F).mapId ⟨op R⟩).inv.toNatTrans.app
              ((inclFibre (F := F) R g).obj Y)⟩ :
            (⟨R, (inclFibre (F := F) R g).obj X⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
            ⟨R, (inclFibre (F := F) R g).obj Y⟩)
        simp only [Functor.comp_map, hαL R g u, hαR R g u] at hnat
        show ((inclFibre (F := G) R g).map
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.map u)).val ≫
          totalComparison.inv.app (⟨R, (inclFibre (F := F) R g).obj Y⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) =
          totalComparison.inv.app (⟨R, (inclFibre (F := F) R g).obj X⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) ≫
          ((qLeft.app ⟨op R⟩).toFunctor.map
            ((inclFibre (F := F) R g).map u)).val
        rw [← sliceExtensionTotalComparison_map_vertical G
          ((qLeft.app ⟨op R⟩).toFunctor.map ((inclFibre (F := F) R g).map u))]
        exact hnat
    · ext x
      apply Functor.Fiber.hom_ext
      show totalComparison.hom.app _ ≫ totalComparison.inv.app _ = 𝟙 _
      simpa using NatTrans.congr_app totalComparison.hom_inv_id
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))
    · ext x
      apply Functor.Fiber.hom_ext
      show totalComparison.inv.app _ ≫ totalComparison.hom.app _ = 𝟙 _
      simpa using NatTrans.congr_app totalComparison.inv_hom_id
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))

  · intro R g x; rfl
end HodgeAtoms.Stack
