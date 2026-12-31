module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g h : RingedToposMorphism R S}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [(modulePullback R S f).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R S g).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R S h).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R S h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]

/-- The selected total derived two-morphism comparison sends vertical composites of
invertible ring-compatible 2-morphisms to the composite of the comparisons. -/
theorem totalPullbackTwoMorphismComparison_trans
    (a : RingedToposMorphism.Iso f g) (b : RingedToposMorphism.Iso g h) :
    totalPullbackTwoMorphismComparison (RingedToposMorphism.Iso.trans a b) =
      totalPullbackTwoMorphismComparison a ≪≫ totalPullbackTwoMorphismComparison b := by
  classical
  let c := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) c
  let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let μa := modulePullbackTwoIso a
  let μb := modulePullbackTwoIso b
  -- The module-level two-morphism comparison sends vertical composites to composites.
  have hmod : modulePullbackTwoIso (RingedToposMorphism.Iso.trans a b) = μa ≪≫ μb :=
    modulePullback_coherence.2.1 a b
  -- The chosen comparisons are compatible with the counits (their characterizing property).
  have Pa : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (totalPullbackTwoMorphismComparison a).hom.app
          (DerivedCategory.Qh.obj (qR.obj X)) ≫
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S g).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
            DerivedCategory.Qh WR).app (qR.obj X) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh WR).app (qR.obj X) ≫
        DerivedCategory.Qh.map (qS.map
          ((NatIso.mapHomologicalComplex μa c).hom.app X)) :=
    fun X => by
      rw [totalPullbackTwoMorphismComparison_eq]
      exact (totalPullbackTwoMorphismComparison_existsUnique a).choose_spec.1 X
  have Pb : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (totalPullbackTwoMorphismComparison b).hom.app
          (DerivedCategory.Qh.obj (qR.obj X)) ≫
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S h).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
            DerivedCategory.Qh WR).app (qR.obj X) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R S g).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh WR).app (qR.obj X) ≫
        DerivedCategory.Qh.map (qS.map
          ((NatIso.mapHomologicalComplex μb c).hom.app X)) :=
    fun X => by
      rw [totalPullbackTwoMorphismComparison_eq]
      exact (totalPullbackTwoMorphismComparison_existsUnique b).choose_spec.1 X
  -- The composite comparison satisfies the characterizing property of the composite 2-cell.
  have hcomp : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (totalPullbackTwoMorphismComparison a ≪≫
          totalPullbackTwoMorphismComparison b).hom.app
          (DerivedCategory.Qh.obj (qR.obj X)) ≫
        (Functor.totalLeftDerivedCounit
            ((modulePullback R S h).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
            DerivedCategory.Qh WR).app (qR.obj X) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R S f).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh WR).app (qR.obj X) ≫
        DerivedCategory.Qh.map (qS.map
          ((NatIso.mapHomologicalComplex
            (modulePullbackTwoIso (RingedToposMorphism.Iso.trans a b)) c).hom.app X)) := by
    intro X
    rw [hmod]
    have hstep : (NatIso.mapHomologicalComplex (μa ≪≫ μb) c).hom.app X =
        (NatIso.mapHomologicalComplex μa c).hom.app X ≫
          (NatIso.mapHomologicalComplex μb c).hom.app X := by
      simp [NatIso.mapHomologicalComplex]
    rw [hstep]
    dsimp only [Iso.trans_hom, NatTrans.comp_app]
    rw [Category.assoc, Pb X, ← Category.assoc, Pa X, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
  rw [totalPullbackTwoMorphismComparison_eq]
  exact ((totalPullbackTwoMorphismComparison_existsUnique
    (RingedToposMorphism.Iso.trans a b)).choose_spec.2 _ hcomp).symm

end CategoryTheory.Sheaf
