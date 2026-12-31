module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_iso
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_composition.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_naturality.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Pulling a cotangent lift back to a test stack and then augmenting computes
the ordinary differential with the module pullback composition comparison. -/
theorem seidelTestSquare {S : Scheme.{0}} (Y M : StackOver S)
    (hY : IsDeligneMumford Y.X) (hM : IsDeligneMumford M.X)
    (f : StackInGroupoids.Hom M.X Y.X)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (f.vcomp Y.toBase) (M.toBase.vcomp (Pseudofunctor.StrongTrans.id _)))
    (K : RelativeDmCotangentPresentation Y.toBase)
    (Ob : RelativePerfectObstructionTheory M.toBase hM
      (schemeStack_isDeligneMumford S).isAlgebraicStack) :
    let hS := schemeStack_isDeligneMumford S
    let A := dmBaseDifferentials hY Y.toBase
    let B := dmBaseDifferentials hM M.toBase
    let L := K.cotangentObject hY hS.isAlgebraicStack
    let D := dmStackDerivedPullback f hY hM
    let δ := (RelativeDmCotangentDescent hY hM hS.isAlgebraicStack hS.isAlgebraicStack
      Y.toBase M.toBase f (Pseudofunctor.StrongTrans.id _) cell K Ob.presentation).val
    ∃ d : (dmModulePullback f hY hM).obj A ⟶ B,
      DmRelativeDifferentialOnSections hS hY hS hM Y.toBase M.toBase f d ∧
      ∀ (v : D.obj L ⟶ DerivedCategory.Q.obj Ob.resolution), v ≫ Ob.morphism = δ →
      ∀ (Z : StackInGroupoids.{0}) (hZ : IsDeligneMumford Z) (p : StackInGroupoids.Hom Z M.X),
      let G := dmStackDerivedPullback p hM hZ
      let q := dmCotangentToDifferentials (X := Y) hY K
      let r := dmCotangentToDifferentials (X := M) hM Ob.presentation
      (dmDerivedPullbackCompIso f p hY hM hZ).hom.app L ≫ G.map v ≫
        G.map (Ob.morphism ≫ r) ≫ dmDegreeZeroPullback p hM hZ B =
      (dmStackDerivedPullback (p.vcomp f) hY hZ).map q ≫
        dmDegreeZeroPullback (p.vcomp f) hY hZ A ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((dmModulePullbackComp p f hZ hM hY).inv.app A ≫ (dmModulePullback p hM hZ).map d) := by
  intro hS A B L D δ
  obtain ⟨d,hd,he⟩ := dmCotangentToDifferentials_square Y M hY hM f
    (Pseudofunctor.StrongTrans.id _) cell K Ob.presentation
  refine ⟨d,hd,?_⟩
  intro v hv Z hZ p G q r
  rw [← Category.assoc (G.map v), ← G.map_comp, ← Category.assoc v, hv, he, G.map_comp, G.map_comp,
    Category.assoc, Category.assoc, dmDegreeZeroPullback_naturality,
    ← dmDegreeZeroPullback_comp]
  have hn := (dmDerivedPullbackCompIso f p hY hM hZ).hom.naturality q
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, ← hn, Category.assoc]

end HodgeAtoms
