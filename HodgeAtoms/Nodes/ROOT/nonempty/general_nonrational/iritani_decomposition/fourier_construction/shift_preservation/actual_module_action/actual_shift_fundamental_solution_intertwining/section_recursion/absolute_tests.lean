module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.test_functional
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

theorem seidelAbsoluteTests {S : Scheme.{0}} (Y M : StackOver S)
    (hY : IsDeligneMumford Y.X) (hM : IsDeligneMumford M.X)
    (K : RelativeDmCotangentPresentation Y.toBase)
    (Ob : RelativePerfectObstructionTheory M.toBase hM
      (schemeStack_isDeligneMumford S).isAlgebraicStack)
    {E : DerivedCategory (DifferentialStackModules M.X)}
    (a : DerivedCategory.Q.obj Ob.resolution ⟶ E)
    {ι : Type} (f : ι → StackInGroupoids.Hom M.X Y.X)
    (cell : ∀ m, @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((f m).vcomp Y.toBase) (M.toBase.vcomp (Pseudofunctor.StrongTrans.id _))) :
    let hS := schemeStack_isDeligneMumford S
    let A := dmBaseDifferentials hY Y.toBase
    let B := dmBaseDifferentials hM M.toBase
    let L := K.cotangentObject hY hS.isAlgebraicStack
    let q := dmCotangentToDifferentials (X := Y) hY K
    ∀ b : ∀ m, (dmStackDerivedPullback (f m) hY hM).obj L ⟶ E,
    (∀ m, ∃ v : (dmStackDerivedPullback (f m) hY hM).obj L ⟶ DerivedCategory.Q.obj Ob.resolution,
      v ≫ Ob.morphism = (RelativeDmCotangentDescent hY hM hS.isAlgebraicStack hS.isAlgebraicStack
        Y.toBase M.toBase (f m) (Pseudofunctor.StrongTrans.id _) (cell m) K Ob.presentation).val ∧
      v ≫ a = b m) →
    ∃ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM Y.toBase M.toBase (f m) (df m)) ∧
      ∀ (Z : StackInGroupoids.{0}) (hZ : IsDeligneMumford Z) (p : StackInGroupoids.Hom Z M.X)
        (N : DifferentialStackModules Z)
        (x : (dmStackDerivedPullback p hM hZ).obj E ⟶ dmDegreeZero N),
      ∃ ψ : (dmModulePullback p hM hZ).obj B ⟶ N,
        ∀ m (φ : (dmModulePullback (p.vcomp (f m)) hY hZ).obj A ⟶ N),
          (dmDerivedPullbackCompIso (f m) p hY hM hZ).hom.app L ≫
            (dmStackDerivedPullback p hM hZ).map (b m) ≫ x =
            (dmStackDerivedPullback (p.vcomp (f m)) hY hZ).map q ≫
              dmDegreeZeroPullback (p.vcomp (f m)) hY hZ A ≫
              (DerivedCategory.singleFunctor _ 0).map φ →
          (dmModulePullbackComp p (f m) hZ hM hY).inv.app A ≫
            (dmModulePullback p hM hZ).map (df m) ≫ ψ = φ := by
  intro hS A B L q b lift
  choose df hd hs using fun m => seidelTestSquare Y M hY hM (f m) (cell m) K Ob
  refine ⟨df,hd,?_⟩
  intro Z hZ p N x
  let G := dmStackDerivedPullback p hM hZ
  obtain ⟨ψ,hψ⟩ := seidelTestFunctional Y M hY hM K Ob Z hZ p N (G.map a ≫ x)
  refine ⟨ψ,?_⟩
  intro m φ hφ
  obtain ⟨v,hv,ha⟩ := lift m
  rw [← Category.assoc]
  apply hψ (p.vcomp (f m)) ((dmDerivedPullbackCompIso (f m) p hY hM hZ).hom.app L ≫ G.map v)
  · rw [Category.assoc, Category.assoc]
    exact hs m v hv Z hZ p
  · rw [Category.assoc, ← Category.assoc (G.map v), ← G.map_comp, ha, Category.assoc]
    exact hφ
end HodgeAtoms
