module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.test_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A single test on the derived obstruction complex induces a single functional
on ordinary differentials compatible with every lifted evaluation. -/
theorem seidelTestFunctional {S : Scheme.{0}} (Y M : StackOver S)
    (hY : IsDeligneMumford Y.X) (hM : IsDeligneMumford M.X)
    (K : RelativeDmCotangentPresentation Y.toBase)
    (Ob : RelativePerfectObstructionTheory M.toBase hM
      (schemeStack_isDeligneMumford S).isAlgebraicStack)
    (Z : StackInGroupoids.{0}) (hZ : IsDeligneMumford Z) (p : StackInGroupoids.Hom Z M.X)
    (N : DifferentialStackModules Z)
    (x : (dmStackDerivedPullback p hM hZ).obj (DerivedCategory.Q.obj Ob.resolution) ⟶
      dmDegreeZero N) :
    let A := dmBaseDifferentials hY Y.toBase
    let B := dmBaseDifferentials hM M.toBase
    let L := K.cotangentObject hY (schemeStack_isDeligneMumford S).isAlgebraicStack
    let G := dmStackDerivedPullback p hM hZ
    let q := dmCotangentToDifferentials (X := Y) hY K
    let r := dmCotangentToDifferentials (X := M) hM Ob.presentation
    let J := DerivedCategory.singleFunctor (DifferentialStackModules Z) 0
    ∃ ψ : (dmModulePullback p hM hZ).obj B ⟶ N,
    ∀ (i : StackInGroupoids.Hom Z Y.X)
      (a : (dmStackDerivedPullback i hY hZ).obj L ⟶ G.obj (DerivedCategory.Q.obj Ob.resolution))
      (d : (dmModulePullback i hY hZ).obj A ⟶ (dmModulePullback p hM hZ).obj B)
      (φ : (dmModulePullback i hY hZ).obj A ⟶ N),
      let u := (dmStackDerivedPullback i hY hZ).map q ≫ dmDegreeZeroPullback i hY hZ A
      a ≫ G.map (Ob.morphism ≫ r) ≫ dmDegreeZeroPullback p hM hZ B = u ≫ J.map d →
      a ≫ x = u ≫ J.map φ → d ≫ ψ = φ := by
  intro A B L G q r J
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) 0
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules Z) 0
  let b := G.map (Ob.morphism ≫ r) ≫ dmDegreeZeroPullback p hM hZ B
  have hb : IsIso (H.map b) := bigJFixed_restricted_iso M hM hZ p Ob
  refine ⟨e.inv.app _ ≫ inv (H.map b) ≫ H.map x ≫ e.hom.app _, ?_⟩
  intro i a d φ u ha hx
  have hu : IsIso (H.map u) := by
    have hq := isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := Y) hY K
    have hp := isIso_homologyFunctor_zero_dmStackDerivedPullback_map i hY hZ
      (relativeDmCotangent_isLE K hY (schemeStack_isDeligneMumford S).isAlgebraicStack)
      (by infer_instance) q hq
    have hj := isIso_homologyFunctor_zero_dmDegreeZeroPullback i hY hZ A
    dsimp only [u]
    rw [Functor.map_comp]
    infer_instance
  change a ≫ b = _ at ha
  have hd : d ≫ e.inv.app _ = e.inv.app _ ≫ H.map (J.map d) := e.inv.naturality d
  have hf : H.map (J.map φ) ≫ e.hom.app _ = e.hom.app _ ≫ φ := e.hom.naturality φ
  rw [← Category.assoc d, hd, Category.assoc]
  apply (e.app _).inv_comp_eq.mpr
  apply (cancel_epi (H.map u)).mp
  rw [← Category.assoc, ← H.map_comp, ← ha, H.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Category.assoc, ← H.map_comp, hx, H.map_comp, Category.assoc, hf]
  rfl
end HodgeAtoms
