module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The named construction of `tautologicalLineTrans`, for clients that need its defining
composite without unfolding it across this module. -/
theorem tautologicalLineTrans_def {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)
    {y' y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    tautologicalLineTrans Y hY F_et hF_et f =
      let p := (stackProjectiveBundleProj Y hY F_et hF_et).left
      let a : stackProjTestPoint Y hY F_et hF_et y' ⟶ stackProjTestPoint Y hY F_et hF_et y :=
        (Pseudofunctor.CoGrothendieck.map p).map f
      let E := projectiveBundleTestModule hY F_et hF_et
        (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
      let E' := projectiveBundleTestModule hY F_et hF_et
        (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y'))
      let e_a := stackProjNativeComparison Y.X hY F_et hF_et a
      let eD := dualPullbackIsoOfIso a.base E E' e_a
      let pbMap := @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        eD.hom (IsIso.epi_of_iso eD.hom)
      let s := (stackProjTestSection Y hY F_et hF_et y).1
      let s' := (stackProjTestSection Y hY F_et hF_et y').1
      let hsec := stackProjTestSection_naturality Y hY F_et hF_et f
      let L := (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E))
      (FiniteLocallyFreeSheaf.pullbackComp f.base s).app L ≪≫
        finiteLocallyFreePullbackCongr hsec.symm L ≪≫
        (FiniteLocallyFreeSheaf.pullbackComp s' pbMap).symm.app L ≪≫
        (FiniteLocallyFreeSheaf.pullback s').mapIso
          (schemeTautologicalLineBaseChange a.base (dualQuasicoherent E)
            (dualQuasicoherent E') eD) := by
  rfl

end HodgeAtoms.Stack
