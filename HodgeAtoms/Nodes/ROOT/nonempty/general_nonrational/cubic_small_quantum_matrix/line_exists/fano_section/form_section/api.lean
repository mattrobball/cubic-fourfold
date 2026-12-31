module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

universe u

noncomputable section

/-- The global section of `formSection q V S inc d P hP`, read through
`unitHomEquivTop`, is obtained by first applying the degree-`d` symmetric power
of the transpose of `inc` on global sections to the raw degree-`d` section
defined by `P`, and only then applying `symmetricPowerUnit` for the dual of
`S`. In other words, the transpose `pre inc` moves inside `symmetricPowerUnit`. -/
theorem formSection_unitHomEquivTop {X : Scheme.{u}} {k : Type u} [CommRing k]
    (q : X ⟶ Spec (CommRingCat.of k)) (V : Type u) [AddCommGroup V] [Module k V]
    (S : X.Modules)
    (inc : S ⟶ (Scheme.Modules.pullback q).obj
      (tilde (ModuleCat.of (CommRingCat.of k) V)))
    (d : ℕ) (P : SymmetricAlgebra k (Module.Dual k V))
    (hP : P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V) d) :
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((SheafOfModules.symmetricPower X.sheaf d).obj
          (SheafOfModules.dual (R := X.sheaf) S))
        (formSection q V S inc d P hP) =
      PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d
          (SheafOfModules.dual (R := X.sheaf) S)) (op ⊤)
        (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
          ((PresheafOfModulesOfCommRing.symmetricPower d).map
            ((pre inc).app (𝟙_ X.Modules)).val) (op ⊤)
          ⟨SymmetricAlgebra.mapₛₗ (constantDualSection q V) P,
            TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hP⟩) := by
  have happ :
      PresheafOfModules.Hom.app' (R := X.sheaf.obj)
          (SheafOfModules.symmetricPowerUnit d ((ihom S).obj (𝟙_ X.Modules))) (op ⊤)
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            ((PresheafOfModulesOfCommRing.symmetricPower d).map
              ((pre inc).app (𝟙_ X.Modules)).val) (op ⊤)
            ⟨SymmetricAlgebra.mapₛₗ (constantDualSection q V) P,
              TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hP⟩) =
        ((SheafOfModules.symmetricPower X.sheaf d).map
            ((pre inc).app (𝟙_ X.Modules))).val.app (op ⊤)
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            (SheafOfModules.symmetricPowerUnit d
              ((ihom ((Scheme.Modules.pullback q).obj
                (tilde (ModuleCat.of (CommRingCat.of k) V)))).obj (𝟙_ X.Modules))) (op ⊤)
            ⟨SymmetricAlgebra.mapₛₗ (constantDualSection q V) P,
              TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hP⟩) := by
    have hnat := SheafOfModules.symmetricPowerUnit_naturality (R := X.sheaf) d
      ((pre inc).app (𝟙_ X.Modules))
    have happ0 := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app (op ⊤)) hnat)
      (⟨SymmetricAlgebra.mapₛₗ (constantDualSection q V) P,
        TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hP⟩ :
        (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj)
          (((ihom ((Scheme.Modules.pullback q).obj
            (tilde (ModuleCat.of (CommRingCat.of k) V)))).obj (𝟙_ X.Modules)).val)
            (op ⊤)).symmetricPower d)
    simp only [PresheafOfModules.Hom.app', PresheafOfModules.comp_app] at happ0 ⊢
    exact happ0
  rw [formSection.eq_def]
  dsimp only
  refine (Scheme.Modules.unitHomEquivTop_comp _ _ _).trans ?_
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
  exact happ.symm

end

end HodgeAtoms
