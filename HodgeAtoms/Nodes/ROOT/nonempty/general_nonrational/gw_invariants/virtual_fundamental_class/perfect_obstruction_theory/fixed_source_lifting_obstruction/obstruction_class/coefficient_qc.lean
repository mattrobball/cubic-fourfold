module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.smooth_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_finite_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fibre_products
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback

public noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The fixed-source coefficient sheaf is quasi-coherent. -/
@[blueprint "fixed_source_coefficient_sheaf_quasi_coherent"]
theorem coefficientSheaf_isQuasicoherent {S Y T : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (b : T ⟶ S) (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX) :
    SheafOfModules.isQuasicoherent ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
      (coefficientSheaf q b J hJ X bX π hπ f hf) := by
  let site := (ofAlgSpace X).toSchPseudofunctor
  let O : Sheaf (schemeObjectSite site) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf site,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let hΩ := HodgeAtoms.schemeDifferentialPair_isQuasicoherent q
  let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf O) := quasiCoherentPullback X Y f Ω hΩ
  let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf O) := quasiCoherentPullback X T π J hJ
  have hM := quasiCoherentPullback_isFiniteLocallyFree X f Ω hΩ
    (schemeDifferentialPair_isFiniteLocallyFree q)
  have : M.IsLocallyFree := hM.1
  have : M.IsFinitePresentation := hM.2
  have : N.IsQuasicoherent := quasiCoherentPullback_isQuasicoherent X T π J hJ
  have := schemeObjectSite_hasPullbacks X
  exact SheafOfModules.isQuasicoherent_ihom_of_isLocallyFree (R := O) M N

end HodgeAtoms.Stack
