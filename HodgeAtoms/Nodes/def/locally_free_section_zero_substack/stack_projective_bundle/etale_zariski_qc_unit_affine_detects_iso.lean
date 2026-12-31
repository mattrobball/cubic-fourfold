module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallSiteCoherenceOnSiteAgreement

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Affine detection for the unit of the module pullback–direct image adjunction
for `etaleZariskiRingedToposMorphism`: if the sections of the unit component at
a module are bijective over every affine open, the unit component is an
isomorphism. -/
@[blueprint "etale_zariski_qc_unit_affine_detects_iso"]
theorem etaleZariskiQcUnitAffineDetectsIso (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (h : ∀ (U : P.Opens), IsAffine U.toScheme →
      Function.Bijective
        (((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
          (Opposite.op (AsSmall.equiv.functor.obj U)))) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).unit.app M) := by
  apply Stacks.SheafOfModules.isIso_of_bijective_val_app_on _
    (fun Z => IsAffineOpen (AsSmall.equiv.inverse.obj Z))
  · intro W
    obtain ⟨W0⟩ := W
    show Sieve.generate (fun Z _ => IsAffineOpen (AsSmall.equiv.inverse.obj Z)) ∈
      AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P) (AsSmall.up.obj W0)
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    apply (Opens.grothendieckTopology P).superset_covering _
      (Stacks.AlgebraicGeometry.Scheme.sieve_generate_isAffineOpen_mem_grothendieckTopology P W0)
    rintro V f ⟨Y0, h, g, hg, rfl⟩
    exact ⟨AsSmall.up.obj Y0, AsSmall.up.map g, h,
      ⟨AsSmall.up.obj Y0, 𝟙 _, AsSmall.up.map g, hg, Category.id_comp _⟩, rfl⟩
  · intro Z hZ
    obtain ⟨U⟩ := Z
    have hZ' : IsAffine U.toScheme := hZ
    have hb := h U hZ'
    exact hb

end HodgeAtoms.SchemeEtaleZariski
