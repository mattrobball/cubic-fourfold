module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import TauCeti.RingTheory.StrictHenselization.Map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.site_module_pullback_stalk_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_geometric_stalk_rings
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.RingTheory.RingHom.Flat

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- If the maps from local rings of a scheme to their strict henselizations are flat, then
the pullback of sheaves of modules along `etaleZariskiRingMap X` preserves monomorphisms: a
morphism of étale sheaves of modules is a monomorphism exactly when its stalk at every
geometric point is injective, and that stalk of the pullback is the base change of the
Zariski stalk along a flat strict henselization map. -/
@[blueprint "etale_zariski_ringmap_pullback_preserves_monomorphisms_of_flat"]
theorem etaleZariskiRingMapPullback_preservesMonomorphisms_of_flat (X : Scheme.{u})
    (hflat : ∀ x : X, RingHom.Flat
        (algebraMap (X.presheaf.stalk x)
          (TauCeti.StrictHenselization.algebra (X.presheaf.stalk x)
            (SeparableClosure (IsLocalRing.ResidueField (X.presheaf.stalk x)))))) :
    (SheafOfModules.pullback (etaleZariskiRingMap X)).PreservesMonomorphisms := by
  constructor
  intro M N f hf
  apply (SheafOfModules.toSheaf _).mono_of_mono_map
  rw [(geometricPoints_conservative (X := schemeStack X)
    |>.jointlyReflectMonomorphisms AddCommGrpCat.{u + 1}).mono_iff]
  rintro ⟨p, ⟨y, ⟨hy⟩⟩⟩
  obtain ⟨x, q, e, i, j, h⟩ := etaleZariski_geometric_stalk_rings X p y hy
  obtain ⟨m, n, g, a, b, hg, hb⟩ :=
    siteModulePullback_stalk_baseChange (etaleZariskiRingMap X) q p e i j h f
  have hg_inj : Function.Injective g := by
    have hs := (q.sheafFiber (A := AddCommGrpCat.{u + 1})).map_mono
      ((SheafOfModules.toSheaf _).map f)
    intro z w hzw
    rw [hg, hg] at hzw
    exact (AddCommGrpCat.mono_iff_injective _).mp hs hzw
  have := RingHom.flat_algebraMap_iff.mp (hflat x)
  rw [AddCommGrpCat.mono_iff_injective]
  intro z w hzw
  apply a.injective
  exact Module.Flat.lTensor_preserves_injective_linearMap g hg_inj
    ((hb z).symm.trans ((congrArg b hzw).trans (hb w)))

end HodgeAtoms.SchemeEtaleZariski
