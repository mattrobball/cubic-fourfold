module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CartesianRestriction
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatFppfCartesianQuasicoherent
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensSite

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- A module on the lifted Zariski site of a scheme whose base-change comparisons
over affine opens are isomorphisms is quasi-coherent. -/
@[blueprint "zariski_lifted_qc_of_cartesian_affine_opens"]
theorem zariskiLiftedQcOfCartesianAffineOpens (P : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (h : ∀ V V' : P.Opens, IsAffineOpen V → IsAffineOpen V' → ∀ hle : V' ≤ V,
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0} M.val
        ((AsSmall.equiv.functor.map (homOfLE hle)).op))) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M := by
  let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let G : AsSmall.{u + 1} (↥P.affineOpens) ⥤ AsSmall.{u + 1} P.Opens :=
    (AsSmall.equiv : (↥P.affineOpens) ≌ AsSmall.{u + 1} (↥P.affineOpens)).symm.functor ⋙
      (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens P) ⋙ e.functor
  haveI : G.Full := by
    show ((AsSmall.equiv : (↥P.affineOpens) ≌
      AsSmall.{u + 1} (↥P.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens P) ⋙ e.functor).Full
    infer_instance
  haveI : G.Faithful := by
    show ((AsSmall.equiv : (↥P.affineOpens) ≌
      AsSmall.{u + 1} (↥P.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens P) ⋙ e.functor).Faithful
    infer_instance
  haveI : G.IsCoverDense (e.inverse.inducedTopology (Opens.grothendieckTopology P)) := by
    refine ⟨fun U => ?_⟩
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine (Opens.grothendieckTopology P).superset_covering ?_
      (Functor.is_cover_of_isCoverDense (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens P)
        (Opens.grothendieckTopology P) (e.inverse.obj U))
    intro Y f hf
    obtain ⟨Z, t, g, hfac⟩ := hf
    rw [Sieve.mem_functorPushforward_inverse, ← hfac, Functor.map_comp, Category.assoc]
    exact (Sieve.coverByImage G U).downward_closed
      (Presieve.in_coverByImage G (Y := AsSmall.equiv.functor.obj Z) _) _
  have hG : ∀ ⦃U V : AsSmall.{u + 1} (↥P.affineOpens)⦄ (f : U ⟶ V),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
        (R := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1.obj) M.val (G.map f).op) := by
    intro U V f
    have hle : ((AsSmall.equiv.symm.functor.obj U : ↥P.affineOpens) : P.Opens) ≤
        ((AsSmall.equiv.symm.functor.obj V : ↥P.affineOpens) : P.Opens) :=
      leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens P).map (AsSmall.equiv.symm.functor.map f))
    have hUV := h _ _
      (AsSmall.equiv.symm.functor.obj V).property
      (AsSmall.equiv.symm.functor.obj U).property hle
    have hmorph : G.map f = e.functor.map (homOfLE hle) := by
      apply e.symm.functor.map_injective
      exact Subsingleton.elim _ _
    rw [hmorph]
    exact hUV
  have hOn : (Stacks.SheafOfModules.IsQuasicoherentOnSite M) :=
    Stacks.SheafOfModules.isQuasicoherentOnSite_of_isIso_restrictionBaseChange_of_isCoverDense
      G (e.inverse.inducedTopology (Opens.grothendieckTopology P))
      (zariskiLiftedCommRingSheaf.{u, u + 1} P).1 M hG
  exact hOn.isQuasicoherent

end HodgeAtoms.SchemeEtaleZariski
