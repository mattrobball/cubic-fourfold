module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.base_isZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.RelativeFrobenius
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Postcomposition with a formally unramified morphism of bases preserves the ordinary relative
differential sheaf and its derivation on the fixed source. -/
@[blueprint "stack_relative_differential_scheme_etale_base"]
theorem schemeDifferentialPair_etaleBase {V' W' W : Scheme.{u}}
    (q : V' ⟶ W') (j : W' ⟶ W) [FormallyUnramified j] :
    ∃ e : (schemeDifferentialPair (q ≫ j)).1 ≅ (schemeDifferentialPair q).1,
      ∀ (U : V'.Opens) (a : V'.sheaf.obj.obj (op U)),
        e.hom.val.app (op U) ((schemeDifferentialPair (q ≫ j)).2.d a) =
          (schemeDifferentialPair q).2.d a := by
  let e1 : (schemeDifferentialPair (q ≫ j)).1 ≅
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (q ≫ j) :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (q ≫ j))).symm
  let e2 : (schemeDifferentialPair q).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).postcomp
      e1.inv.val = (schemeDifferentialPair (q ≫ j)).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (q ≫ j))
  have hcompat' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).postcomp
      e2.inv.val = (schemeDifferentialPair q).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
  let ψ := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials q j
  have hzero : Limits.IsZero
      ((Scheme.Modules.pullback q).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials j)) :=
    Functor.map_isZero _
      (Stacks.AlgebraicGeometry.Scheme.Hom.isZero_relativeDifferentials_of_formallyUnramified j)
  obtain ⟨hc, hexact⟩ := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_exact q j
  have hMono : Mono ψ :=
    ((ShortComplex.mk _ _ hc).exact_iff_mono (hzero.eq_of_src _ _)).mp hexact
  have hEpi : Epi ψ := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_epi q j
  have hIsoψ : IsIso ψ := @isIso_of_mono_of_epi _ _ inferInstance _ _ ψ hMono hEpi
  haveI : IsIso ψ := hIsoψ
  let eIso : (schemeDifferentialPair (q ≫ j)).1 ≅ (schemeDifferentialPair q).1 :=
    e1 ≪≫ @asIso _ _ _ _ ψ hIsoψ ≪≫ e2.symm
  refine ⟨eIso, ?_⟩
  intro U a
  have h1 : Scheme.Modules.Hom.app e1.hom U ((schemeDifferentialPair (q ≫ j)).2.d a) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a := by
    have hc1 : e1.inv.val.app (op U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a) =
        (schemeDifferentialPair (q ≫ j)).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    have hcomp1 : e1.hom.val.app (op U)
        (e1.inv.val.app (op U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a)) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a := by
      have h := congrArg
        (fun f : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (q ≫ j) ⟶
            Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (q ≫ j) =>
          f.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a))
        e1.inv_hom_id
      exact h
    exact (congrArg (Scheme.Modules.Hom.app e1.hom U) hc1.symm).trans hcomp1
  have h2 : Scheme.Modules.Hom.app ψ U
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (q ≫ j)).d a) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d a :=
    Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_val_app_d q j U a
  have h3 : Scheme.Modules.Hom.app e2.inv U
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d a) =
      (schemeDifferentialPair q).2.d a :=
    PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' a
  have hHom : eIso.hom = e1.hom ≫ ψ ≫ e2.inv := rfl
  have hA : Scheme.Modules.Hom.app eIso.hom U ((schemeDifferentialPair (q ≫ j)).2.d a) =
      Scheme.Modules.Hom.app e2.inv U (Scheme.Modules.Hom.app ψ U
        (Scheme.Modules.Hom.app e1.hom U ((schemeDifferentialPair (q ≫ j)).2.d a))) :=
    (congrArg (· ((schemeDifferentialPair (q ≫ j)).2.d a))
      ((congrArg (Scheme.Modules.Hom.app · U) hHom).trans
        (Scheme.Modules.Hom.comp_app e1.hom (ψ ≫ e2.inv)))).trans
      ((CategoryTheory.comp_apply _ _ _).trans
        ((congrArg (· (Scheme.Modules.Hom.app e1.hom U
            ((schemeDifferentialPair (q ≫ j)).2.d a)))
            (Scheme.Modules.Hom.comp_app ψ e2.inv)).trans
          (CategoryTheory.comp_apply _ _ _)))
  have hB : Scheme.Modules.Hom.app e2.inv U (Scheme.Modules.Hom.app ψ U
        (Scheme.Modules.Hom.app e1.hom U ((schemeDifferentialPair (q ≫ j)).2.d a))) =
      Scheme.Modules.Hom.app e2.inv U ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d a) :=
    (congrArg (fun x => Scheme.Modules.Hom.app e2.inv U
        (Scheme.Modules.Hom.app ψ U x)) h1).trans
      (congrArg (Scheme.Modules.Hom.app e2.inv U) h2)
  exact hA.trans (hB.trans h3)

end HodgeAtoms
