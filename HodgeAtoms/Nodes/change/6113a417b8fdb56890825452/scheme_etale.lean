module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms

/-- In a commuting square with étale horizontal maps, the module pullback of the
ordinary relative differentials is identified with the ordinary relative differentials
of the new vertical map. The adjoint of this identification carries the differential
of a section on every open to the differential of its pullback.

The factorization into source and base comparisons is adapted from AxiomMath/Stacks,
`StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Etale.lean`, Apache-2.0. -/
@[blueprint "stack_relative_differential_scheme_etale"]
theorem schemeDifferentialPair_etaleComparison {V W V' W' : Scheme.{u}}
    (p : V ⟶ W) (q : V' ⟶ W') (i : V' ⟶ V) (j : W' ⟶ W)
    [Etale i] [Etale j] (comm : i ≫ p = q ≫ j) :
    ∃! e : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ≅
        (schemeDifferentialPair q).1,
      ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ e.hom).app U)
            ((schemeDifferentialPair p).2.d a) =
          (schemeDifferentialPair q).2.d (i.c.app (op U) a) := by
  let e : (schemeDifferentialPair p).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)).symm
  let e' : (schemeDifferentialPair q).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).postcomp e.inv.val =
      (schemeDifferentialPair p).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)
  have hcompat' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).postcomp
      e'.inv.val = (schemeDifferentialPair q).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
  let c := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap i p q j comm
  haveI : IsIso c := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_etale i p q j comm
  let eIso : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ≅
      (schemeDifferentialPair q).1 :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ asIso c ≪≫ e'.symm
  have hcomp (U : V.Opens) (a : V.sheaf.obj.obj (op U)) :
      (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ eIso.hom).app U)
          ((schemeDifferentialPair p).2.d a) =
        (schemeDifferentialPair q).2.d (i.c.app (op U) a) := by
    have h1 : Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a := by
      have hc : e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
          (schemeDifferentialPair p).2.d a :=
        PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
      have hcomp1 : e.hom.val.app (op U)
          (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a)) =
          (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a := by
        have h := congrArg
          (fun f : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p ⟶
              Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p =>
            f.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a))
          e.inv_hom_id
        exact h
      exact (congrArg (Scheme.Modules.Hom.app e.hom U) hc.symm).trans hcomp1
    have h3 : Scheme.Modules.Hom.app e'.inv (i ⁻¹ᵁ U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d (i.c.app (op U) a)) =
        (schemeDifferentialPair q).2.d (i.c.app (op U) a) :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' (i.c.app (op U) a)
    have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q) c).app U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d (i.c.app (op U) a) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d (f := i) (p := p) (p' := q) j comm U a
    have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ eIso.hom =
        e.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c ≫
          (Scheme.Modules.pushforward i).map e'.inv) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_left _ _)
        (congrArg (e.hom ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_right _ _))
    have hA : (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          eIso.hom).app U) ((schemeDifferentialPair p).2.d a) =
        ((Scheme.Modules.pushforward i).map e'.inv).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U
            (Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a))) := by
      rw [hhomEq]
      rfl
    have hB : ((Scheme.Modules.pushforward i).map e'.inv).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U
            (Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a))) =
        Scheme.Modules.Hom.app e'.inv (i ⁻¹ᵁ U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d (i.c.app (op U) a)) :=
      (congrArg (fun x => ((Scheme.Modules.pushforward i).map e'.inv).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U x)) h1).trans
        ((congrArg (((Scheme.Modules.pushforward i).map e'.inv).app U) h2).trans
          (congrArg (· ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).d
              (i.c.app (op U) a)))
            (Scheme.Modules.pushforward_map_app i e'.inv U)))
    exact hA.trans (hB.trans h3)
  refine ⟨eIso, hcomp, ?_⟩
  intro f hf
  apply Iso.ext
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
    W.sheaf V.sheaf).symm ⟨p.c⟩
  apply (sheafDifferentialPair_universal α _).1
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext U
  apply AddMonoidHom.ext
  intro a
  exact (hf U.unop a).trans (hcomp U.unop a).symm

end HodgeAtoms
