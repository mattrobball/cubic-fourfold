module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCoefficients

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changePoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changeFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changeStrong

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The map of relative spectra over `h` given by a module map `h^* E ⟶ E'`. -/
set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option quotPrecheck false in
local notation "specOver" h:arg E:arg E':arg f:arg =>
  (show (Over.map h).obj ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E')).X ⟶
      ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E)).X from
    (Over.map h).map (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom) ≫
    relativeSpecSymmetricAlgebraPullbackFst h E)

set_option backward.isDefEq.respectTransparency false in
theorem exists_conormalChangePushforward {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (_hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (w : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (hf : w.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f)
    (hk : w.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app H ≫ k) :
    ∃ g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor,
      Nonempty (conormalQuotientTransitionModel d d' h
        (specMap h H H' k) (specMap h E E' f) g) := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationAction d
  let A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  let A' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let C' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X
  have : Smooth A.hom := (conormalGroup_smooth H hH).1
  have : IsAffineHom A.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  have : IsAffineHom A'.hom := ((relativeSpec V).obj (op ((symmetricAlgebra V).obj H'))).prop
  have e : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom := by
    have b : ((QuasicoherentSheaf.pullback h).map d).hom ≫ w.right.hom =
        w.left.hom ≫ d'.hom := congrArg (fun z => z.hom) w.w.symm
    rw [hk, hf] at b
    have n : ((QuasicoherentSheaf.pullback h).map d).hom ≫
        (QuasicoherentSheaf.pullbackCompιIso h).hom.app H =
        (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ (Scheme.Modules.pullback h).map d.hom :=
      (QuasicoherentSheaf.pullbackCompιIso h).hom.naturality d
    rw [← Category.assoc, n, Category.assoc, Category.assoc] at b
    exact (cancel_epi ((QuasicoherentSheaf.pullbackCompιIso h).hom.app E)).mp b
  obtain ⟨P, ⟨p⟩⟩ := quotientSlice_change_functor h (A := A) (A' := A') (C := C) (C' := C')
    (specOver h H H' k) (specOver h E E' f)
    (fun v w => conormalChange_point_mul h H H' k v w)
    (fun v t => conormalChange_point_smul h E E' f d d' k e v t)
  exact quotientSlice_lift_push p

end CotangentLocal
end HodgeAtoms.Stack
