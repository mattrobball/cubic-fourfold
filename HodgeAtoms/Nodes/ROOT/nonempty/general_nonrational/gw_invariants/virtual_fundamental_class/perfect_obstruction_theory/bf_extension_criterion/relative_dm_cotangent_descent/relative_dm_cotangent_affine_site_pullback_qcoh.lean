module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_identification_chart_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_space_model
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "Oₑ[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Restricted cotangent cohomology pulls back to a quasi-coherent module on the
algebraic space of an affine étale chart. The flat comparison identifies each
chart restriction with the image of the scheme model, so descent applies. -/
@[blueprint "relative_dm_cotangent_affine_site_pullback_qcoh"]
theorem relativeDmCotangent_affineSite_pullback_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X]))]
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (C : RelativeDmCotangentAffineChartComparison P hX U) (i : ℤ) :
    letI := C.continuous
    letI := C.adjoint
    SheafOfModules.isQuasicoherent (ringCatSheaf Oₑ[ofAlgSpace U.V])
      ((SheafOfModules.pullback.{u + 1} C.φ).obj
        (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
          (RelativeDmCotangentPresentation.cotangentObject hX hS P)).over U)) := by
  letI := C.continuous
  letI := C.adjoint
  have hU : IsAffineEtaleObject U :=
    (isAffineEtaleObject_iff U).mpr ⟨C.A, C.affine, ⟨C.eA⟩⟩
  refine C.descent _ (fun V j => ?_)
  have hmodel := relativeDmCotangent_modelHomology_isQuasicoherentOnSite_space
    (C.B V j) (C.hV V j) (C.hW V j) (C.cover.t V j) V.property i
  let t := C.cover.t V j
  let R := ringCatSheaf Oₑ[schemeStack (C.cover.W V j)]
  let M := SheafOfModules.{u + 1} R
  letI := derivedSheafLocallySmall R
  letI : HasDerivedCategory.{u + 1} M :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  let v := HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.val.ι) ≫ P.base.map
  let a := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (C.cover.p V j)) ≫ (HodgeAtoms.Stack.ofPresheafHom C.eA.inv.hom ≫ U.v)
  let b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    f v a (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t)) (C.cover.square V j)
  have ht : Nonempty (Pseudofunctor.StrongTrans.Modification
      (b.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t))) :=
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
      f v a (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t)) (C.cover.square V j)).hom.as⟩
  obtain ⟨chart⟩ :=
    relativeDmCotangent_identification_chart_complex P hX hS U hU C V j t ht
  obtain ⟨flat⟩ := C.flat V j i (RelativeDmCotangentPresentation.cotangentObject hX hS P)
  obtain ⟨scheme⟩ := C.scheme V j i
  let H := HomologicalComplexUpToQuasiIso.homologyFunctor M (ComplexShape.up ℤ) i
  have e := flat ≪≫ H.mapIso chart ≪≫ scheme
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e.symm
    ((C.comparison V j).preservesQuasicoherent _ hmodel)

end HodgeAtoms.Stack
