module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_conormal_end_square_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.truncation_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- Two conormal ends on the same immersion are identified by an isomorphism
which respects both the derived truncation and every native section. -/
theorem isChartConormalEnd.compare {U P : Scheme.{u}} (i : U ⟶ P)
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I I' : RelativeDmCotangentPresentation (schemeStackMap i))
    (M M' : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (r' : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M') :
    let hP : IsDeligneMumford (schemeStack P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    let ε := etaleZariskiRingedToposMorphism U
    ∀ (closed : (τ.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor D 0).obj M)⟦(1 : ℤ)⟧)
      (closed' : (τ.truncGE (-1)).obj (I'.cotangentObject hU hP.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor D 0).obj M')⟦(1 : ℤ)⟧),
      isChartConormalEnd i I M r closed → isChartConormalEnd i I' M' r' closed' →
      ∃ b : M ≅ M',
        (dmCotangentIdentitySquareIso hU hP.isAlgebraicStack (schemeStackMap i) I I').hom ≫
          conormalTruncationMap closed' =
          conormalTruncationMap closed ≫ (DerivedCategory.singleFunctor D (-1)).map b.hom ∧
        ∀ (W : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op W)),
          ((Sheaf.moduleDirectImage ε).map b.hom).val.app (op (AsSmall.equiv.functor.obj W))
              (r.hom.app (op W) (ULift.up s)) = r'.hom.app (op W) (ULift.up s) := by
  intro hP hU D τ ε closed closed' h h'
  obtain ⟨rP, k, m, c, e, hr, hk, hm, hv, he, hc⟩ :=
    (isChartConormalEnd_iff i I M r closed).mp h
  obtain ⟨rP', k', m', c', e', hr', hk', hm', hv', he', hc'⟩ :=
    (isChartConormalEnd_iff i I' M' r' closed').mp h'
  let b := c.symm ≪≫ c'
  refine ⟨b, ?_, ?_⟩
  · have ht := conormalTruncationMap_of_iso e closed _ c.hom hc
    have ht' := conormalTruncationMap_of_iso e' closed' _ c'.hom hc'
    have hu : conormalTruncationMap e = conormalTruncationMap e' :=
      conormalTruncationMap_unique.{u+1} (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).structureMap he he'
    have hi : (dmCotangentIdentitySquareIso hU hP.isAlgebraicStack (schemeStackMap i) I I').hom ≫
        (schemeCotangentPresentationIso i I').inv = (schemeCotangentPresentationIso i I).inv := by
      apply (cancel_epi (schemeCotangentPresentationIso i I).hom).mp
      have hchange : (schemeCotangentPresentationIso i I).hom ≫
          (dmCotangentIdentitySquareIso hU hP.isAlgebraicStack (schemeStackMap i) I I').hom =
          (schemeCotangentPresentationIso i I').hom :=
        dmCotangentPresentationIso_identitySquareIso hU hP I I'
      rw [← Category.assoc, hchange, Iso.hom_inv_id, Iso.hom_inv_id]
    have hb : c.hom ≫ b.hom = c'.hom := c.hom_inv_id_assoc _
    rw [ht, ht', hu, reassoc_of% hi, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, hb]
  · have h₁ : rP = rP' :=
      isChartEtaleModuleComparison.unique P i.ker.sheaf _ rP rP' (𝟙 _) hr hr'
    have h₂ : k = k' :=
      isChartCotangentKernelComparison.unique i k k' hk hk'
    subst rP' k'
    have h₃ : m = m' :=
      isChartConormalModuleMap.unique i k m m' hm hm'
    subst m'
    have hb : (m ≫ c.hom) ≫ b.hom = m ≫ c'.hom :=
      (Category.assoc _ _ _).trans (congrArg (m ≫ ·) (c.hom_inv_id_assoc _))
    have hs := chartModulePullbackMap_map i (𝟙 i.ker.sheaf)
      (𝟙 ((normalChartEtaleModule P).obj i.ker.sheaf)) b.hom rP rP r r'
      (by intro W x; rw [CategoryTheory.Functor.map_id]; rfl)
      (m ≫ c.hom) (m ≫ c'.hom) hv hv' (by rw [CategoryTheory.Functor.map_id, Category.id_comp, hb])
    rw [CategoryTheory.Functor.map_id] at hs
    exact hs

end HodgeAtoms.Stack
