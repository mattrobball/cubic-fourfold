module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The affine-comparison clause of `HasCotangentAffineRestrictions` for the
descended object: on an affine scheme étale over the base change of `f` to a
smooth affine chart of the base, the derived pullback of the descended full
cotangent complex is the cotangent complex of `g` formed inside the small
étale ringed topoi, i.e. the full affine relative cotangent complex. -/
@[blueprint "relative_dm_cotangent_chart"]
theorem relativeDmCotangent_affineChart_iso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (V : Scheme.{u}) (B : CommRingCat.{u}) (eV : V ≅ Spec B)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (U : Scheme.{u}) (R : CommRingCat.{u}) (eU : U ≅ Spec R)
    (hU : IsDeligneMumford (schemeStack U))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))]
    (a : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f v))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (g : U ⟶ V)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)))) :
    Nonempty ((dmStackDerivedPullback (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) hX hU).obj
        (RelativeDmCotangentPresentation.cotangentObject hX hS P) ≅
      dmEtaleCotangentComplex (schemeStackMap g) hU
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))) := by
  let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
  obtain ⟨m⟩ := hg
  let e₂ : @Iso ((schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
      (Bicategory.homCategory (schemeStack U).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor)
      (a.vcomp p₂) (schemeStackMap g) := by
    let components (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (a.vcomp p₂).app T ≅ (schemeStackMap g).app T := by
      letI : IsGroupoid ((schemeStack V).toSchPseudofunctor.toOplax.obj T) :=
        (schemeStack V).isGroupoid T.as.unop
      let n := (m.app T).toNatTrans
      exact Cat.Hom.isoMk (NatIso.ofComponents
        (fun z => @asIso _ _ _ _ (n.app z) (IsGroupoid.all_isIso _))
        (fun k => n.naturality k))
    have hcomponents (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (components T).hom = m.app T := by
      ext z
      rfl
    refine Pseudofunctor.StrongTrans.isoMk
      (η := a.vcomp p₂) (θ := schemeStackMap g) components ?_
    intro T W k
    rw [hcomponents, hcomponents]
    exact m.naturality k
  let e := Bicategory.associator (B := SchPseudofunctor.{u}) a p₁ f ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (twoFibreProductComm.{u, u + 1} f v) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) a p₂ v).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₂ v
  obtain ⟨A, ⟨i⟩⟩ := relativeDmCotangent_schemeComparison g hU hV
  obtain ⟨refined, ⟨Q⟩, F, hFFlat, hFEtale⟩ :=
    relativeDmCotangentCommonRefinement P A (a.vcomp p₁) v e
  have hQ := relativeDmCotangentChart_totalBaseChangeIsIso hX hS v hv hU
    hV.isAlgebraicStack a ha g e₂ Q
  have := Q.cotangentMap_isIso_of_totalBaseChangeIsIso hX hU hS hV.isAlgebraicStack hQ
  letI : AlgebraicGeometry.Flat F.baseMap := hFFlat
  have := relativeDmCotangentRefinement_isIso F hFEtale hU hV.isAlgebraicStack
  let j := (dmDerivedPullbackIdentityIso (schemeStack U) hU).app
    (A.cotangentObject hU hV.isAlgebraicStack)
  exact ⟨asIso (Q.cotangentMap hX hU hS hV.isAlgebraicStack) ≪≫
    (asIso (F.cotangentMap hU hU hV.isAlgebraicStack hV.isAlgebraicStack)).symm ≪≫
    j ≪≫ i⟩

end HodgeAtoms.Stack
