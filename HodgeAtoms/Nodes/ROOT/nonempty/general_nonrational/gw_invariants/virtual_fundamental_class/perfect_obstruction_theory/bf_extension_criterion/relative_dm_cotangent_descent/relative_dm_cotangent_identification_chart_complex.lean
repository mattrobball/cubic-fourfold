module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Oₑ[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "DMₛ[" W "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
local notation "schMap" => HodgeAtoms.Stack.ofPresheafHom

/-- On each affine chart of a comparison package, the derived pullback of the
descended cotangent complex along the specified lift agrees with the small-étale
cotangent complex of the chart map `t`. -/
@[blueprint "relative_dm_cotangent_identification_chart_complex"]
theorem relativeDmCotangent_identification_chart_complex
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X]))]
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U)
    (C : RelativeDmCotangentAffineChartComparison P hX U)
    (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : C.cover.I V)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[schemeStack (C.cover.W V j)]))]
    (t : C.cover.W V j ⟶ V.val.toScheme)
    (ht : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          f (schMap (yoneda.map V.val.ι) ≫ P.base.map)
          (schMap (yoneda.map (C.cover.p V j)) ≫ (schMap C.eA.inv.hom ≫ U.v))
          (schMap (yoneda.map (C.cover.t V j))) (C.cover.square V j)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (schMap (yoneda.map V.val.ι) ≫ P.base.map)))
      (schMap (yoneda.map t)))) :
    Nonempty ((dmStackDerivedPullback (X' := schemeStack (C.cover.W V j))
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          f (schMap (yoneda.map V.val.ι) ≫ P.base.map)
          (schMap (yoneda.map (C.cover.p V j)) ≫ (schMap C.eA.inv.hom ≫ U.v))
          (schMap (yoneda.map (C.cover.t V j))) (C.cover.square V j) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (schMap (yoneda.map V.val.ι) ≫ P.base.map))
      hX DMₛ[C.cover.W V j]).obj
        (RelativeDmCotangentPresentation.cotangentObject hX hS P) ≅
      dmEtaleCotangentComplex (schemeStackMap t) DMₛ[C.cover.W V j]
        DMₛ[V.val.toScheme]) := by
  -- Route: same as relativeDmCotangent_affineChart_iso (schemeComparison +
  -- commonRefinement + totalBaseChangeIsIso + cotangentMap_isIso + refinement_isIso).
  let W := C.cover.W V j
  -- Use scheme-stack DM (not ofAlgSpace DM) so cotangentObject / derived
  -- pullback identity line up with schemeStack W; transport at the end via
  -- ofAlgSpace_ofScheme_eq_schemeStack.
  let hW := schemeStack_isDeligneMumford W
  let hV := schemeStack_isDeligneMumford V.val.toScheme
  let v : StackInGroupoids.Hom (schemeStack V.val.toScheme) S :=
    schMap (yoneda.map V.val.ι) ≫ P.base.map
  let hv := C.cover.smoothBase V
  let a : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack f v) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      f v
      (schMap (yoneda.map (C.cover.p V j)) ≫ (schMap C.eA.inv.hom ≫ U.v))
      (schMap (yoneda.map (C.cover.t V j))) (C.cover.square V j)
  let ha := C.cover.etaleX V j
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
  obtain ⟨m⟩ := ht
  let e₂ : @Iso ((schemeStack W).toSchPseudofunctor ⟶ (schemeStack V.val.toScheme).toSchPseudofunctor)
      (Bicategory.homCategory (schemeStack W).toSchPseudofunctor
        (schemeStack V.val.toScheme).toSchPseudofunctor)
      (a.vcomp p₂) (schemeStackMap t) := by
    let components (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (a.vcomp p₂).app T ≅ (schemeStackMap t).app T := by
      letI : IsGroupoid ((schemeStack V.val.toScheme).toSchPseudofunctor.toOplax.obj T) :=
        (schemeStack V.val.toScheme).isGroupoid T.as.unop
      let n := (m.app T).toNatTrans
      exact Cat.Hom.isoMk (NatIso.ofComponents
        (fun z => @asIso _ _ _ _ (n.app z) (IsGroupoid.all_isIso _))
        (fun k => n.naturality k))
    have hcomponents (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (components T).hom = m.app T := by
      ext z
      rfl
    refine Pseudofunctor.StrongTrans.isoMk
      (η := a.vcomp p₂) (θ := schemeStackMap t) components ?_
    intro T S' k
    rw [hcomponents, hcomponents]
    exact m.naturality k
  let e := Bicategory.associator (B := SchPseudofunctor.{u}) a p₁ f ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (twoFibreProductComm.{u, u + 1} f v) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) a p₂ v).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₂ v
  obtain ⟨A, ⟨i⟩⟩ := relativeDmCotangent_schemeComparison t hW hV
  obtain ⟨refined, ⟨Q⟩, F, hFFlat, hFEtale⟩ :=
    relativeDmCotangentCommonRefinement P A (a.vcomp p₁) v e
  have hQ := relativeDmCotangentChart_totalBaseChangeIsIso hX hS v hv hW
    hV.isAlgebraicStack a ha t e₂ Q
  have := Q.cotangentMap_isIso_of_totalBaseChangeIsIso hX hW hS hV.isAlgebraicStack hQ
  let : AlgebraicGeometry.Flat F.baseMap := hFFlat
  have := relativeDmCotangentRefinement_isIso F hFEtale hW hV.isAlgebraicStack
  let jIso := (dmDerivedPullbackIdentityIso (schemeStack W) hW).app
    (A.cotangentObject hW hV.isAlgebraicStack)
  -- Goal DM is `DMₛ` (ofAlgSpace); proof DM is `schemeStack_isDeligneMumford`.
  let _ := hU
  refine ⟨?_⟩
  convert (asIso (Q.cotangentMap hX hW hS hV.isAlgebraicStack) ≪≫
    (asIso (F.cotangentMap hW hW hV.isAlgebraicStack hV.isAlgebraicStack)).symm ≪≫
    jIso ≪≫ i)
  all_goals
    try simp [a, p₁, v]
    try congr 1
    try exact Subsingleton.elim _ _
    try rfl

end HodgeAtoms.Stack
