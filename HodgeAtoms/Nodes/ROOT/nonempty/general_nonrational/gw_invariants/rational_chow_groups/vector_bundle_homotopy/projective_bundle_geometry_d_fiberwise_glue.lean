module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory MonoidalCategory MonoidalClosed Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The zero substack of `θ` is the factor locus of `P(F') ⟶ P(F)`. -/
theorem isFactorLocus_zeroSubstack
    {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = ρ - 1)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (hPdm : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let F'_et := stackFiniteLocallyFree_toEtale F'
    let hF'_et := stackFiniteLocallyFree_toEtale_hasRank hY F' (ρ - 1) hF'
    let P := stackProjectiveBundleStack Y hY F_et hF_et
    let p := stackProjectiveBundleProj Y hY F_et hF_et
    let P' := stackProjectiveBundleStack Y hY F'_et hF'_et
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
    let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale taut.line)
    let pL_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback p.left L))
    let homLine := (ihom Ominus1_comm).obj pL_comm
    let tautComp : Ominus1_comm ⟶ pL_comm :=
      toCommP.map (stackFiniteLocallyFree_toEtaleMap
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL))
    let θ : 𝟙_ _ ⟶ homLine := MonoidalClosed.curry' tautComp
    let hHomLF := projectiveBundleGeometryD_homLine_isFiniteLocallyFree hPdm
      taut.line (stackFiniteLocallyFree_pullback p.left L) 1 1 taut.line_rank_eq
      (fun z t => hL ((Pseudofunctor.CoGrothendieck.map p.left).obj z) t)
    let Zθ : ClosedSubstack P.X := locallyFreeSectionZeroSubstack hPdm homLine hHomLF θ
    IsFactorLocus Y hY F hF F' hF' iF hEpi Zθ := by
  intro F_et hF_et F'_et hF'_et P p P' taut toCommP Ominus1_comm pL_comm homLine tautComp θ hHomLF Zθ
  refine (isFactorLocus_iff Y hY F hF F' hF' iF hEpi Zθ).2 fun T x => ?_
  exact stackProjTestSameBaseMap_section_factors_iff Y hY hρ F' F L hF' hF hL iF qL hcomp hexact hEpi hPdm ⟨T.as.unop, x⟩

/-- `P(F') ⟶ P(F)` is a closed immersion and an equivalence onto the zero substack. -/
theorem stackProjectiveBundle_sameBase_lift_and_closedImmersion
    {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = ρ - 1)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (hPdm : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let F'_et := stackFiniteLocallyFree_toEtale F'
    let hF'_et := stackFiniteLocallyFree_toEtale_hasRank hY F' (ρ - 1) hF'
    let P := stackProjectiveBundleStack Y hY F_et hF_et
    let p := stackProjectiveBundleProj Y hY F_et hF_et
    let P' := stackProjectiveBundleStack Y hY F'_et hF'_et
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
    let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale taut.line)
    let pL_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback p.left L))
    let homLine := (ihom Ominus1_comm).obj pL_comm
    let tautComp : Ominus1_comm ⟶ pL_comm :=
      toCommP.map (stackFiniteLocallyFree_toEtaleMap
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL))
    let θ : 𝟙_ _ ⟶ homLine := MonoidalClosed.curry' tautComp
    let hHomLF := projectiveBundleGeometryD_homLine_isFiniteLocallyFree hPdm
      taut.line (stackFiniteLocallyFree_pullback p.left L) 1 1 taut.line_rank_eq
      (fun z t => hL ((Pseudofunctor.CoGrothendieck.map p.left).obj z) t)
    let Zθ : ClosedSubstack P.X := locallyFreeSectionZeroSubstack hPdm homLine hHomLF θ
    let ι := stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi
    IsClosedImmersion ι.left ∧
      ∃ eZ : StackOver.Hom P' (Zθ.toStackOver P),
        StackInGroupoids.Hom.IsFiberwiseEquiv eZ.left ∧
        eZ.left ≫ (Zθ.inclusionOver P).left = ι.left := by
  intro F_et hF_et F'_et hF'_et P p P' taut toCommP Ominus1_comm pL_comm homLine tautComp θ hHomLF Zθ ι
  exact stackProjectiveBundle_sameBase_lift_of_isFactorLocus Y hY F hF F' hF' iF hEpi Zθ
    (isFactorLocus_zeroSubstack Y hY hρ F' F L hF' hF hL iF qL hcomp hexact hEpi hPdm)

/-- Membership in the inverse image of `V` is a condition on the base point. -/
theorem mem_inverseImage_projectiveBundle_iff {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (V : ClosedSubstack Y.X)
    (ZV : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZV : ZV.objects.prop =
      (inverseImage (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left V.objects).prop) (T x) :
    ZV.objects.prop T x ↔ V.objects.prop T x.base := by
  rw [hZV]
  exact Iff.rfl

/-- `P(F|_V)` is equivalent to the inverse image of `V`. -/
theorem stackProjectiveBundle_baseChange_lift_isFiberwiseEquiv
    {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ}
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (V : ClosedSubstack Y.X) (hVdm : IsDeligneMumford V.toStack)
    (ZV : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZV : ZV.objects.prop =
      (inverseImage (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left V.objects).prop) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let P := stackProjectiveBundleStack Y hY F_et hF_et
    let VOver := V.toStackOver Y
    let FV := stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F
    let hFV : ∀ (x : VOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (FV.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t
    let hEpiId : ∀ y : VOver.X.toSchPseudofunctor.CoGrothendieck,
        Epi (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_pullbackHom (𝟙 FV.carrier) y).op).hom := fun y => epi_dual_pullbackHom_id _ y
    let uP := stackProjectiveBundle_baseChangeMapOfDualEpi VOver Y hVdm hY (V.inclusionOver Y)
      F hF FV hFV (𝟙 FV.carrier) hEpiId
    ∃ jV : StackOver.Hom (stackProjectiveBundleStack VOver hVdm (stackFiniteLocallyFree_toEtale FV)
        (stackFiniteLocallyFree_toEtale_hasRank hVdm FV ρ hFV)) (ZV.toStackOver P),
      StackInGroupoids.Hom.IsFiberwiseEquiv jV.left ∧
      jV.left ≫ (ZV.inclusionOver P).left = uP.left := by
  exact stackProjectiveBundle_baseChange_lift_of_iff Y hY F hF V hVdm ZV
    (mem_inverseImage_projectiveBundle_iff Y hY F hF V ZV hZV)

end HodgeAtoms.Stack
