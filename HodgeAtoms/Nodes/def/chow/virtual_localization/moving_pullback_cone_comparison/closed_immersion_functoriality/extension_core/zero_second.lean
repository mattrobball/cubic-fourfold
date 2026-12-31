module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_comparison
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.trivial_projective_bundle_hyperplane
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The horizontal square pins down the second component of the chart
section. Matching the first component then determines the entire section. -/
theorem coneSpecialization_zeroSecond {W : StackInGroupoids.{0}}
    (E N : StackFiniteLocallyFreeModule W)
    {x y : W.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
    {T P : Scheme.{0}} {i : y.base ⟶ T} {a : y.base ⟶ P} {r : P ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion a]
    (sq : a ≫ r = 𝟙 y.base ≫ i) :
    let F := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E F
    ∀ (q : (N.pullback y).dual.obj ⟶ i.conormal.obj)
      (q' : (L.pullback y).dual.obj ⟶ a.conormal.obj)
      (_ : (dualPullbackIsoOfIso (𝟙 y.base) _ _ (stackFiniteLocallyFree_trans N (𝟙 y))).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback y ⊞ F.pullback y ⟶ F.pullback y).op).hom ≫ q' =
          (Scheme.Modules.pullback (𝟙 y.base)).map q ≫ conormalSquareMap sq)
      (c : Over.mk f.base ⟶ Over.mk i.normalConeToBase)
      (c' : (Over.map (𝟙 y.base)).obj (Over.mk f.base) ⟶ Over.mk i.normalConeToBase)
      (_ : c'.left = c.left)
      (d : Over.mk f.base ⟶ Over.mk a.normalConeToBase)
      (_ : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map (𝟙 y.base)).obj (Over.mk f.base))
        (c' ≫ (MorphismProperty.Over.forget _ _ y.base).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp f.base (𝟙 y.base)).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback f.base).map (conormalSquareMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv a.conormal (Over.mk f.base)
            (d ≫ (MorphismProperty.Over.forget _ _ y.base).map a.normalConeToNormalSheafOver))
      (t : L.carrier.val.obj (op x)),
      let s := bundleChartSection L f (d ≫ normalConeToTotalSpace a (L.pullback y) q')
      (stackFiniteLocallyFree_biprod_snd E F).val.app (op x) t =
        bundleChartSection F f (c ≫ normalConeToTotalSpace i (N.pullback y) q) →
      (stackFiniteLocallyFree_biprod_fst E F).val.app (op x) s =
        (stackFiniteLocallyFree_biprod_fst E F).val.app (op x) t → s = t := by
  intro F L q q' hq c c' hc d hv t s ht hf
  have hs : (stackFiniteLocallyFree_biprod_snd E F).val.app (op x) s =
      (stackFiniteLocallyFree_biprod_snd E F).val.app (op x) t := by
    rw [ht]
    refine (bundleChartSection_conormalSquare (𝟙 W.toSchPseudofunctor) N L
      (stackFiniteLocallyFree_biprod_snd E F) f (𝟙 y) sq q q' ?_ c' d hv).trans ?_
    · rw [stackFiniteLocallyFree_pullbackHom_biprod_snd]
      exact hq
    · refine Eq.trans ?_ (bundleChartSection_pullback_eq (𝟙 W.toSchPseudofunctor) N f _).symm
      exact bundleChartSection_congr N (Category.comp_id _) _ _ (congrArg (· ≫ _) hc)
  obtain ⟨j,k,_,_,_,h⟩ := stackFiniteLocallyFree_biprod_splitting E F
  have eq (v : L.carrier.val.obj (op x)) :
      j.val.app (op x) ((stackFiniteLocallyFree_biprod_snd E F).val.app (op x) v) +
      k.val.app (op x) ((stackFiniteLocallyFree_biprod_fst E F).val.app (op x) v) = v :=
    congrArg (fun g => (g.val.app (op x)).hom v) h
  exact (eq s).symm.trans (by rw [hf,hs]; exact eq t)
end HodgeAtoms.Stack
