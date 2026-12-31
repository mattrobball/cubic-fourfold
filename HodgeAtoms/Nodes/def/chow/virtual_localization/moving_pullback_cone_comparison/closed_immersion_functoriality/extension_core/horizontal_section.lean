module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_forms
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_comparison
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.trivial_projective_bundle_hyperplane
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The horizontal conormal identity identifies the second component of the source
section with the target section pulled along the map on special fibres. -/
theorem coneSpecialization_horizontalSection {W : StackInGroupoids.{u}}
    (E N : StackFiniteLocallyFreeModule W)
    {y z : W.toSchPseudofunctor.CoGrothendieck} (a : y ⟶ z)
    {T T' : Scheme.{u}} {i : z.base ⟶ T} {i' : y.base ⟶ T'} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : i' ≫ r = a.base ≫ i)
    (m : (Scheme.IdealSheafData.deformationSpace i'.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i'.ker).hom ≫ AffineSpace.map PUnit.{u+1} r)
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (s' : (Over.mk i'.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i'.ker).left)
    (hs' : IsCanonicalDeformationSpecialFibre i' s')
    (p : (Over.mk i'.normalConeToBase).left ⟶ (Over.mk i.normalConeToBase).left)
    (hp : p ≫ s = s' ≫ m)
    {x : W.toSchPseudofunctor.obj ⟨op (Over.mk i'.normalConeToBase).left⟩}
    (f : (⟨_,x⟩ : W.toSchPseudofunctor.CoGrothendieck) ⟶ y)
    (hf : f.base = i'.normalConeToBase)
    (hpf : p ≫ i.normalConeToBase = f.base ≫ a.base) :
    let F := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E F
    ∀ (q : (N.pullback z).dual.obj ⟶ i.conormal.obj)
      (q' : (L.pullback y).dual.obj ⟶ i'.conormal.obj)
      (_ : (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : E.pullback y ⊞ F.pullback y ⟶ F.pullback y).op).hom ≫ q' =
          (Scheme.Modules.pullback a.base).map q ≫ conormalSquareMap sq)
      (φ : Over.mk f.base ⟶ (MorphismProperty.Over.forget _ _ y.base).obj
        ((totalSpaceScheme y.base).obj (L.pullback y)))
      (_ : φ.left = (normalConeToTotalSpace i' (L.pullback y) q').left),
    (stackFiniteLocallyFree_biprod_snd E F).val.app (op ⟨_,x⟩) (bundleChartSection L f φ) =
      bundleChartSection F (f ≫ a) ((Over.homMk p hpf : Over.mk (f ≫ a).base ⟶ Over.mk i.normalConeToBase) ≫
        normalConeToTotalSpace i (F.pullback z) q) := by
  intro F L q q' hq φ hφ
  let v : (Over.map a.base).obj (Over.mk f.base) ⟶ Over.mk i.normalConeToBase := Over.homMk p hpf
  let v' : Over.mk f.base ⟶ Over.mk i'.normalConeToBase :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans hf.symm)
  have hv := coneSpecialization_towerForms sq m hm s hs s' hs' hf v v' rfl hp
  have he : φ = v' ≫ normalConeToTotalSpace i' (L.pullback y) q' :=
    Over.OverMorphism.ext (hφ.trans (Category.id_comp _).symm)
  rw [he]
  refine (bundleChartSection_conormalSquare (𝟙 W.toSchPseudofunctor) N L
    (stackFiniteLocallyFree_biprod_snd E F) f a sq q q' ?_ v v' hv).trans ?_
  · rw [stackFiniteLocallyFree_pullbackHom_biprod_snd]
    exact hq
  · refine Eq.trans ?_ (bundleChartSection_pullback_eq (𝟙 W.toSchPseudofunctor) N (f ≫ a) _).symm
    have ha : (map (𝟙 W.toSchPseudofunctor)).map f ≫ a = (map (𝟙 W.toSchPseudofunctor)).map (f ≫ a) :=
      (congrArg (· ≫ a) (Pseudofunctor.CoGrothendieck.map_id_map f)).trans
        (Pseudofunctor.CoGrothendieck.map_id_map (f ≫ a)).symm
    exact bundleChartSection_congr N ha _ _ rfl
end HodgeAtoms.Stack
