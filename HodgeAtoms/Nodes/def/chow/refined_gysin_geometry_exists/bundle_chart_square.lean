module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.bundle_chart_section_over_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- A commuting square of scheme charts and the pullback identity on sections
determine the chart morphism in a pulled-back bundle. -/
theorem bundleChartMorphism_of_commuting_square
    {X Z : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {hZ : IsDeligneMumford Z}
    {d : ℕ} (s : StackInGroupoids.Hom Z X) (N : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d N)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection Z hZ d (stackFiniteLocallyFree_pullback s N))
    {y : V.total.toSchPseudofunctor.CoGrothendieck}
    {z : W.total.toSchPseudofunctor.CoGrothendieck}
    {u : X.toSchPseudofunctor.CoGrothendieck} {w : Z.toSchPseudofunctor.CoGrothendieck}
    (a : (map V.proj).obj y ⟶ u) (m : (map W.proj).obj z ⟶ w)
    (g : (map s).obj w ⟶ u)
    (b : (map s).obj ((map W.proj).obj z) ⟶ (map V.proj).obj y)
    (hsec : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map b.op
      (V.universal.1 (op y)) = W.universal.1 (op z))
    (hcomm : b ≫ a = (map s).map m ≫ g)
    {C : Over u.base} {C' : Over w.base}
    (v : C ≅ Over.mk a.base) (v' : C' ≅ Over.mk m.base)
    (t : C ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (N.pullback u)))
    (t' : C' ⟶ (MorphismProperty.Over.forget _ _ w.base).obj
      ((totalSpaceScheme w.base).obj (N.pullback ((map s).obj w))))
    (ha : v.hom ≫ bundleChartMorphism V a = t)
    (hsq : b.base ≫ (v.inv ≫ t).left =
      (v'.inv ≫ t').left ≫ (bundleChartTransition N g).left) :
    v'.hom ≫ bundleChartMorphism W m = t' := by
  have transport (l : (map s).obj ((map W.proj).obj z) ⟶ u)
      (hl : l = (map s).map m ≫ g)
      (k : Over.mk l.base ⟶ Over.mk a.base) (hk : k.left = b.base) :
      bundleChartSection N l (k ≫ v.inv ≫ t) =
        bundleChartSection N ((map s).map m) (v'.inv ≫ t') := by
    subst l
    refine Eq.trans ?_ (bundleChartSection_transition N ((map s).map m) g (v'.inv ≫ t'))
    apply congrArg (bundleChartSection N ((map s).map m ≫ g))
    apply Over.OverMorphism.ext
    exact (congrArg (· ≫ (v.inv ≫ t).left) hk).trans hsq
  apply (bundleChartSection_eq_over_iso_iff W m v' t').mpr
  have h := (bundleChartSection_eq_over_iso_iff V a v t).mp ha
  refine hsec.symm.trans ?_
  rw [h, map_bundleChartSection]
  exact (transport (b ≫ a) hcomm (Over.homMk b.base rfl) rfl).trans
    (bundleChartSection_pullback_eq s N m (v'.inv ≫ t')).symm

end HodgeAtoms.Stack
