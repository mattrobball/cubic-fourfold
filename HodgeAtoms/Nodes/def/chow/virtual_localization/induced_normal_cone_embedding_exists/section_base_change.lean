module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.zero_fibre_flat

/-!
# Sections of a bundle from points of the normal cone under flat base change

A point of the normal cone of a closed immersion `i : U ⟶ T` gives, through a linear map from the dual of
a bundle on `U` to the conormal sheaf, a section of the bundle. This section does not change when the
point is lifted to the normal cone of a flat base change of `i`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The map from the normal cone to the deformation space which is a base change of the zero section is a
monomorphism. -/
theorem mono_of_isPullback_zeroSection {C D T : Scheme.{u}} {s : C ⟶ D} {π : C ⟶ T}
    {h : D ⟶ 𝔸(PUnit.{u + 1}; T)}
    (hs : IsPullback s π h (AffineSpace.homOfVector (𝟙 T) fun _ => 0)) : Mono s := by
  have := isClosedImmersion_affineLine_zeroSection T
  exact (MorphismProperty.monomorphisms Scheme.{u}).of_isPullback hs.flip
    (inferInstanceAs (Mono (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T) fun _ => 0)))

/-- Let `i'` be the base change of a closed immersion `i` along a flat map `r`, and let `y` be a point with
values in the scheme of `x` of the deformation space of `i'` which comes from a point `v'` of the normal
cone of `i'` and is mapped to the image of a point `v` of the normal cone of `i`. Then `v'` and `v` give
the same section of a bundle `N` at `x`, for a linear map `q` on `U` and its base change to `U'`. -/
theorem bundleChartSection_normalCone_base_change {X : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule X)
    {x u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u') (g : u' ⟶ u)
    {T T' : Scheme.{u}} {i : u.base ⟶ T} {i' : u'.base ⟶ T'} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g.base r i) (q : (N.pullback u).dual.obj ⟶ i.conormal.obj)
    (m : (Scheme.IdealSheafData.deformationSpace i'.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i'.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (hsp : IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0))
    (s' : (Over.mk i'.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i'.ker).left)
    (hs' : IsCanonicalDeformationSpecialFibre i' s')
    (v : x.base ⟶ (Over.mk i.normalConeToBase).left) (hv : v ≫ i.normalConeToBase = (f ≫ g).base)
    (v' : x.base ⟶ (Over.mk i'.normalConeToBase).left) (hv' : v' ≫ i'.normalConeToBase = f.base)
    (h : (v' ≫ s') ≫ m = v ≫ s) :
    bundleChartSection N (f ≫ g) ((Over.homMk v hv : Over.mk (f ≫ g).base ⟶
        Over.mk i.normalConeToBase) ≫ normalConeToTotalSpace i (N.pullback u) q) =
      bundleChartSection N f ((Over.homMk v' hv' : Over.mk f.base ⟶ Over.mk i'.normalConeToBase) ≫
        normalConeToTotalSpace i' (N.pullback u')
          ((dualPullbackIsoOfIso g.base (N.pullback u) (N.pullback u')
            (stackFiniteLocallyFree_trans N g)).inv ≫
            (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq)) := by
  obtain ⟨p, -, hp⟩ := exists_normalCone_flat_comparison sq
  have hps : p.left ≫ s = s' ≫ m :=
    canonicalSpecialFibre_flat_comparison sq p hp m hm s hs hsp s' hs'
  have hmono : Mono s := mono_of_isPullback_zeroSection hsp
  have hvp : v' ≫ p.left = v := by
    refine (cancel_mono s).1 ((Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) hps).trans ?_))
    exact (Category.assoc _ _ _).symm.trans h
  let C' : Over u'.base := Over.mk i'.normalConeToBase
  let q' := (dualPullbackIsoOfIso g.base (N.pullback u) (N.pullback u')
    (stackFiniteLocallyFree_trans N g)).inv ≫
      (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq
  let w' : Over.mk f.base ⟶ C' := Over.homMk v' hv'
  let w : (Over.map g.base).obj (Over.mk f.base) ⟶ Over.mk i.normalConeToBase := Over.homMk v hv
  have hw : (Over.map g.base).map w' ≫ p = w := Over.OverMorphism.ext hvp
  have hp₀ : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g.base).obj C')
        (p ≫ (MorphismProperty.Over.forget _ _ u.base).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp i'.normalConeToBase g.base).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback i'.normalConeToBase).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C'
            ((MorphismProperty.Over.forget _ _ u'.base).map i'.normalConeToNormalSheafOver) := by
    have h₁ := hp C' (𝟙 C')
    have h₂ : (Over.map g.base).map (𝟙 C') ≫ p = p :=
      (congrArg (· ≫ p) ((Over.map g.base).map_id C')).trans (Category.id_comp p)
    have h₃ : 𝟙 C' ≫ (MorphismProperty.Over.forget _ _ u'.base).map i'.normalConeToNormalSheafOver =
        (MorphismProperty.Over.forget _ _ u'.base).map i'.normalConeToNormalSheafOver :=
      Category.id_comp _
    refine (congrArg (fun k => relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal
      ((Over.map g.base).obj C') (k ≫ (MorphismProperty.Over.forget _ _ u.base).map
        i.normalConeToNormalSheafOver)) h₂.symm).trans (h₁.trans ?_)
    exact congrArg (fun k => (Scheme.Modules.pullbackComp i'.normalConeToBase g.base).inv.app
      i.conormal.obj ≫ (Scheme.Modules.pullback i'.normalConeToBase).map (conormalCartesianMap sq) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C' k) h₃
  have hflat : (Over.map g.base).map (normalConeToTotalSpace i' (N.pullback u') q') ≫
      bundleChartTransition N g = p ≫ normalConeToTotalSpace i (N.pullback u) q :=
    (congrArg (_ ≫ ·) (bundleChartTransition_eq N g)).trans
      (normalConeToTotalSpace_flat_base_change sq p hp₀ (N.pullback u) (N.pullback u')
        (stackFiniteLocallyFree_trans N g) q)
  have key : w ≫ normalConeToTotalSpace i (N.pullback u) q =
      (Over.map g.base).map (w' ≫ normalConeToTotalSpace i' (N.pullback u') q') ≫
        bundleChartTransition N g := by
    calc w ≫ normalConeToTotalSpace i (N.pullback u) q
        = (Over.map g.base).map w' ≫ p ≫ normalConeToTotalSpace i (N.pullback u) q :=
          (congrArg (· ≫ _) hw.symm).trans (Category.assoc _ _ _)
      _ = (Over.map g.base).map w' ≫ (Over.map g.base).map
            (normalConeToTotalSpace i' (N.pullback u') q') ≫ bundleChartTransition N g :=
          congrArg ((Over.map g.base).map w' ≫ ·) hflat.symm
      _ = _ := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ bundleChartTransition N g) ((Over.map g.base).map_comp _ _).symm)
  exact (congrArg (bundleChartSection N (f ≫ g)) key).trans
    (bundleChartSection_transition N f g (w' ≫ normalConeToTotalSpace i' (N.pullback u') q'))

end HodgeAtoms.Stack
