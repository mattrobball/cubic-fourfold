module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.regular_chart
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_restrict_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.affine_vertex

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

universe u

/-- The bundle point represented by a test arrow into a conormal chart lies on the
zero section if it specializes from a family over the centre with regular parameter. -/
theorem bundle_iso_zero_of_saturated_chart {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    [IsAffine u.base] {T : Scheme.{u}} [IsAffine T]
    (i : u.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (φ : (E.pullback u).dual.obj ⟶ i.conormal.obj)
    (y : V.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩)
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj
      ⟨(Over.mk i.normalConeToBase).left, y⟩ ⟶ u)
    (ha : a.base = i.normalConeToBase)
    (he : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
      ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom ≫ bundleChartMorphism V a =
      normalConeToTotalSpace i (E.pullback u) φ)
    {Q : Scheme.{u}} [IsAffine Q] (z : V.total.toSchPseudofunctor.obj ⟨op Q⟩)
    (f : (⟨Q, z⟩ : V.total.toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨(Over.mk i.normalConeToBase).left, y⟩)
    (hchart : let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
      let J := i.ker.ideal ⟨W.1, W.2⟩
      ∃ (P : Scheme.{u}) (g : P ⟶ Spec (CommRingCat.of (extendedReesAlgebra J)))
        (r : Q ⟶ P),
        f.base ≫ s = (r ≫ g) ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f W ∧
        (∀ x ∈ J, g.appTop ((Scheme.ΓSpecIso _).inv
          (algebraMap Γ(T, W.1) (extendedReesAlgebra J) x)) = 0) ∧
        g.appTop ((Scheme.ΓSpecIso _).inv (extendedReesAlgebra.param J)) ∈
          nonZeroDivisors Γ(P, ⊤)) :
    Nonempty (z ≅ (V.zero.app ⟨op Q⟩).toFunctor.obj
      ((V.proj.app ⟨op Q⟩).toFunctor.obj z)) := by
  let c : Over.mk (f.base ≫ a.base) ⟶ Over.mk i.normalConeToBase :=
    Over.homMk f.base (congrArg (f.base ≫ ·) ha.symm)
  apply bundle_iso_zero_of_chart_restriction V a z f
  obtain ⟨P, g, r, hd, hj, ht⟩ := hchart
  let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
  let J := i.ker.ideal ⟨W.1, W.2⟩
  let π := (Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i.ker)).cover.f W
  have hπ : IsIso π := (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
    (gradedStructureMap_coequifibered i.ker) W).isIso_snd_of_isIso
      ⟨⟨T.topIso.inv, Scheme.ι_toIso_inv T, Scheme.toIso_inv_ι T⟩⟩
  obtain ⟨⟨ρ, -, hρ⟩⟩ := hπ
  let q := f.base ≫ HodgeAtoms.normalConeAmbientComparison i
  have : IsAffine (Over.mk (f.base ≫ a.base)).left := inferInstanceAs (IsAffine Q)
  have h := normalConeToTotalSpace_zero_of_saturation i s hs (Over.mk (f.base ≫ a.base))
    c (E.pullback u) φ ⟨q ≫ ρ, r ≫ g, J,
      (show q = (q ≫ ρ) ≫ π by rw [Category.assoc, hρ, Category.comp_id]), hd, le_rfl,
      saturation_zero_of_regular_chart J J g hj ht r⟩
  erw [← he, ← Category.assoc c] at h
  have hc : c ≫ (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
      ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom =
      Over.homMk f.base rfl :=
    Over.OverMorphism.ext (Category.comp_id f.base)
  rw [hc] at h
  exact h

end HodgeAtoms.Stack
