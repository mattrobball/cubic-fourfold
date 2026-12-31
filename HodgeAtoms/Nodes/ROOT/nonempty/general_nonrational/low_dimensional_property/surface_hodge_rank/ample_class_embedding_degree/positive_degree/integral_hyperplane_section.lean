module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.standard_projective_bertini_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.zero_scheme_eq_zero_ideal_sheaf
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- A general hyperplane cuts an integral Cartier curve in an embedded smooth complex surface. -/
@[blueprint "surface_integral_hyperplane_section"]
theorem surfaceIntegralHyperplaneSection
    (S : SmoothProjectiveComplexVariety) (hd : TopologicalSpace.dim S.scheme = 2)
    (N : ℕ) (i : S.over ⟶ (standardProjectiveO1 N).1) (hi : IsClosedImmersion i.left) :
    ∃ (I : S.scheme.IdealSheafData) (hI : I.IsEffectiveCartier),
      AlgebraicGeometry.IsIntegral I.subscheme ∧ topologicalKrullDim I.subscheme = 1 ∧
      LineBundleClass.mk hI.toInvertibleSheaf =
        (LineBundleClass.mk ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))⁻¹ := by
  let : IsClosedImmersion i.left := hi
  let e := standardProjectiveComparison N
  let j : S.scheme ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver N (Spec (.of ℂ)) := i.left ≫ e.hom
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i.left ≫ e.hom))
  let D := Stacks.Bertini.ProjectiveSubscheme.family (k := ℂ) (n := N) j
  have he : e.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (.of ℂ)) =
      (standardProjectiveO1 N).1.hom := by
    have he' : e.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (.of ℂ)) =
        Proj.projToSpec (Fin (N + 1)) ℂ := by
      dsimp only [e]
      rw [standardProjectiveComparison.eq_def]
      exact IsPullback.isoPullback_hom_fst _
    exact he'.trans (standardProjectiveO1_hom_eq_projToSpec N).symm
  have hb : D.toBase = S.structureMap := by
    change (i.left ≫ e.hom) ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (.of ℂ)) = _
    exact (Category.assoc i.left e.hom _).trans ((congrArg (i.left ≫ ·) he).trans i.w)
  let : Smooth D.toBase := hb.symm ▸ S.smooth
  let : IsProper D.toBase := hb.symm ▸ (inferInstanceAs (IsProper S.structureMap))
  let : SmoothOfRelativeDimension 2 S.structureMap := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
    rwa [hd] at h
  have hdim : topologicalKrullDim S.scheme = 2 :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S.structureMap
  obtain ⟨v, hv, hs, hirr⟩ := D.exists_smooth_irreducibleSpace_divisor
    (Stacks.Bertini.ProjectiveSubscheme.family_generates j)
    (Stacks.Bertini.ProjectiveSubscheme.family_isImmersive j) hdim.ge
  have hint : AlgebraicGeometry.IsIntegral (D.divisor v).subscheme :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth ((D.divisor v).subschemeι ≫ D.toBase)
  have hDX : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible D.X.sheaf.obj
      D.X.ringCatSheaf.property D.L := D.isInvertible
  have hSX : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible S.scheme.sheaf.obj
      S.scheme.ringCatSheaf.property D.L := D.isInvertible
  have hne : Nonempty (Stacks.Divisors.zeroScheme S.scheme D.L (D.sectionOf v)).subscheme :=
    inferInstanceAs (Nonempty (D.divisor v).subscheme)
  have hdv : topologicalKrullDim (D.divisor v).subscheme = 1 := by
    simpa only [Nat.cast_one] using!
      Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (k := ℂ) S.structureMap
        D.L (D.sectionOf v) hv (d := 1) (by simpa using hdim)
  let L := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  obtain ⟨α⟩ : Nonempty (D.L ≅ L.obj) := standardProjectiveBertiniLine N i.left
  let t := α.hom.app ⊤ (D.sectionOf v)
  have ht : t ≠ 0 := fun hz =>
    hv ((Stacks.Divisors.hom_app_eq_zero_iff_of_isIso α.hom ⊤ (D.sectionOf v)).mp hz)
  have hz : D.divisor v = L.zeroIdealSheaf t :=
    zeroScheme_eq_zeroIdealSheaf D.L L α (D.sectionOf v)
  rw [hz] at hint hdv
  exact ⟨_, L.isEffectiveCartier_zeroIdealSheaf ht, hint, hdv,
    L.mk_toInvertibleSheaf_zeroIdealSheaf ht⟩

end HodgeAtoms
