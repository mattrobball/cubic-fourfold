module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.degree_one_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

universe u

/-- A point of the strict transform on an affine chart of the special fibre goes to
the zero linear form in any bundle via a conormal map. -/
theorem normalConeToTotalSpace_zero_of_saturation {U T : Scheme.{u}} [IsAffine T] [IsAffine U]
    (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (Q : Over U) [IsAffine Q.left] (c : Q ⟶ Over.mk i.normalConeToBase)
    (E : FiniteLocallyFreeSheaf U) (φ : E.dual.obj ⟶ i.conormal.obj)
    (hchart : let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
      let J := i.ker.ideal ⟨W.1, W.2⟩
      ∃ (χC : Q.left ⟶ Spec (CommRingCat.of J.AssociatedGraded))
        (χD : Q.left ⟶ Spec (CommRingCat.of (extendedReesAlgebra J)))
        (K : Ideal Γ(T, W.1)),
        c.left ≫ HodgeAtoms.normalConeAmbientComparison i = χC ≫
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).cover.f W ∧
        c.left ≫ s = χD ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f W ∧
        J ≤ K ∧ ∀ z : extendedReesAlgebra J, z ∈ (⨆ n : ℕ,
          (Ideal.map (algebraMap Γ(T, W.1) (extendedReesAlgebra J)) K).colon
            {extendedReesAlgebra.param J ^ n}) →
          χD.appTop ((Scheme.ΓSpecIso _).inv z) = 0) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) Q
        (c ≫ normalConeToTotalSpace i E φ) = 0 := by
  obtain ⟨χC, χD, K, hc, hd, hle, hv⟩ := hchart
  let W : T.affineOpens := ⟨⊤, isAffineOpen_top T⟩
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal Q
    (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)
  have hc' : c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase i =
      χC ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W :=
    (congrArg (c.left ≫ ·) (HodgeAtoms.normalConeAmbientGluingIso_spec i)).trans hc
  have hm : (normalConeCanonicalDegreeOne i).app (op Q) c ≫
      (Scheme.Modules.pullbackObjUnitIso Q.hom).hom = ℓ := by
    refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso Q.hom).hom)
      (normalConeCanonicalDegreeOne_app i Q c)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))
  have hzero : ℓ = 0 := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction Q.hom).homEquiv _ _).injective
    apply (Iso.cancel_iso_hom_left i.conormalObjIsoPullbackKer.symm _ _).1
    apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
    have hq := Stacks.Modules.isQuasicoherent_pushforward_of_isAffine Q.hom
      (𝟙_ Q.left.Modules) inferInstance
    have hi := Stacks.Modules.isQuasicoherent_pushforward_of_isAffine i _ hq
    apply Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_top
    intro t
    let x : ↥(i.ker.ideal W ^ 1) := ⟨Scheme.Modules.Hom.app i.ker.sheafι ⊤ t, by
      rw [pow_one, ← Scheme.IdealSheafData.sections_eq_ideal]
      exact i.ker.sheafι_app_mem ⊤ t⟩
    have he := (isNormalConeDegreeOneEmbedding_canonical i).chart_eval Q c W χC hc' x
    dsimp only at he
    have hvx := degreeOne_zero_of_saturated_chart i s hs W Q.left c.left χC χD hc hd K hle hv x
    rw [hvx, map_zero] at he
    have hx : i.ker.sectionMk (x : Γ(T, W.1))
        (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property) = t :=
      i.ker.sectionMk_sheafι_app t
    rw [hx] at he
    rw [← hm]
    refine he.trans ?_
    rfl
  rw [normalConeToTotalSpace_linearForm]
  exact (congrArg ((Scheme.Modules.pullback Q.hom).map φ ≫ ·) hzero).trans Limits.comp_zero

end HodgeAtoms.Stack
