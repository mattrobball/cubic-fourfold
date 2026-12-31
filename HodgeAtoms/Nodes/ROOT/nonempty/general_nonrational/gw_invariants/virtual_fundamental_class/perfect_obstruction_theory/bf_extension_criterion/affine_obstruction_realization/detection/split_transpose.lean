module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- A factorization after derived pullback into a single module descends
after any evaluation into a direct image, by the ordinary module adjunction. -/
public theorem affineObstruction_transpose (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {L B : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    (hL : L.IsLE 0) (hB : B.IsLE 0) (f : L ⟶ B)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (d : L ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (b : (ringedToposTotalLeftPullback R S φ).obj B ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((modulePullback R S φ).obj M))
    (h : (ringedToposTotalLeftPullback R S φ).map d ≫ ringedToposSinglePullbackComparison φ 0 M =
      (ringedToposTotalLeftPullback R S φ).map f ≫ b)
    {N : SheafOfModules.{w} (ringCatSheaf S)} (v : M ⟶ (moduleDirectImage φ).obj N) :
    ∃ ω : B ⟶ (DerivedCategory.singleFunctor _ 0).obj ((moduleDirectImage φ).obj N),
      d ≫ (DerivedCategory.singleFunctor _ 0).map v = f ≫ ω := by
  have hL' := (derivedPullbackTopHomology_isIso φ L 0 hL).choose
  have hB' := (derivedPullbackTopHomology_isIso φ B 0 hB).choose
  let F := modulePullback R S φ
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0
  let β := (derivedPullbackTopHomologyIso φ B 0 hB).inv ≫
    homologyToSingleAddEquiv _ 0 hB' _ b
  have hh : F.map (homologyToSingleAddEquiv L 0 hL M d) = F.map (H.map f) ≫ β := by
    apply (cancel_epi (derivedPullbackTopHomologyIso φ L 0 hL).hom).mp
    dsimp only [F, H, β]
    rw [← homologyToSingleAddEquiv_pullback φ 0 hL hL' d, h,
      homologyToSingleAddEquiv_comp hB' hL', ← Category.assoc,
      ← derivedPullbackTopHomologyIso_naturality φ f 0 hL hB,
      Category.assoc, Iso.hom_inv_id_assoc]
  let adj := modulePullbackDirectImageAdjunction R S φ
  let k := (adj.homEquiv M N).symm v
  refine ⟨(homologyToSingleAddEquiv B 0 hB _).symm (adj.homEquiv _ N (β ≫ k)), ?_⟩
  apply (homologyToSingleAddEquiv L 0 hL _).injective
  rw [homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_comp hB hL,
    AddEquiv.apply_symm_apply]
  calc
    _ = adj.homEquiv _ N (F.map (homologyToSingleAddEquiv L 0 hL M d) ≫ k) := by
      rw [adj.homEquiv_naturality_left, show adj.homEquiv M N k = v from
        (adj.homEquiv M N).apply_symm_apply v]
    _ = _ := by rw [hh, Category.assoc, adj.homEquiv_naturality_left]

end HodgeAtoms.Stack
