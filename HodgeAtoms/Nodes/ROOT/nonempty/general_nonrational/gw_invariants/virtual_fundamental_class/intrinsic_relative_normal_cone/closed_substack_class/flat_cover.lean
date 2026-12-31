module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# Coverings of the big flat site and coverings of schemes

A covering sieve of a point of the big flat site contains every map whose underlying map of schemes
lies in a suitable fppf covering sieve of the underlying scheme.
-/

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)

/-- For a covering sieve `R` of a point `U` of the big flat site there is an fppf covering sieve of
the underlying scheme of `U` such that every map to `U` whose underlying map of schemes lies in that
sieve lies in `R`. -/
theorem flatSite_exists_fppf_sieve (U : AsSmall.{1} F.CoGrothendieck) (R : Sieve U)
    (hR : R ∈ ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) U) :
    ∃ R' : Sieve ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U).base.left,
      R' ∈ Scheme.fppfTopology ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U).base.left ∧
      ∀ ⦃V : AsSmall.{1} F.CoGrothendieck⦄ (g : V ⟶ U),
        R' ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map g).base.left → R g := by
  let p := skelP F U
  have hp : p.IsEquivalence := (skelP_facts F site U).1
  let R₀ : Sieve (Over.mk (𝟙 U)) := (Sieve.overEquiv (Over.mk (𝟙 U))).symm R
  have hR₀ : R₀ ∈ (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over U) (Over.mk (𝟙 U)) :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hR
  rw [← (skelP_facts F site U).2, Functor.mem_inducedTopology_iff_of_isCoverDense] at hR₀
  refine ⟨Sieve.overEquiv (p.obj (Over.mk (𝟙 U))) (R₀.functorPushforward p),
    (GrothendieckTopology.mem_over_iff _ _).mp hR₀, fun V g hg => ?_⟩
  let k : Over.mk g ⟶ Over.mk (𝟙 U) := Over.homMk g (Category.comp_id g)
  obtain ⟨Z, m, l, hm, e⟩ := (Sieve.overEquiv_iff _ _).mp hg
  let i : p.obj (Over.mk g) ⟶ Over.mk ((p.map k).left ≫ (p.obj (Over.mk (𝟙 U))).hom) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (p.map k)))
  let q : p.obj (Over.mk g) ⟶ p.obj Z := i ≫ l
  have hq : p.map k = q ≫ p.map m :=
    Over.OverMorphism.ext ((congrArg (fun t => t.left) e).trans
      (congrArg (fun t => t ≫ (p.map m).left) (Category.id_comp l.left).symm))
  have hk : k = p.preimage q ≫ m :=
    p.map_injective (hq.trans ((congrArg (fun t => t ≫ p.map m) (p.map_preimage q).symm).trans
      (p.map_comp _ _).symm))
  have h : R₀ k := hk ▸ R₀.downward_closed hm _
  exact (Sieve.overEquiv_symm_iff R k).mp h

end HodgeAtoms.Stack
