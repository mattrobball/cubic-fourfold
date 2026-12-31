module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.locus_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A tuple of sections forms a basis on an open subscheme, compatibly with every base change. -/
theorem exists_frameLocus {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X)
    {r : ℕ} (hE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = r)
    (x : X.toSchPseudofunctor.CoGrothendieck) (b : Fin r → E.carrier.val.obj (op x)) :
    ∃ U : x.base.Opens, ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x),
      IsBundleFrame E y (fun i => (E.carrier.val.map f.op).hom (b i)) ↔
        ∀ t : y.base, f.base t ∈ U := by
  obtain ⟨e,h⟩ := isBundleFrame_iff_isIso E r
  let s := fun i => (e x).symm (b i)
  have : (E.pullback x).obj.IsFinitePresentation := (E.pullback x).property.2
  obtain ⟨U,hU⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_isoLocus (E.pullback x).obj
    (Stacks.AlgebraicGeometry.Scheme.Modules.freeHomOfSections (E.pullback x).obj s)
  refine ⟨U, ?_⟩
  intro y f
  have hr := isFiniteLocallyFreeOfRank_of_forall_rank_eq
    ((FiniteLocallyFreeSheaf.pullback f.base).obj (E.pullback x)) r
    (fun t => (FiniteLocallyFreeSheaf.rank_pullback_apply f.base _ t).trans (hE x _))
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hr
  have test := ((h x s).2 y f).trans (hU f.base hr)
  simp only [s, LinearEquiv.apply_symm_apply] at test
  exact test.trans ⟨fun h t => h ⟨t,rfl⟩, fun h _ ⟨t,ht⟩ => ht ▸ h t⟩

end HodgeAtoms.Stack
