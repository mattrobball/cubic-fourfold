module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.locus_test
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import StacksFrontier.AlgebraicGeometry.DerivedCategoryOverField.Decomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A vector bundle has a frame over every field point. -/
theorem exists_bundleFrame_field {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X)
    {r : ℕ} (hE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = r)
    (x : X.toSchPseudofunctor.CoGrothendieck) (hx : IsSpecOfField x.base) :
    ∃ b : Fin r → E.carrier.val.obj (op x), IsBundleFrame E x b := by
  obtain ⟨hs,⟨t⟩⟩ := isSpecOfField_subsingleton hx
  let V : FiniteLocallyFreeSheaf.FixedRank x.base r :=
    ⟨E.pullback x, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr (hE x)⟩
  obtain ⟨U,-,ht,-,hb⟩ := V.exists_isAffineOpen_basis_sections (TopologicalSpace.Opens.mem_top t)
  have hU : U = ⊤ := top_unique (fun z _ => (Subsingleton.elim t z) ▸ ht)
  subst U
  obtain ⟨b⟩ := hb
  obtain ⟨e,h⟩ := isBundleFrame_iff_isIso E r
  refine ⟨_, (h x b).1.mpr ?_⟩
  exact Stacks.AlgebraicGeometry.SpecFieldDerived.isIso_of_bijective_app_top_of_subsingleton _
    (Stacks.AlgebraicGeometry.Scheme.Modules.bijective_app_top_freeHomOfSections_of_basis _ b)

end HodgeAtoms.Stack
