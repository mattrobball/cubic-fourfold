module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_surjective.finite_locally_free_projective_bundle_surjective
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For any scheme `S`, Deligne-Mumford stack `Y` over `S`, positive rank `r ≥ 1`, and finite
locally free `𝒪_Y`-module `F` of constant rank `r`, the projective bundle projection
`p : P_Y(F) → Y` is surjective on some étale presentation over every scheme test object. -/
@[blueprint "stack_projective_bundle_is_surjective"]
theorem stackProjectiveBundle_isSurjective
    {S : Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hr : 1 ≤ r) (hF : EtaleModuleHasRank F r) :
    IsRepresentableWith (HoldsViaSome @Surjective)
      (stackProjectiveBundleProj Y hY F hF).left := by
  refine ⟨fun V => (stackProjectiveBundleStack Y hY F hF).X.isGroupoid V,
    fun V => Y.X.isGroupoid V, fun T t => ?_⟩
  obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY F hF t
  let M := (projectiveBundleTestModule hY F hF t).dual
  let D : SheafOfModules T.ringCatSheaf := M.obj
  have hfree : D.IsLocallyFree := M.property.1
  have hqc : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  have hrank : ∀ x, 1 ≤ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank M x := by
    intro x
    have h1 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank (projectiveBundleTestModule hY F hF t) x = r :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
        (projectiveBundleTestModule_isConstantRank hY F hF t) x
    have h2 := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply (projectiveBundleTestModule hY F hF t) x
    show 1 ≤ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ((projectiveBundleTestModule hY F hF t).dual) x
    rw [h2, h1]
    exact hr
  have hsurj : Surjective M.obj.projectiveBundleπ :=
    finiteLocallyFree_projectiveBundle_isSurjective M hrank
  refine ⟨R, ⟨M.obj.projectiveBundle, e.inv,
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩
  have hcomp : e.inv ≫ R.toBase = yoneda.map M.obj.projectiveBundleπ := by
    rw [he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hcomp, yoneda.preimage_map]
  exact hsurj

end HodgeAtoms.Stack
