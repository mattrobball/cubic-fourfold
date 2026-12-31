module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsEssentialImage
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# A nonzero section stays nonzero on a framed scheme chart

Step 1 of assessment #532 for `dense_open_of_nonzero_rational_section`. Let `M` be an invertible
module over a sheaf of rings on the small étale site of a Deligne–Mumford stack `X`, and `x` a
nonzero section of `M` over a site object `V`. Then some scheme chart `(D, p)` of `X` with an
arrow `g` to `V` keeps the restriction of `x` nonzero and carries a frame `R|_D ≅ M|_D`.

Otherwise the arrows along which `x` restricts to zero would contain, for every point of `V`,
an arrow from a scheme chart through that point (a scheme atlas of a member of a trivializing
cover, with identity comparison), so they would form a covering sieve and `x` would be zero.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a Deligne–Mumford stack, `R` a sheaf of rings on its small étale site, `M` an
invertible `R`-module and `x` a nonzero section of `M` over an object `V`. Then there are a scheme
`D`, a representable étale `p : h_D → X` and an arrow `g : (D, p) ⟶ V` of the site such that the
restriction of `x` along `g` is nonzero and `M|_(D, p)` is isomorphic to `R|_(D, p)`. -/
@[blueprint "dense_open_framed_chart"]
theorem exists_framedSchemeChart_sectionRestrict_ne_zero
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {R : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1}}
    (M : SheafOfModules.{u + 1} R)
    [TauCeti.SheafOfModules.IsInvertible (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (J := etaleTopology X.toSchPseudofunctor) M]
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : M.val.obj (op V)) (hx : x ≠ 0) :
    ∃ (D : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack D) X)
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
      (g : (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶ V),
      Stacks.SheafOfModules.ChangeOfRings.sectionRestrict M x g ≠ 0 ∧
      Nonempty (SheafOfModules.unit (R.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) ≅
        M.over (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) := by
  classical
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  by_contra hcon
  apply hx
  -- The arrows along which `x` restricts to zero.
  let S : Sieve V :=
    { arrows := fun _ f => Stacks.SheafOfModules.ChangeOfRings.sectionRestrict M x f = 0
      downward_closed := by
        intro Y Z f hf g
        change Stacks.SheafOfModules.ChangeOfRings.sectionRestrict M x (g ≫ f) = 0
        rw [← Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_sectionRestrict
            (X := op V) M x f g, hf,
          Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_zero (X := op Y) M g] }
  have hS : S ∈ etaleTopology X.toSchPseudofunctor V := by
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _hf
      exact etaleSiteHom_isEtale X hX f
    · intro x0
      obtain ⟨Z, g, ⟨i, ⟨h⟩⟩, z, hz⟩ := etaleTopology_pointSurj_of_mem X hX (t.coversTop V) x0
      obtain ⟨U, aU, haU⟩ := Z.V.2.exists_etaleAtlas
      obtain ⟨u, hu⟩ := etaleAtlas_points_surjective aU haU z
      let φU : AlgSpace.ofScheme.obj U ⟶ Z.V := ⟨aU⟩
      let pU : StackInGroupoids.Hom (schemeStack U) X := (ofPresheafHom aU).vcomp Z.v
      have hpU : IsRepresentableWith (HoldsViaSome @Etale) pU := by
        have hatlas : IsEtaleSpaceHom φU := isEtaleSpaceHom_of_etaleAtlas φU haU
        have hrepU : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom aU) :=
          (isEtaleSpaceHom_iff φU).1 hatlas
        exact compositionRepresentableEtale _ _ hrepU Z.isEtale
      let Wobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj U, pU, hpU⟩
      let a : Wobj ⟶ Z := ⟨φU, Iso.refl _⟩
      refine ⟨Wobj, a ≫ g, ?_, schemePoint U u, ?_⟩
      · by_contra hne
        exact hcon ⟨U, pU, hpU, a ≫ g, hne,
          ⟨(TauCeti.SheafOfModules.freePUnitIsoUnit (R.over Wobj)).symm ≪≫
            t.isoOver i (a ≫ h)⟩⟩
      · have hu' : Points.map aU (schemePoint U u) = z := hu
        rw [EtaleSiteHom.comp_φ, ObjectProperty.FullSubcategory.comp_hom, ← hz, ← hu']
        exact pointsMap_comp aU (EtaleSiteHom.φ g).hom (schemePoint U u)
  exact Stacks.SheafOfModules.ChangeOfRings.sections_ext M (X := op V) hS (t := x) (t' := 0)
    (fun Y f hf => hf.trans
      (Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_zero (X := op V) M f).symm)

end HodgeAtoms.Stack
