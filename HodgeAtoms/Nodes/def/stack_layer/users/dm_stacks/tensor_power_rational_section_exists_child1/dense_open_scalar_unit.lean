module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

/-!
# A nonzero scalar on a reduced scheme chart is a unit on a nonempty open

Step 2 of assessment #497 for `dense_open_of_nonzero_rational_section`. Let `D` be a reduced
scheme with a representable étale chart `p : h_D → X` of a Deligne–Mumford stack `X`. A nonzero
section `s` of the sheafified structure sheaf of commutative rings at the chart
`(D, p)` becomes a unit after restriction along the site arrow of a nonempty open `U ⊆ D`.

Since the structure presheaf is already a sheaf, `s` comes from a global function `a'` of
`h_D`; fix `a = a'(𝟙_D) ∈ Γ(D, O_D)`, which is nonzero, and take `U = D_a`. It is nonempty as
`D` is reduced, `a` restricts to a unit on it, and the restriction of `s` is the image of the
restriction of that same `a'`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a Deligne–Mumford stack, `D` a reduced scheme and `p : h_D → X` representable
étale. For each nonzero section `s` of the sheafification of the structure presheaf of commutative
rings at the chart `(D, p)` there is an open `U ⊆ D`, nonempty, such that along the canonical site
arrow `(U, p ∘ h_ι) → (D, p)` with space map `h_ι` for the inclusion `ι : U → D` and identity
comparison (`Iso.refl`), the restriction of `s` is a unit. -/
@[blueprint "dense_open_scalar_unit"]
theorem exists_isUnit_restrict_of_ne_zero_reducedChart
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (D : Scheme.{u}) [IsReduced D]
    (p : StackInGroupoids.Hom (schemeStack D) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (s : ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.toSchPseudofunctor)).obj.obj
        (op (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor)))
    (hs : s ≠ 0) :
    ∃ (U : D.Opens)
      (hq : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p))
      (f : (⟨AlgSpace.ofScheme.obj U.toScheme,
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p, hq⟩ :
            AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶
        ⟨AlgSpace.ofScheme.obj D, p, hp⟩),
      f = ⟨AlgSpace.ofScheme.map U.ι, Iso.refl _⟩ ∧ Nonempty U.toScheme ∧
        IsUnit ((((presheafToSheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
          (structurePresheaf X.toSchPseudofunctor)).obj.map f.op).hom s) := by
  classical
  let J := etaleTopology X.toSchPseudofunctor
  let F := structurePresheaf X.toSchPseudofunctor
  let W0 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj D, p, hp⟩
  have hF : Presheaf.IsSheaf J F := EtaleDiffLF.structurePresheaf_isSheaf_commRing X hX
  have : IsIso (toSheafify J F) := isIso_toSheafify J hF
  -- The global function of `h_D` underlying `s`.
  let a' : globalFunctions (yoneda.obj D) := ((inv (toSheafify J F)).app (op W0)).hom s
  have hs' : ((toSheafify J F).app (op W0)).hom a' = s := by
    have h := congrArg (fun g => (g.app (op W0)).hom s) (IsIso.inv_hom_id (toSheafify J F))
    exact h
  -- Fix the function `a` on `D` before shrinking.
  let a : Γ(D, ⊤) := representedGlobalSectionsEvaluation D a'
  have ha : a ≠ 0 := by
    intro h
    apply hs
    have h0 : a' = 0 :=
      (representedGlobalSectionsEvaluation D).injective (h.trans (map_zero _).symm)
    rw [← hs', h0]
    exact RingHom.map_zero _
  let U : D.Opens := D.basicOpen a
  have hU : U ≠ ⊥ := fun h => ha (eq_zero_of_basicOpen_eq_bot a h)
  have hUne : Nonempty U.toScheme := by
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
    exact ⟨⟨x, hx⟩⟩
  let hq := openRestriction_isEtale X.toSchPseudofunctor D p hp U
  let f : (⟨AlgSpace.ofScheme.obj U.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p, hq⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶ W0 :=
    ⟨AlgSpace.ofScheme.map U.ι, Iso.refl _⟩
  refine ⟨U, hq, f, rfl, hUne, ?_⟩
  -- The restriction of `a'` along `ι` evaluates to `ι^* a`, a unit on `D_a`.
  have hmap : (F.map f.op).hom a' = globalFunctionsMap (yoneda.map U.ι) a' := by
    rw [structurePresheaf_map_hom]
    rfl
  have heval : representedGlobalSectionsEvaluation U.toScheme
      (globalFunctionsMap (yoneda.map U.ι) a') = (Scheme.Γ.map U.ι.op).hom a := by
    rw [representedGlobalSectionsEvaluation_apply]
    exact etaleChartPullback_globalFunctionsMap_eval U.ι a' a
      (representedGlobalSectionsEvaluation_apply D a').symm
  have hunitΓ : IsUnit ((Scheme.Γ.map U.ι.op).hom a) :=
    Stacks.Kummer.isUnit_ι_appTop_basicOpen D a
  have hunit' : IsUnit ((F.map f.op).hom a') := by
    rw [hmap]
    rw [← heval] at hunitΓ
    exact (isUnit_map_iff (representedGlobalSectionsEvaluation U.toScheme) _).1 hunitΓ
  -- Naturality of `toSheafify` carries the unit to the restriction of `s`.
  have hnat : (((presheafToSheaf J CommRingCat.{u + 1}).obj F).obj.map f.op).hom s =
      ((toSheafify J F).app (op _)).hom ((F.map f.op).hom a') := by
    rw [← hs']
    exact (congrArg (fun g => g.hom a') ((toSheafify J F).naturality f.op)).symm
  rw [hnat]
  exact hunit'.map _

end HodgeAtoms.Stack
