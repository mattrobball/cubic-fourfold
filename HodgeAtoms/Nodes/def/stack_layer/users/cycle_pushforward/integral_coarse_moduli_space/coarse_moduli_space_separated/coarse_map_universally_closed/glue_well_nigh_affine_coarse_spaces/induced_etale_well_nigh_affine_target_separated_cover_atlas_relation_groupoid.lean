module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.arrow_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.groupoid_scheme
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The relation groupoid of a well-nigh affine presentation over the coarse scheme:
if `a : h_P ⟶ W` has finite flat, locally finitely presented, surjective scheme
representations of its 2-fibre products, and `c : W ⟶ h_M` with `pP : P ⟶ M`
related by a modification, then the arrow scheme `Z` of the kernel pair of `a`,
with projections `s t : Z ⟶ P` finite, flat and locally of finite presentation,
forms a groupoid scheme `G` over `M` whose object scheme is identified with `P`
over `M` (the identification followed by `pP` is the structure morphism), whose
arrow scheme is identified with `Z` identifying source and target with `s` and
`t`, whose source and target are finite locally free, and whose arrows over a
test scheme `T` realize every isomorphism in `W` between the images of two maps
`T ⟶ P`. Route: representability of `a` from the hypothesis gives the arrow
scheme; its two projections become equal after `pP` because the isomorphism of
`W`-points they carry maps under `c` and the modification to `pP` into the
discrete scheme stack; the groupoid-scheme construction over `M` then applies,
and finite local freeness transports along the identifications. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover_atlas_relation_groupoid"]
theorem separatedCover_atlas_relationGroupoid
    (W : StackInGroupoids.{u})
    (P : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack P) W)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom W (schemeStack M))
    (pP : P ⟶ M)
    (hmodp : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a).vcomp c)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pP)))) :
    ∃ (Z : Scheme.{u}) (s t : Z ⟶ P) (G : Stacks.Groupoids.GroupoidScheme M)
      (eU : G.objects.left ≅ P) (eR : G.arrows.left ≅ Z),
      IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧
      IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      eU.hom ≫ pP = G.objects.hom ∧
      eR.hom ≫ s = G.source.left ≫ eU.hom ∧
      eR.hom ≫ t = G.target.left ≫ eU.hom ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ G.arrows.left, w ≫ G.source.left = u₁ ≫ eU.inv ∧
          w ≫ G.target.left = u₂ ≫ eU.inv := by
  have hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W.toSchPseudofunctor) a := by
    refine ⟨?_, ?_, ?_⟩
    · intro T
      infer_instance
    · intro T
      exact W.isGroupoid T
    · intro T t
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := ha T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩
  obtain ⟨Z, s, t, Rrep, e, hs, ht, hsfin, hsflat, hslfp, htfin, htflat, htlfp⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_arrowScheme
      W P a hpW'
  have hst : s ≫ pP = t ≫ pP := by
    obtain ⟨μ⟩ := hmodp
    let x0 : Rrep.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
    let c0 := Rrep.objOf x0
    have hpt_s : Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.fst = s := by
      have h1 : (yoneda.map s).app (op Z) (𝟙 Z) = s := by simp
      simp only [hs, NatTrans.comp_app, ConcreteCategory.comp_apply, Rrep.toSource_app] at h1
      exact h1
    have hpt_t : Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.snd = t := by
      have h1 : (yoneda.map t).app (op Z) (𝟙 Z) = t := by simp
      simp only [ht, NatTrans.comp_app, ConcreteCategory.comp_apply, Rrep.toBase_app] at h1
      exact h1
    have hμs : pt (yoneda.obj M) (((a.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.fst) =
        s ≫ pP := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        ((μ.app ⟨op Z⟩).toNatTrans.app c0.fst)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (op Z)
            (((ofPresheafHom (yoneda.map pP)).app ⟨op Z⟩).toFunctor.obj c0.fst) =
          (yoneda.map pP).app (op Z) (Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.fst) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map pP) c0.fst
      rw [hpt_s] at h2
      have h3 : (yoneda.map pP).app (op Z) s = s ≫ pP := by simp
      rw [h3] at h2
      rw [h2] at h
      exact h
    have hμt : pt (yoneda.obj M) (((a.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.snd) =
        t ≫ pP := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        ((μ.app ⟨op Z⟩).toNatTrans.app c0.snd)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (op Z)
            (((ofPresheafHom (yoneda.map pP)).app ⟨op Z⟩).toFunctor.obj c0.snd) =
          (yoneda.map pP).app (op Z) (Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.snd) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map pP) c0.snd
      rw [hpt_t] at h2
      have h3 : (yoneda.map pP).app (op Z) t = t ≫ pP := by simp
      rw [h3] at h2
      rw [h2] at h
      exact h
    have hiso : pt (yoneda.obj M) (((a.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.fst) =
        pt (yoneda.obj M) (((a.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.snd) := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        (((c.app ⟨op Z⟩).toFunctor.mapIso c0.iso).hom)
      show Pseudofunctor.ofPresheaf.objEquiv (op Z)
          ((c.app ⟨op Z⟩).toFunctor.obj ((a.app ⟨op Z⟩).toFunctor.obj c0.fst)) =
        Pseudofunctor.ofPresheaf.objEquiv (op Z)
          ((c.app ⟨op Z⟩).toFunctor.obj ((a.app ⟨op Z⟩).toFunctor.obj c0.snd))
      exact h
    rw [← hμs, hiso, hμt]
  obtain ⟨G, eU, eR, heU, -, hsrc, htgt, hrep⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_groupoidScheme
      W P a Rrep Z e s t hs ht M pP hst
  haveI := hsfin
  haveI := hsflat
  haveI := hslfp
  haveI := htfin
  haveI := htflat
  haveI := htlfp
  have hflfs : Stacks.Morphisms.IsFiniteLocallyFree G.source.left := by
    rw [Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    have h1 : eR.hom ≫ s ≫ eU.inv = G.source.left := by
      have h := congrArg (· ≫ eU.inv) hsrc
      simpa [Category.assoc] using h
    rw [← h1]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hflft : Stacks.Morphisms.IsFiniteLocallyFree G.target.left := by
    rw [Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    have h1 : eR.hom ≫ t ≫ eU.inv = G.target.left := by
      have h := congrArg (· ≫ eU.inv) htgt
      simpa [Category.assoc] using h
    rw [← h1]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨Z, s, t, G, eU, eR, hsfin, hsflat, hslfp, htfin, htflat, htlfp, hflfs, hflft,
    heU, hsrc, htgt, hrep⟩

end HodgeAtoms.Stack
