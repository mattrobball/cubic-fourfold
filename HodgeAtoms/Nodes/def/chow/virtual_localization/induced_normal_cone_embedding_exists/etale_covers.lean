module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.common_etale_refinement
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Étale covers of test points

Étale surjective arrows of test points are covers, sections of a bundle are determined on them, and two
arrows from a test point over a Deligne–Mumford stack to étale charts have a common étale refinement on
such a cover.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An étale surjective arrow of test points generates a cover. -/
private theorem generate_singleton_mem {Y : StackInGroupoids.{u}}
    {z' z : Y.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z) (hf : Etale f.base)
    (hs : Surjective f.base) :
    Sieve.generate (Presieve.singleton f) ∈
      ((forget Y.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) z := by
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  have h₁ : Flat f.base := inferInstance
  have h₂ : LocallyOfFinitePresentation f.base := inferInstance
  have hc : Presieve.ofArrows (fun _ : PUnit.{u + 1} => z'.base) (fun _ => f.base) ∈
      Scheme.fppfPrecoverage z.base :=
    (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨fun x => ⟨PUnit.unit, hs.surj x⟩, fun _ => ⟨h₁, h₂⟩⟩
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hc)
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro _ _ ⟨i⟩
  exact ⟨z', f, 𝟙 _, Sieve.le_generate _ _ _ (Presieve.singleton_self f), (Category.id_comp _).symm⟩

/-- Test points which receive arrows from an étale surjective cover of every test point cover the
stack. -/
theorem coversTop_of_etale_surjective {Y : StackInGroupoids.{u}} {I : Type*}
    (y : I → Y.toSchPseudofunctor.CoGrothendieck)
    (h : ∀ z : Y.toSchPseudofunctor.CoGrothendieck, ∃ (z' : Y.toSchPseudofunctor.CoGrothendieck)
      (f : z' ⟶ z) (i : I), Etale f.base ∧ Surjective f.base ∧ Nonempty (z' ⟶ y i)) :
    ((forget Y.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop y := by
  intro z
  obtain ⟨z', f, i, hf, hs, ⟨g⟩⟩ := h z
  refine GrothendieckTopology.superset_covering _ ?_ (generate_singleton_mem f hf hs)
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro _ _ ⟨⟩
  exact ⟨i, ⟨g⟩⟩

/-- Sections of a pulled-back bundle which agree on an étale surjective cover are equal. -/
theorem bundle_section_ext_of_etale_surjective {Y X : StackInGroupoids.{u}}
    (ζ : StackInGroupoids.Hom Y X) (E : StackFiniteLocallyFreeModule X)
    {z' z : Y.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z) (hf : Etale f.base)
    (hs : Surjective f.base)
    (s s' : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((map ζ).obj z)))
    (h : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map ((map ζ).map f).op s =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map ((map ζ).map f).op s') :
    s = s' := by
  have hF : Presheaf.IsSheaf ((forget Y.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    haveI : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      (stackFiniteLocallyFree_pullback_isSheaf ζ E)
  let F := (map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  refine ((isSheaf_iff_isSheaf_of_type _ _).1 hF _
    (generate_singleton_mem f hf hs)).isSeparatedFor.ext ?_
  rintro V g ⟨_, a, _, ⟨⟩, rfl⟩
  have hc : ∀ t : F.obj (op z), F.map (a ≫ f).op t = F.map a.op (F.map f.op t) := fun t =>
    congrArg (fun k => k t) (F.map_comp f.op a.op)
  exact (hc s).trans ((congrArg (F.map a.op) h).trans (hc s').symm)

/-- Every étale surjective arrow into the image of a test point `z` comes, up to an arrow over the
identity, from an arrow into `z`. -/
theorem exists_arrow_over_image {Y X Z : StackInGroupoids.{u}} (ζ : StackInGroupoids.Hom Y X)
    (w : StackInGroupoids.Hom X Z) (z : Y.toSchPseudofunctor.CoGrothendieck)
    {x' : Z.toSchPseudofunctor.CoGrothendieck} (e : x' ⟶ (map w).obj ((map ζ).obj z)) :
    ∃ (z' : Y.toSchPseudofunctor.CoGrothendieck) (f : z' ⟶ z)
      (g : (map w).obj ((map ζ).obj z') ⟶ x'),
      (Etale e.base → Etale f.base) ∧ (Surjective e.base → Surjective f.base) ∧
        g ≫ e = (map w).map ((map ζ).map f) := by
  let e₀ : x'.base ⟶ z.base := e.base
  let f := cartesianLift z.fiber e₀
  obtain ⟨g, -, hg⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    ((map w).map ((map ζ).map f)) e (𝟙 _) (Category.id_comp _)
  exact ⟨_, f, g, fun h => h, fun h => h, hg⟩

/-- Two arrows from the image of a test point `z` in a Deligne–Mumford stack to étale charts factor,
after an étale surjective base change of `z`, through a test point which is étale over both. -/
theorem exists_common_etale_refinement_over {Y X Z : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (ζ : StackInGroupoids.Hom Y X) (w : StackInGroupoids.Hom X Z)
    {T T₁ : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (t₁ : StackInGroupoids.Hom (schemeStack T₁) Z)
    (ht₁ : IsRepresentableWith (HoldsViaSome @Etale) t₁)
    (z : Y.toSchPseudofunctor.CoGrothendieck)
    (ρ : (map w).obj ((map ζ).obj z) ⟶ schemePointObject t)
    (ρ₁ : (map w).obj ((map ζ).obj z) ⟶ schemePointObject t₁) :
    ∃ (p : Z.toSchPseudofunctor.CoGrothendieck) (r : p ⟶ schemePointObject t)
      (r₁ : p ⟶ schemePointObject t₁) (z' : Y.toSchPseudofunctor.CoGrothendieck) (f : z' ⟶ z)
      (h : (map w).obj ((map ζ).obj z') ⟶ p), Etale r.base ∧ Etale r₁.base ∧ Etale f.base ∧
        Surjective f.base ∧ h ≫ r = (map w).map ((map ζ).map f) ≫ ρ ∧
          h ≫ r₁ = (map w).map ((map ζ).map f) ≫ ρ₁ := by
  obtain ⟨p, r, r₁, x', e, h, hr, hr₁, he, hes, h₁, h₂⟩ :=
    exists_common_etale_refinement hZ t ht t₁ ht₁ ρ ρ₁
  obtain ⟨z', f, g, hf, hfs, hg⟩ := exists_arrow_over_image ζ w z e
  refine ⟨p, r, r₁, z', f, g ≫ h, hr, hr₁, hf he, hfs hes, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ) hg)))
  · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h₂).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ₁) hg)))

end HodgeAtoms.Stack
