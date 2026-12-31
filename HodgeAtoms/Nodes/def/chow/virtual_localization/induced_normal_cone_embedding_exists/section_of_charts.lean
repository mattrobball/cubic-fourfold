module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Maps to the total space of a bundle from sections on charts

A map from a stack `Y` over `X` to the total space of a bundle `E` on `X` is a section of the pullback
of `E` to `Y`; sections on charts of `Y` which agree on overlaps glue.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Sections of the pullback of a bundle on charts covering a stack which agree on overlaps glue to a
unique global section. -/
theorem exists_bundle_section_of_charts {Y X : StackInGroupoids.{u}} (ζ : StackInGroupoids.Hom Y X)
    (E : StackFiniteLocallyFreeModule X) {ι : Type*} (y : ι → Y.toSchPseudofunctor.CoGrothendieck)
    (hy : ((forget Y.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop y)
    (s : ∀ i, (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((map ζ).obj (y i))))
    (hs : ∀ (z : Y.toSchPseudofunctor.CoGrothendieck) (i j : ι) (f : z ⟶ y i) (g : z ⟶ y j),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map ((map ζ).map f).op (s i) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((map ζ).map g).op (s j)) :
    ∃ σ : ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      ∀ i, σ.1 (op (y i)) = s i := by
  have hF : Presheaf.IsSheaf ((forget Y.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    haveI : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      (stackFiniteLocallyFree_pullback_isSheaf ζ E)
  have hc : Presheaf.FamilyOfElementsOnObjects.IsCompatible
      (F := (map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (Y := y) s := fun z i j f g => hs z i j f g
  obtain ⟨σ, hσ, -⟩ := hc.existsUnique_section hy hF
  exact ⟨σ, hσ⟩

/-- A section over `Y` of a sheaf `M` on `X`, given through a presheaf `Q` equal to `M`, is the section
of a map from `Y` to the section stack of `M`. -/
private theorem exists_lift_of_sections {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) AddCommGrpCat.{u})
    (Q : X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{u}) (hQ : M.obj = Q)
    (ζ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (σ : ((map ζ).op ⋙ Q ⋙ CategoryTheory.forget AddCommGrpCat).sections) :
    ∃ e : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor,
      ∃ _ : e ≫ (cartesianBundleSectionStack X M).2.1 = ζ,
        ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
          ∃ h : (map (cartesianBundleSectionStack X M).2.1).obj ((map e).obj y) = (map ζ).obj y,
            (Q ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom ((cartesianBundleSectionStack_base_eq M e y).trans
                  (congrArg (fun G => G.obj y)
                    (map_comp_eq e (cartesianBundleSectionStack X M).2.1))).symm).op
                (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
                    (op (cartesianBundleSectionStack_base M e y))) hQ)
                  (cartesianBundleSectionStack_sec M e y)) =
              (Q ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op (σ.1 (op y)) := by
  subst hQ
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  have hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      σ.1 (op y') = F.map ((map ζ).map f).op (σ.1 (op y)) := fun f => (σ.2 f.op).symm
  let e := cartesianBundleSectionStack_lift M ζ (fun y => σ.1 (op y)) hs
  have he : e ≫ (cartesianBundleSectionStack X M).2.1 = ζ :=
    cartesianBundleSectionStack_lift_proj M ζ (fun y => σ.1 (op y)) hs
  refine ⟨e, he, fun y => ?_⟩
  have hb : (map (cartesianBundleSectionStack X M).2.1).obj ((map e).obj y) = (map ζ).obj y :=
    ((congrArg (fun G => G.obj y) (map_comp_eq e (cartesianBundleSectionStack X M).2.1)).symm).trans
      (congrArg (fun q => (map q).obj y) he)
  refine ⟨hb, ?_⟩
  have key : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c)
      (t : F.obj (op c)),
      F.map (eqToHom h₁).op (F.map (eqToHom h₂).op t) = F.map (eqToHom h₃).op t := by
    intro a b c h₁ h₂ h₃ t
    subst h₁
    subst h₂
    simp
  exact (congrArg (F.map _) (cartesianBundleSectionStack_lift_sec M ζ (fun y => σ.1 (op y)) hs y)).trans
    (key _ _ hb (σ.1 (op y)))

/-- For a bundle total space `V` whose universal section satisfies the canonical section formula,
every section over a stack `Y ⟶ X` of the pullback of `E` is the pullback of the universal section
along a map `e : Y ⟶ V.total` over `X`. -/
theorem exists_map_of_bundle_section (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (hV : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((map f).obj y)) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X E) f y).trans
            (congrArg (fun G => G.obj y)
              (map_comp_eq f
                (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf X E) f y)))
            (bundleSectionSheaf_obj X E))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) f y)))
    {Y : StackInGroupoids.{u}} (ζ : StackInGroupoids.Hom Y X)
    (σ : ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections) :
    ∃ e : StackInGroupoids.Hom Y V.total, ∃ _ : e.vcomp V.proj = ζ,
      ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (map V.proj).obj ((map e).obj y) = (map ζ).obj y,
          V.universal.1 (op ((map e).obj y)) =
            (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
              (eqToHom h).op (σ.1 (op y)) := by
  obtain ⟨e, he, hσ⟩ := exists_lift_of_sections (bundleSectionSheaf X E) E.carrier.val.presheaf
    (bundleSectionSheaf_obj X E) ζ σ
  refine ⟨e, he, fun y => ?_⟩
  obtain ⟨h, hy⟩ := hσ y
  exact ⟨h, (hV e y).trans hy⟩

/-- A finite locally free module of constant rank on a Deligne-Mumford stack `X` has a total space such
that every section over a stack `Y ⟶ X` of the pullback of the module is the pullback of the universal
section along a map from `Y` to the total space over `X`. -/
theorem exists_bundle_with_maps_of_sections (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r) :
    ∃ V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E,
      ∀ {Y : StackInGroupoids.{u}} (ζ : StackInGroupoids.Hom Y X)
        (σ : ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections),
        ∃ e : StackInGroupoids.Hom Y V.total, ∃ he : e.vcomp V.proj = ζ,
          ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
            ∃ h : (map V.proj).obj ((map e).obj y) = (map ζ).obj y,
              V.universal.1 (op ((map e).obj y)) =
                (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
                  (eqToHom h).op (σ.1 (op y)) := by
  obtain ⟨V, hV⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X hX r E hE
  exact ⟨V, fun ζ σ => exists_map_of_bundle_section X hX r E V hV ζ σ⟩

end HodgeAtoms.Stack
