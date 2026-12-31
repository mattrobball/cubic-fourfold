module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.fppf_sheaf_glue_sigma
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.fppf_sheaf_sigma_colimit
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.fppf_sheaf_sigma_diagonal

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite family of algebraic spaces has a coproduct in the category of algebraic
spaces: the disjoint union, as an fppf sheaf, with its component inclusions. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists.algspace_coproduct"]
theorem affineSlice_algSpaceCoproduct_exists {n : ℕ} (F : Fin n → AlgSpace.{u}) :
    ∃ (S : AlgSpace.{u}) (ι : ∀ k, F k ⟶ S), Nonempty (IsColimit (Cofan.mk S ι)) := by
  let asSheaf (X : AlgSpace.{u}) : Sheaf Scheme.fppfTopology (Type u) :=
    ⟨X.obj, X.property.isSheaf⟩
  let G := fun i => asSheaf (F i)
  -- Use one copy of the terminal scheme for each index. Pulling back along the
  -- inclusions recovers the individual sheaves, including for the empty family.
  let B : Fin n → Scheme.{u} := fun _ => ⊤_ Scheme.{u}
  let q : ∀ i, (G i).obj ⟶ yoneda.obj (B i) :=
    fun i => (terminalIsTerminal.isTerminalObj yoneda (B i)).from _
  obtain ⟨S, label, inc, hpb⟩ := fppfSheaf_glue_sigma B G q
  obtain ⟨hcol⟩ := fppfSheaf_sigma_isColimit B G q S label inc hpb
  have hΔ := fppfSheaf_sigma_representableDiagonal B G q S label inc hpb
    (fun i => (F i).property.representableDiagonal)
  let j : ∀ i, (F i).obj ⟶ S.obj := fun i => (inc i).hom
  -- Base change the open cover of ∐ B to get a jointly surjective étale family.
  have hj (i : Fin n) : MorphismProperty.presheaf @Etale (j i) := by
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _
    exact MorphismProperty.of_isPullback (hpb i).flip
      (MorphismProperty.relative_map (show Etale (Sigma.ι B i) by infer_instance))
  have hc {T : Scheme.{u}} (g : yoneda.obj T ⟶ S.obj) (t : T) :
      ∃ i, t ∈ Set.range ((hj i).rep.snd g) := by
    let r := yoneda.preimage (g ≫ label)
    have hr : yoneda.map r = g ≫ label := yoneda.map_preimage _
    obtain ⟨i, x, hx⟩ : ∃ (i : Fin n) (x : ↥(pullback r (Sigma.ι B i) : Scheme.{u})),
        pullback.fst r (Sigma.ι B i) x = t :=
      Scheme.Cover.exists_eq ((sigmaOpenCover B).pullback₁ r) t
    let a := pullback.fst r (Sigma.ι B i)
    let b := pullback.snd r (Sigma.ι B i)
    have w : (yoneda.map a ≫ g) ≫ label = yoneda.map b ≫ yoneda.map (Sigma.ι B i) := by
      rw [Category.assoc, ← hr, ← Functor.map_comp, ← Functor.map_comp,
        show a ≫ r = b ≫ Sigma.ι B i from pullback.condition]
    let l := (hj i).rep.lift (g := g) _ a ((hpb i).lift_fst _ _ w)
    refine ⟨i, l x, ?_⟩
    have hl : l ≫ (hj i).rep.snd g = a :=
      (hj i).rep.lift_snd _ _ ((hpb i).lift_fst _ _ w)
    rw [← Scheme.Hom.comp_apply, hl]
    exact hx
  -- Compose the atlases of the summands with the inclusions.
  choose U a ha using fun i => (F i).property.exists_etaleAtlas
  have he (i : Fin n) : MorphismProperty.presheaf @Etale (a i ≫ j i) := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _ (ha i).etale (hj i)
  have hS : IsAlgebraicSpace S.obj := by
    refine isAlgebraicSpace_of_etale_cover S.property hΔ
      (U := fun i : ULift.{u} (Fin n) => U i.down)
      (fun i => a i.down ≫ j i.down) (fun i => he i.down) ?_
    intro T g t
    obtain ⟨i, x, rfl⟩ := hc g t
    let p := (hj i).rep
    let q := (ha i).relativelyRepresentable
    obtain ⟨y, hy⟩ := ((ha i).surjective_snd (p.fst g)).surj x
    have hw : q.fst (p.fst g) ≫ (a i ≫ j i) =
        yoneda.map (q.snd (p.fst g) ≫ p.snd g) ≫ g := by
      rw [← Category.assoc, q.w, Category.assoc, p.w, Functor.map_comp, Category.assoc]
    let l := (he i).rep.lift (g := g) _ _ hw
    refine ⟨⟨i⟩, l y, ?_⟩
    change ((he i).rep.snd g) (l y) = p.snd g x
    rw [← Scheme.Hom.comp_apply, show l ≫ (he i).rep.snd g = _ from
      (he i).rep.lift_snd _ _ hw, Scheme.Hom.comp_apply, hy]
  -- The universal property in sheaves restricts to the full subcategory.
  let A : AlgSpace.{u} := ⟨S.obj, hS⟩
  let ι : ∀ i, F i ⟶ A := fun i => ObjectProperty.homMk (j i)
  let cofan (c : Cofan F) : Cofan G :=
    Cofan.mk (asSheaf c.pt) fun i => ObjectProperty.homMk (c.inj i).hom
  refine ⟨A, ι, ⟨Cofan.IsColimit.mk _ (fun c =>
    ObjectProperty.homMk (hcol.desc (cofan c)).hom) ?_ ?_⟩⟩
  · intro c i
    apply ObjectProperty.hom_ext
    exact congrArg (fun f => f.hom) (hcol.fac (cofan c) ⟨i⟩)
  · intro c m hm
    let f : S ⟶ asSheaf c.pt := ObjectProperty.homMk m.hom
    have hf : f = hcol.desc (cofan c) := by
      refine hcol.uniq (cofan c) f ?_
      rintro ⟨i⟩
      exact Sheaf.hom_ext (congrArg (fun g => g.hom) (hm i))
    apply ObjectProperty.hom_ext
    exact congrArg (fun g => g.hom) hf

end HodgeAtoms.Stack
