module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.compact_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If a property of morphisms of schemes is stable under base change and composition, then a
morphism from a scheme to a sheaf keeps the property after precomposing with a morphism of schemes
that has it. -/
theorem presheaf_precomp (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    {N S : Scheme.{u}} {F : SchemePresheaf.{u}} (g : N ⟶ S)
    (hg : P g) (s : yoneda.obj S ⟶ F) (hs : P.presheaf s) : P.presheaf (yoneda.map g ≫ s) := by
  have : P.IsStableUnderComposition := ⟨fun f g hf hg => hcomp f g hf hg⟩
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map (F := yoneda) hg) hs

/-- An algebraic space of finite type over a quasi-compact quasi-separated scheme has an affine
étale atlas, representable by schemes and locally of finite type over the base. -/
theorem exists_affine_etale_atlas_presheaf {B : Scheme.{u}} [CompactSpace B]
    [QuasiSeparatedSpace B] (M : Over (AlgSpace.ofScheme.obj B))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M)) :
    ∃ (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ M.left.obj),
      MorphismProperty.presheaf @Etale a₀ ∧
      MorphismProperty.presheaf @Surjective a₀ ∧
      IsAffine U₀ ∧
      LocallyOfFiniteType (yoneda.preimage (a₀ ≫ M.hom.hom)) := by
  classical
  have hAgree := (algebraic_space_agreement_finite_type M inferInstance inferInstance).mp hFT
  obtain ⟨π, hπ_lft⟩ := hAgree.2
  let U₁ := π.U
  let a₁ := π.a
  have ha₁ := π.isEtaleAtlas
  have hM_cpt : CompactSpace (Points M.left.obj) :=
    compactSpace_points_of_isQuasiCompactHom M.hom.hom hAgree.1
  let f₁ : U₁ → Points M.left.obj := fun u => Points.map a₁ (schemePoint U₁ u)
  have hf₁_open : IsOpenMap f₁ := etale_points_isOpenMap a₁ ha₁.etale
  have hf₁_surj : Function.Surjective f₁ := etale_atlas_points_surjective M.left a₁ ha₁
  have hcov : (Set.univ : Set (Points M.left.obj)) ⊆
      ⋃ V : U₁.affineOpens, f₁ '' (V.1 : Set U₁) := by
    intro y _
    obtain ⟨u, rfl⟩ := hf₁_surj y
    obtain ⟨_, ⟨V, hV, rfl⟩, huV, -⟩ :=
      U₁.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, u, huV, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun V : U₁.affineOpens => f₁ '' (V.1 : Set U₁)) (fun V => hf₁_open _ V.1.isOpen) hcov
  let U₀ : Scheme.{u} := ∐ fun (V : s) => (V.1.1 : Scheme.{u})
  let ι₀ : U₀ ⟶ U₁ := Limits.Sigma.desc fun V => V.1.1.ι
  have hι₀_et : Etale ι₀ := by
    have : IsZariskiLocalAtSource @Etale.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun _ => inferInstance
  have hU₀_aff : IsAffine U₀ := by
    have : ∀ V : s, IsAffine (V.1.1 : Scheme.{u}) := fun V => V.1.2
    infer_instance
  let a₀ : yoneda.obj U₀ ⟶ M.left.obj := yoneda.map ι₀ ≫ a₁
  have ha₀_et : MorphismProperty.presheaf @Etale a₀ :=
    presheaf_precomp @Etale (fun _ _ _ _ => inferInstance) ι₀ hι₀_et a₁ ha₁.etale
  have ha₀_surj : MorphismProperty.presheaf @Surjective a₀ := by
    have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Nonempty T := by
      intro T ⟨L, hL, ⟨e⟩⟩
      let : Field L := hL.toField
      exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of L))))⟩
    refine MorphismProperty.relative_of_snd ha₀_et.rep fun T g => ?_
    constructor
    intro t
    have ht_mem : Points.map g (schemePoint T t) ∈ ⋃ V ∈ s, f₁ '' (V.1 : Set U₁) :=
      hs (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_image] at ht_mem
    obtain ⟨V, hVs, u, huV, hu_eq⟩ := ht_mem
    let u₀ : U₀ := Sigma.ι (fun W : s => (W.1.1 : Scheme.{u})) ⟨V, hVs⟩ ⟨u, huV⟩
    have hu₀_eq : Points.map a₀ (schemePoint U₀ u₀) = Points.map g (schemePoint T t) := by
      have hιu : ι₀ u₀ = u := by
        change (Sigma.ι (fun W : s => (W.1.1 : Scheme.{u})) ⟨V, hVs⟩ ≫ ι₀) ⟨u, huV⟩ = u
        rw [colimit.ι_desc]; rfl
      calc Points.map a₀ (schemePoint U₀ u₀)
          = Points.map a₁ (Points.map (yoneda.map ι₀) (schemePoint U₀ u₀)) := by
            rw [pointsMap_comp]
        _ = Points.map a₁ (schemePoint U₁ (ι₀ u₀)) := by rw [schemePoint_map]
        _ = f₁ u := by rw [hιu]
        _ = Points.map g (schemePoint T t) := hu_eq
    obtain ⟨L, hL, i₁, i₂, hcomm⟩ :=
      points_mk_eq_iff.1 (by simpa [schemePoint, Points.map_mk] using hu₀_eq)
    have hEq : yoneda.map (i₁ ≫ U₀.fromSpecResidueField u₀) ≫ a₀ =
        yoneda.map (i₂ ≫ T.fromSpecResidueField t) ≫ g := by
      apply yonedaEquiv.injective
      have h1 := a₀.naturality_apply i₁.op (U₀.fromSpecResidueField u₀)
      have h2 := g.naturality_apply i₂.op (T.fromSpecResidueField t)
      change M.left.obj.map i₁.op (a₀.app (op (Spec (U₀.residueField u₀))) (U₀.fromSpecResidueField u₀)) =
        M.left.obj.map i₂.op (g.app (op (Spec (T.residueField t))) (T.fromSpecResidueField t)) at hcomm
      simpa [yonedaEquiv, ← h1, ← h2] using hcomm
    let m : L ⟶ ha₀_et.rep.pullback g :=
      ha₀_et.rep.lift' (i₁ ≫ U₀.fromSpecResidueField u₀) (i₂ ≫ T.fromSpecResidueField t) hEq
    obtain ⟨l⟩ := hfield hL
    refine ⟨m l, ?_⟩
    have h2 := congrArg (fun k : L ⟶ T => k l)
      (ha₀_et.rep.lift'_snd (i₁ ≫ U₀.fromSpecResidueField u₀) (i₂ ≫ T.fromSpecResidueField t) hEq)
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h2
    exact h2
  have hU₀_lft : LocallyOfFiniteType (yoneda.preimage (a₀ ≫ M.hom.hom)) := by
    have heq : yoneda.preimage (a₀ ≫ M.hom.hom) = ι₀ ≫ yoneda.preimage (a₁ ≫ M.hom.hom) := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      exact Category.assoc (yoneda.map ι₀) a₁ M.hom.hom
    rw [heq]
    exact inferInstance
  exact ⟨U₀, a₀, ha₀_et, ha₀_surj, hU₀_aff, hU₀_lft⟩

end HodgeAtoms.Stack
