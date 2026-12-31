module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


/-- For a terminal base atlas over a scheme, lifts of the source and
base maps automatically satisfy the chart equation and coherence. -/
theorem chartTerminal_lift {P Z : Scheme.{u}} {S : StackInGroupoids.{u}}
    {g : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor}
    {f : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (B : RelativeDmCotangentPresentation (X := schemeStack P) (S := schemeStack Z) g)
    (A : RelativeDmCotangentPresentation (X := schemeStack P) (S := S) f)
    (hZ : IsTerminal B.base.U)
    (h : S.toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor)
    (e : 𝟙 (schemeStack P).toSchPseudofunctor ≫ g ≅ f ≫ h)
    (l : A.source.U ⟶ B.source.U) (m : A.base.U ⟶ B.base.U)
    (el : SchemeMap l ≫ B.source.map ≅ A.source.map ≫ 𝟙 (schemeStack P).toSchPseudofunctor)
    (em : SchemeMap m ≫ B.base.map ≅ A.base.map ≫ h) :
    Nonempty (RelativeDmCotangentPresentationMap B A (𝟙 (schemeStack P).toSchPseudofunctor) h e) := by
  refine ⟨⟨l, m, el, em, hZ.hom_ext (l ≫ B.chartMap) (A.chartMap ≫ m), ?_⟩⟩
  apply Iso.ext
  exact (subsingleton_strongTrans_hom_schemeStack (C := A.source.U) (T := Z) _ _).elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- A presentation over an arbitrary base maps to the absolute scheme
presentation by lifting the two atlas maps through Yoneda. -/
theorem chartAbsolute_presentation {P Z : Scheme.{u}} (hZ : IsTerminal Z)
    {S : StackInGroupoids.{u}}
    {f : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := schemeStack P) (S := S) f)
    (k : P ⟶ Z) (h : S.toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor)
    (e : 𝟙 (schemeStack P).toSchPseudofunctor ≫ schemeStackMap k ≅ f ≫ h) :
    ∃ B : RelativeDmCotangentPresentation (X := schemeStack P) (S := schemeStack Z)
        (schemeStackMap k),
      Nonempty (RelativeDmCotangentPresentationMap B A
        (𝟙 (schemeStack P).toSchPseudofunctor) h e) := by
  let a : SmoothAtlas (schemeStack P).toSchPseudofunctor :=
    ⟨P, Pseudofunctor.StrongTrans.id (schemeStack P).toSchPseudofunctor, isRepresentableWith_strongTrans_id (U := P) (P := @Smooth) (fun _ => inferInstance),
      isRepresentableWith_strongTrans_id (U := P) (P := @Surjective) (fun _ => inferInstance)⟩
  let b : SmoothAtlas (schemeStack Z).toSchPseudofunctor :=
    ⟨Z, Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor, isRepresentableWith_strongTrans_id (U := Z) (P := @Smooth) (fun _ => inferInstance),
      isRepresentableWith_strongTrans_id (U := Z) (P := @Surjective) (fun _ => inferInstance)⟩
  let g : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap k
  let c : g ≫ b.map ≅ a.map ≫ g := Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g ≪≫
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  have cart : IsTwoCartesian (A := schemeStack P) (B := schemeStack P)
      (C := schemeStack Z) (D := schemeStack Z) a.map g g b.map := by
    obtain ⟨sq, ha, ht, hl, _⟩ := (isTwoCartesianWithCell_identity
      (X := schemeStack P) (S := schemeStack Z) g).exists_square
    exact ⟨sq, ha, ht, hl⟩
  let B : RelativeDmCotangentPresentation (X := schemeStack P) (S := schemeStack Z) g :=
    ⟨b, a, k, c, etaleCover_of_isTwoCartesian (X := schemeStack P)
      (U := Z) (P := Z) (V := P) g b.map a.map g c cart⟩
  have lift (W T : Scheme.{u}) (v : (schemeStack W).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor) :
      ∃ q : W ⟶ T, Nonempty (SchemeMap q ≫ 𝟙 (schemeStack T).toSchPseudofunctor ≅ v) := by
    let q := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T) v)
    let i : (SchemeMap q : (schemeStack W).toSchPseudofunctor ⟶
        (schemeStack T).toSchPseudofunctor) ≅ v :=
      eqToIso (schemeStackMap_preimage_homOfStrongTrans (W := W) (S := T) v)
    exact ⟨q, ⟨Bicategory.rightUnitor (a := (schemeStack W).toSchPseudofunctor)
      (b := (schemeStack T).toSchPseudofunctor) (SchemeMap q) ≪≫ i⟩⟩
  obtain ⟨l, ⟨el⟩⟩ := lift A.source.U P (A.source.map ≫ 𝟙 (schemeStack P).toSchPseudofunctor)
  obtain ⟨m, ⟨em⟩⟩ := lift A.base.U Z (A.base.map ≫ h)
  with_reducible_and_instances exact ⟨B, chartTerminal_lift B A hZ h e l m el em⟩
end HodgeAtoms.Stack
