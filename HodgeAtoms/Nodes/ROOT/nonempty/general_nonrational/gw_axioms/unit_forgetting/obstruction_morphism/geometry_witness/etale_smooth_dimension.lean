module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Pull smoothness and pure stack dimension back along a representable étale map. -/
theorem smoothAlgebraicStackOfDimension_of_representableEtale
    {S : Scheme.{u}} [IsLocallyNoetherian S] {Y Z : StackOver S} {m : ℤ}
    (f : StackInGroupoids.Hom Y.X Z.X)
    (hover : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (f.vcomp Z.toBase) Y.toBase))
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hY : IsAlgebraicStack Y.X) (hZ : SmoothAlgebraicStackOfDimension Z m) :
    SmoothAlgebraicStackOfDimension Y m := by
  have charts : ∀ A : SmoothAtlas Z.X.toSchPseudofunctor, ∃ (V : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
        (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)))) := by
    intro A
    obtain ⟨R, -⟩ := hf.2.2 A.U A.map
    obtain ⟨V, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
    let p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map) :=
      Pseudofunctor.StrongTrans.vcomp w R.bicategoricalEquivalence.hom
    have hp : ∀ P, IsRepresentableWith P w → IsRepresentableWith P p :=
      fun P => (isRepresentableWith_vcomp_equivalence_hom_iff P R.bicategoricalEquivalence w).mp
    refine ⟨V, p, hp _ hwE, hp _ hwS, ?_⟩
    apply etale_of_isRepresentableWith_etale_schemeStackMap
    let k : StackInGroupoids.Hom (schemeStack V) (schemeStack A.U) :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)
    have hk : IsRepresentableWith (HoldsViaSome @Etale) k :=
      compositionRepresentableEtale p _ (hp _ hwE)
        (twoFibreProductSnd_isRepresentableWith f A.map hf)
    exact (congrArg (fun l : StackInGroupoids.Hom (schemeStack V) (schemeStack A.U) =>
      IsRepresentableWith (HoldsViaSome @Etale) l)
      (schemeStackMap_preimage_homOfStrongTrans k)).mpr hk
  refine ⟨hY, ?_, fun y => ?_⟩
  · obtain ⟨A, hA⟩ := hZ.2.1
    obtain ⟨V, p, hpe, hps, he⟩ := charts A
    have hcomp : ∀ {X₁ X₂ X₃ : Scheme.{u}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
        Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
    let B : SmoothAtlas Y.X.toSchPseudofunctor :=
      ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map),
        compositionRepresentableEtaleSmooth p _ hpe
          (twoFibreProductFst_isRepresentableWith f A.map A.isSmooth),
        compositionRepresentable_of_comp hcomp p _ hps
          (twoFibreProductFst_isRepresentableWith f A.map A.isSurjective)⟩
    refine ⟨B, ?_⟩
    change Smooth (Y.atlasStr B)
    have hstr : Y.atlasStr B = _ := atlasStr_of_baseChange f hover A V p
    rw [hstr]
    have : Smooth (Z.atlasStr A) := hA
    infer_instance
  · have hd := hasDimensionAt_add_of_smooth_charts f 0 (fun A => by
      obtain ⟨V, p, hpe, hps, he⟩ := charts A
      exact ⟨V, p, hpe, hps, (Etale.iff_smoothOfRelativeDimension_zero _).mp he⟩)
      hover y (hZ.2.2 _)
    simpa only [Nat.cast_zero, add_zero] using hd

end HodgeAtoms.Stack
