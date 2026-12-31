module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flatness and pure relative dimension descend along a 2-Cartesian square when the base map
is locally liftable. -/
theorem isFlat_and_pure_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom X A} {j : StackInGroupoids.Hom X Y}
    {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)))
    {d : ℕ} (hjflat : IsFlatMorphismDMStacks j)
    (hjpure : IsPureRelativeDimensionDMStacks j d) :
    IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f d := by
  refine ⟨isFlatMorphismDMStacks_of_isTwoCartesian_of_locallyLiftable hsq ht hjflat, ?_⟩
  intro T s
  refine ⟨?_, ?_⟩
  · exact exists_etale_atlas_of_isTwoCartesian_of_locallyLiftable hsq ht
      (fun W y => (hjpure W y).1) T s
  · intro U p hpE hpS
    exact pureRelativeDimension_atlas_of_isTwoCartesian_of_locallyLiftable hsq ht d hjpure T s U p
      hpE hpS

/-- A representable morphism of stacks that is representable with both étale and surjective
properties is locally liftable: every object of the target lifts after an étale surjective
base change. -/
theorem locallyLiftable_of_isRepresentableWith
    {Y B : StackInGroupoids.{u}} (t : StackInGroupoids.Hom Y B)
    (hE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((show SchPseudofunctor.{u} from StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)) := by
  intro T b
  let s : (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T B).inverse.obj b
  obtain ⟨R, hRE⟩ := hE.2.2 T s
  obtain ⟨R', hRS'⟩ := hS.2.2 T s
  have hRS : HoldsViaSome @Surjective R.toBase :=
    holdsViaSome_toBase_of_spaceRep_iso (R := R') (R' := R) hRS'
  obtain ⟨π, hπEt⟩ := (holdsViaSome_iff_exists R.toBase).mp hRE
  have hEvery : HoldsViaEvery @Surjective R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace R.toBase).mp hRS
  let W : Scheme.{u} := π.U
  let g : W ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hgEt : Etale g := hπEt
  have hgSurj : Surjective g := hEvery π
  have hgFlat : Flat g := by infer_instance
  have hgLfp : LocallyOfFinitePresentation g := by infer_instance
  let z : R.space.obj (op W) := π.a.app (op W) (𝟙 W)
  let c : CategoryTheory.Limits.CategoricalPullback
      (t.app ⟨op W⟩).toFunctor (s.app ⟨op W⟩).toFunctor := R.objOf z
  have hcsnd : c.snd.down.as = g := by
    have h1 := R.toBase_app (op W) z
    have h2 : R.toBase.app (op W) z =
        (π.a ≫ R.toBase).app (op W) (𝟙 W) := rfl
    have h3 : (π.a ≫ R.toBase).app (op W) (𝟙 W) = g := by
      have hpre : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      rw [← hpre]
      simp
    have h4 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W) c.snd = g := by
      rw [← h3]
      exact h1.symm
    have h5 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W) c.snd =
        c.snd.down.as := rfl
    exact h5 ▸ h4
  have hcsnd_eq : c.snd = (show (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨g⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W)).injective
    change c.snd.down.as = g
    exact hcsnd
  refine ⟨W, g, hgFlat, hgLfp, hgSurj, c.fst, ?_⟩
  refine ⟨c.iso ≪≫ eqToIso ?_⟩
  rw [hcsnd_eq]
  change (s.app ⟨op W⟩).toFunctor.obj ⟨⟨g⟩⟩ =
    (B.toSchPseudofunctor.map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b
  have hs : s = Pseudofunctor.yonedaPullbackObj.{u + 1} B.toSchPseudofunctor T b := rfl
  rw [hs]
  change (Pseudofunctor.yonedaPullbackApp.{u + 1} B.toSchPseudofunctor T b ⟨op W⟩).toFunctor.obj
      ⟨⟨g⟩⟩ =
    ((show SchPseudofunctor.{u} from B.toSchPseudofunctor).map
      (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b
  rfl

end HodgeAtoms.Stack
