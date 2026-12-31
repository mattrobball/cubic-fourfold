module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_hom_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map from the quotient scheme of a good pair to `BT` classifying its torsor is
representable by algebraic spaces and smooth. -/
@[blueprint "stable_pair_classifying_smooth"]
theorem EdidinGrahamStablePair.classifying_isRepresentableWith_smooth {K : Type u} [Field K]
    {t : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := K) t v d) :
    IsRepresentableWith (HoldsViaSome @Smooth) a.classifying.left := by
  have : AddGroup.FG (ULift.{u} (Fin t) →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Smooth (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t)))).hom :=
    TauCeti.GroupScheme.IsSplitTorus.smooth
      (TauCeti.GroupScheme.isSplitTorus_iff.mpr
        ⟨ULift.{u} (Fin t) →₀ ℤ, inferInstance, inferInstance, inferInstance,
          ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (ULift.{u} (Fin t) →₀ ℤ) K).symm⟩⟩)
  have hBT : IsAlgebraicStack
      (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X :=
    quotientStackByGroupScheme_isArtin _ _
  have hrep := algebraicSpaceHom_isRepresentable hBT
    (AlgSpace.ofScheme.obj a.pair.quotient.left) a.classifying.left
  refine ⟨hrep.1, hrep.2.1, fun T t' => ?_⟩
  obtain ⟨R, -⟩ := hrep.2.2 T t'
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  obtain ⟨U, b, hb⟩ := V.property.exists_etaleAtlas
  let p₀ : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace V) := HodgeAtoms.Stack.ofPresheafHom b
  have hp₀ := atlas_isRepresentable_public V b hb
  let e := R.bicategoricalEquivalence
  have hpE := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.1
  have hpS := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.2
  have hu := a.classifying_atlas_smooth t' _ hpE hpS
  refine ⟨R, ⟨U, b, hb⟩, ?_⟩
  change Smooth (yoneda.preimage (b ≫ R.toBase))
  refine (congrArg (fun q : yoneda.obj U ⟶ yoneda.obj T => Smooth (yoneda.preimage q)) ?_).mp hu
  ext d x
  exact (R.toBase_app d (b.app d x)).symm

end HodgeAtoms.Stack
