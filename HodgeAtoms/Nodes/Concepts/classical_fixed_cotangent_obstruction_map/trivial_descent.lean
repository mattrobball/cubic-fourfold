module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_scheme_action
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.catHom_eq_of_pt
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The morphism from the action product of the split torus `T` with an fppf stack `F` over `S`
to the action product with the stack of `S`, equivariant for the trivial actions: it is the map
`T ×_S F → T ×_S h_S` induced by the first projection and by the structure map of `F`. -/
noncomputable def trivialCotangentEquivariantMorphism {S : Scheme.{u}} (r : ℕ)
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    EquivariantDmStackMorphism
      (StackOver.ofSlice F.val F.property.1 F.property.2).X (schemeStack S)
      (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
      (𝟙 (schemeStack S).toSchPseudofunctor)
      (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (trivialSchemeStackGroupAction (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let G := T.X
  let F' : StackOver S := StackOver.ofSlice F.val F.property.1 F.property.2
  have hcell : Pseudofunctor.StrongTrans.vcomp (actFst (G := G) F'.toBase) groupToBase =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (Stack.groupSchemeActionProjectionPseudofunctor G F') F'.toBase)
        (𝟙 (schemeStack S).toSchPseudofunctor) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  have overBase : Pseudofunctor.StrongTrans.vcomp F'.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) = F'.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    rfl
  let onProduct : StackInGroupoids.Hom
      (Stack.groupSchemeActionProduct G F').X
      (Stack.groupSchemeActionProduct G ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X :=
    schemeStackPullbackPair (f := groupToBase (G := G))
      (g := 𝟙 (schemeStack S).toSchPseudofunctor)
      (actFst (G := G) F'.toBase)
      (Pseudofunctor.StrongTrans.vcomp
        (Stack.groupSchemeActionProjectionPseudofunctor G F') F'.toBase)
      hcell
  have onProduct_fst : Pseudofunctor.StrongTrans.vcomp onProduct (actFst (G := G)
      (𝟙 (schemeStack S).toSchPseudofunctor)) = actFst (G := G) F'.toBase :=
    schemeStackPullbackPair_fst _ _ hcell
  have onProduct_snd : Pseudofunctor.StrongTrans.vcomp onProduct
      (Stack.groupSchemeActionProjectionPseudofunctor G
        ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) =
      Pseudofunctor.StrongTrans.vcomp
        (Stack.groupSchemeActionProjectionPseudofunctor G F') F'.toBase :=
    schemeStackPullbackPair_snd _ _ hcell
  have smul_hom : Pseudofunctor.StrongTrans.vcomp
      (trivialDmStackGroupAction T F).smul F'.toBase =
      Pseudofunctor.StrongTrans.vcomp onProduct
        (trivialSchemeStackGroupAction (S := S) (G := G)).smul := by
    rw [trivialDmStackGroupAction_smul_eq_proj, trivialSchemeStackGroupAction_smul_eq_proj]
    exact (schemeStackPullbackPair_snd _ _ hcell).symm
  refine {
    overBase := overBase
    onProduct := onProduct
    onProduct_fst := onProduct_fst
    onProduct_snd := onProduct_snd
    smul_hom := smul_hom }

/-- The presentation of the split torus action product with the trivial torus action on `F`,
from a smooth atlas of the target action product with the stack of `S`. -/
noncomputable def trivialCotangentProductPresentation {S : Scheme.{u}} (r : ℕ)
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X) :
    RelativeDmCotangentPresentation (trivialCotangentEquivariantMorphism r F).onProduct :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let F' : StackOver S := StackOver.ofSlice F.val F.property.1 F.property.2
  let B : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let hTB := groupSchemeActionProduct_isDeligneMumford T B (Stack.schemeStack_isDeligneMumford S)
  RelativeDmCotangentPresentation.ofSmoothAtlas
    (groupSchemeActionProduct_isDeligneMumford T F' hF) hTB.isAlgebraicStack
    hTB.isAlgebraicStack.nonempty_smoothAtlas.some

/-- The quasi-coherent action-groupoid descent on the full relative cotangent complex of an
fppf stack `F` over `S` with its trivial split torus action, with coefficients in the trivial
torus action on the base stack of `S`. It is the descent produced by
`dmCotangentTorusLinearizationLaws` applied to `trivialCotangentEquivariantMorphism`:
`HodgeAtoms.dmCotangentActionDescent` is not reducible across modules, so this is the
same construction exposed for `rfl`-level reasoning. -/
noncomputable def cotangentTrivialDescent {S : Scheme.{u}} (r : ℕ)
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (C : RelativeDmCotangentPresentation (StackOver.ofSlice F.val F.property.1
F.property.2).toBase) :
    EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (C.cotangentObject hF (Stack.schemeStack_isDeligneMumford S).isAlgebraicStack)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice F.val F.property.1 F.property.2) hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice F.val F.property.1 F.property.2) hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory _) :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let F' : StackOver S := StackOver.ofSlice F.val F.property.1 F.property.2
  let B : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let hBase : IsAlgebraicStack B.X :=
    (Stack.schemeStack_isDeligneMumford S).isAlgebraicStack
  let hGX := groupSchemeActionProduct_isDeligneMumford T F' hF
  let hGY : IsAlgebraicStack (groupSchemeActionProduct T.X B).X :=
    (groupSchemeActionProduct_isDeligneMumford T B
      (Stack.schemeStack_isDeligneMumford S)).isAlgebraicStack
  (dmCotangentTorusLinearizationLaws (trivialCotangentEquivariantMorphism r F) hF hBase hGX hGY C
    (trivialCotangentProductPresentation r F hF) (splitTorusOver_flat S (ULift.{u} (Fin r)))
    (groupSchemeActionTriple_isDeligneMumford T F' hF)).choose

end HodgeAtoms
