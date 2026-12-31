module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.deformationPullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.embedding_exists
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- A normal cone embedding induced by a conormal surjection exists again after a smooth Cartesian
base change of a closed immersion that already has some normal cone embedding in the bundle. -/
@[blueprint "induced_cone_embedding_pullback_exists"]
theorem exists_isInducedBy_of_smooth_base_change
    {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁}
    {s : ℕ} {F₀ X₀ : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)}
    (hbase : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f pZ pW w.left cell).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (hN : ∀ (x : F₀.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = s)
    (q₀ : StackConormalSurjection f N)
    (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N))
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : (show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ≫
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left))
    (hsq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w.left p.left q.left w₁.left sq).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hps : IsRepresentableWith (HoldsViaSome @Smooth) p.left)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    {pW₁ : StackInGroupoids.Hom W₁.X F₀} {pZ₁ : StackInGroupoids.Hom Z₁.X X₀}
    {cell₁ : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁)}
    (α : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from
        (q.left.vcomp pW)) ≅
      (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (β : (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from
        (p.left.vcomp pZ)) ≅
      (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁)) :
    ∃ G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s (stackFiniteLocallyFree_pullback pW₁ N),
      G₁.IsInducedBy pZ₁ cell₁ q₀ := by
  have hsqW : IsTwoCartesian q.left w₁.left w.left p.left :=
    isTwoCartesian_of_lift_isEquivalence q.left w₁.left w.left p.left sq hsq
  have hsqZ : IsTwoCartesian pW w.left f pZ :=
    isTwoCartesian_of_lift_isEquivalence pW w.left f pZ cell hbase
  have hw₁ : IsClosedImmersion w₁.left :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsqW)
        ((isClosedImmersion_iff_isRepresentableWith _).mp G.deformation.centreClosed))
  have h₁ : IsTwoCartesian pW₁ w₁.left f pZ₁ :=
    isTwoCartesian_of_iso_top_bot α β (isTwoCartesian_paste_left hsqZ hsqW rfl rfl)
  have hpZ₁ : IsRepresentableWith (HoldsViaSome @Smooth) pZ₁ :=
    isRepresentableWith_of_iso β (compositionRepresentableSmooth p.left pZ hps hpZ)
  obtain ⟨D₁⟩ := stackDeformationSpace_nonempty w₁ hw₁ hZ₁.1
  obtain ⟨hD₁, hpar₁, hprod₁, hflat₁, hdim₁, hcone₁⟩ :=
    deformationSpace_geometry_of_smooth_base_change p q hsqW hZ hZ₁ hps G.deformation D₁
      G.deformationFinite G.parameterFlat G.openProduct G.openFlat G.openDim
  exact exists_normalConeEmbedding_isInducedBy hW₁ hZ₁.1 cell₁ h₁ hw₁ hpZ₁ s N hN q₀ D₁ hD₁ hpar₁
    hprod₁ hflat₁ hdim₁ hcone₁

end HodgeAtoms.Stack
