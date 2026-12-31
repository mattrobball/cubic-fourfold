module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_affine_factor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level descent along the pulled-back presentation in the affine base change step:
in the situation of the relation-chart step, given the initial pairwise chart map for
`(i, j)`, an affine scheme `B` and an etale morphism `b : B -> M i j`, and given the pulled-back
presentation `vS : h_P ->` the 2-fibre product of the double chart and `B` over `M i j` with
`p1 : P -> B` and relation groupoid data `G` for `vS`, the morphism `p1` is a categorical
quotient of the source and target morphisms of `G` in the category of affine schemes: every
morphism `ψ : P -> Z` to an affine scheme coequalizing source and target descends uniquely
along `p1` to a morphism `B -> Z`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ)
    {i j : I}
    {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ M i j} (_hb : Etale b)
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (_hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : Scheme.{u}) (hP : IsAffine P) (p1 : P ⟶ B)
    (vS : StackInGroupoids.Hom (schemeStack P)
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
    (hFalg : IsAlgebraicStack
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
    (hvS : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T)
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))),
      ∃ (R : SpaceRep vS t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hp1mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (Rrep : SpaceRep vS vS) (R : Scheme.{u}) (hR : IsAffine R)
    (ε : yoneda.obj R ≅ Rrep.space) (G : AffineSchemeGroupoid P R)
    (ht_id : ε.hom ≫ Rrep.toBase = yoneda.map G.target)
    (hs_id : ε.hom ≫ Rrep.toSource = yoneda.map G.source)
    (hsFin : IsFinite G.source) (hsFlat : Flat G.source)
    (hsLfp : LocallyOfFinitePresentation G.source) (hsSurj : Surjective G.source)
    (htFin : IsFinite G.target) (htFlat : Flat G.target)
    (htLfp : LocallyOfFinitePresentation G.target) (htSurj : Surjective G.target)
    (Z : Scheme.{u}) (hZ : IsAffine Z) (ψ : P ⟶ Z)
    (hψ : G.source ≫ ψ = G.target ≫ ψ) :
    ∃! e : B ⟶ Z, p1 ≫ e = ψ := by
  haveI : IsAffine B := _hB
  haveI : IsAffine P := hP
  haveI : IsAffine Z := hZ
  haveI : IsAffine R := hR
  obtain ⟨hinj, hrange⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      _hB _hb ψij _hψij_init P hP p1 vS hFalg hvS hp1mod Rrep R hR ε G
      ht_id hs_id hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj
  exact glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_affineFactor
    G.source G.target p1 ψ hψ hinj hrange

end HodgeAtoms.Stack
