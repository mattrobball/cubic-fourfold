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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_map

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Initiality of the pullback chart for the triple fibre product: in the situation of the
relation-chart step, the pullback of the two pairwise charts over the middle coarse scheme,
with the morphism from the triple fibre product given by the two pairwise coarse points, is
initial among morphisms from the triple fibre product to algebraic spaces, and its two
outer composites are the outer coarse points. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial (X : StackInGroupoids.{u})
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
          r ≫ mj i j = uⱼ) :
    ∀ i j k, ∃ C : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
        (schemeStack (pullback (mj i j) (mi j k))).toSchPseudofunctor,
      (∀ (A : AlgSpace.{u})
        (ψ : Pseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
          (ofAlgSpace A).toSchPseudofunctor),
        ∃! φ : AlgSpace.ofScheme.obj (pullback (mj i j) (mi j k)) ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (C.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k) ≫ mi i j)).hom))
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.snd (mj i j) (mi j k) ≫ mj j k)).hom))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          (w k)))) := by
  intro i j k
  obtain ⟨C, hC_i, hC_j, hC_k⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_map
      X W f U w M mi mj het hchar
      (pullback (mj i j) (mi j k)) (pullback.fst (mj i j) (mi j k)) (pullback.snd (mj i j) (mi j k))
      (fun T a b h => pullback.lift a b h)
      (fun T a b h => pullback.lift_fst a b h)
      (fun T a b h => pullback.lift_snd a b h)
      (fun h1 h2 => pullback.hom_ext h1 h2)
  obtain ⟨ψpair, hpair_init, hpair_i, hpair_j⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_pair
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar i j
  obtain ⟨e, hequiv, -, hesnd⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_equiv
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      ψpair hpair_i hpair_j C hC_i hC_j hC_k
  refine ⟨C, ?_, hC_i, hC_k⟩
  intro A ψ
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, ((e.app a).toFunctor).IsEquivalence := by
    intro a
    obtain ⟨T⟩ := a
    obtain ⟨S⟩ := T
    exact hequiv S
  let eqv := e.equivalenceOfIsEquivalence
  let θ := eqv.inv.vcomp ψ
  have hθψ : Nonempty (Pseudofunctor.StrongTrans.Modification (e.vcomp θ) ψ) := by
    apply modification_pointwise_iff.mpr
    intro T x
    have hunit := Pseudofunctor.ofPresheaf.eq_of_hom
      ((ψ.app ⟨op T⟩).toFunctor.map ((eqv.unit.hom.as.app ⟨op T⟩).toNatTrans.app x))
    exact hunit.symm
  obtain ⟨φ, hφmod, hφuniq⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      ψpair hpair_init A θ
  have hex : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ) := by
    apply modification_pointwise_iff.mpr
    intro T x
    have h1 := modification_pointwise_iff.mp hφmod T ((e.app ⟨op T⟩).toFunctor.obj x)
    have h2 := modification_pointwise_iff.mp hθψ T x
    obtain ⟨μs⟩ := hesnd
    have h3 := Pseudofunctor.ofPresheaf.eq_of_hom
      (((HodgeAtoms.Stack.ofPresheafHom φ.hom).app ⟨op T⟩).toFunctor.map
        ((μs.app ⟨op T⟩).toNatTrans.app x))
    exact h3.symm.trans (h1.trans h2)
  refine ⟨φ, hex, ?_⟩
  intro φ' hφ'
  have hθ' : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψpair
        (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ'.hom)) θ) := by
    apply modification_pointwise_iff.mpr
    intro T y
    haveI : ((e.app ⟨op T⟩).toFunctor).IsEquivalence := hequiv T
    obtain ⟨x, ⟨ε⟩⟩ := ((inferInstance : ((e.app ⟨op T⟩).toFunctor).EssSurj).mem_essImage y)
    have hε1 := Pseudofunctor.ofPresheaf.eq_of_hom
      ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψpair
        (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).app ⟨op T⟩).toFunctor.map ε.hom)
    have hε2 := Pseudofunctor.ofPresheaf.eq_of_hom
      ((θ.app ⟨op T⟩).toFunctor.map ε.hom)
    have h4 := modification_pointwise_iff.mp hφ' T x
    have h5 := modification_pointwise_iff.mp hθψ T x
    obtain ⟨μs⟩ := hesnd
    have h3 := Pseudofunctor.ofPresheaf.eq_of_hom
      (((HodgeAtoms.Stack.ofPresheafHom φ'.hom).app ⟨op T⟩).toFunctor.map
        ((μs.app ⟨op T⟩).toNatTrans.app x))
    exact hε1.symm.trans (h3.trans (h4.trans (h5.symm.trans hε2)))
  exact hφuniq φ' hθ'

end HodgeAtoms.Stack
