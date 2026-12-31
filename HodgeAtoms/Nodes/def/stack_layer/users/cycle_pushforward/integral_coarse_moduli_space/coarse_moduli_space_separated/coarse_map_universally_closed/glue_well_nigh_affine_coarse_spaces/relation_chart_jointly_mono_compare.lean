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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare_etale_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_geometric_diagonal

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Comparison of double-chart objects over the pairwise coarse scheme: two objects of the
double chart `W i x_X W j` over a scheme whose two chart components have the same coarse
points in `U i` and in `U j` have the same image point in `M i j`. After a finite flat cover the
components become isomorphic (coarse points identify isomorphism classes finite-flat-locally); the
isomorphisms are compatible in `X` because the chart maps are separated and
stabilizer-preserving, so the double-chart objects become isomorphic after the cover and
their images under the initial morphism `c` agree; equality of the maps into `M i j` then
descends along the cover. This is the separatedness input of Stacks Project, Theorem
106.13.9 (Tag 0DUT). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_compare"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare (X : StackInGroupoids.{u})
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
    (c : ∀ i j, Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hEt : ∀ i j, Etale (mi i j) ∧ Etale (mj i j))
    (hInit : ∀ i j (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c i j).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (hTriI : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hTriJ : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j)))) :
    ∀ (i j : I) (S : Scheme.{u})
      (y y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y') →
      pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y') →
      pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y') := by
  intro i j S y y' hi hj
  set a : S ⟶ M i j := pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y)
  set b : S ⟶ M i j := pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y')
  have hptI : ∀ (t : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj t) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj t) ≫ mi i j := by
    intro t
    obtain ⟨μ⟩ := hTriI i j
    have hpt : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj t) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj t) :=
      hom_eq (yoneda.obj (U i)) ((μ.app ⟨op S⟩).toNatTrans.app t)
    have hleft : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj t) =
        (AlgSpace.ofScheme.map (mi i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj t)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mi i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj t)
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hpt.symm.trans hleft
  have hai : a ≫ mi i j = b ≫ mi i j := by
    rw [← hptI y, ← hptI y', hi]
  refine glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_geometricDiagonal
    (mi i j) (hEt i j).1 a b hai ?_
  intro K _ _ t
  refine ⟨K, inferInstance, inferInstance, 𝟙 (Spec (CommRingCat.of K)), ?_⟩
  simp only [Category.id_comp]
  let yK := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
    t.op.toLoc).toFunctor.obj y
  let y'K := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
    t.op.toLoc).toFunctor.obj y'
  have hiK : pt (yoneda.obj (U i))
        ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
            (w i)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK) =
      pt (yoneda.obj (U i))
        ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
            (w i)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y'K) := by
    have key : ∀ (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
        pt (yoneda.obj (U i))
            (((w i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
                t.op.toLoc).toFunctor.obj s).fst) =
          t ≫ pt (yoneda.obj (U i))
            ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
                (w i)).app ⟨op S⟩).toFunctor.obj s) :=
      fun s => hom_eq (yoneda.obj (U i))
        (((w i).naturality t.op.toLoc).hom.toNatTrans.app s.fst)
    change pt (yoneda.obj (U i))
        (((w i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK.fst) =
      pt (yoneda.obj (U i))
        (((w i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y'K.fst)
    rw [key y, key y', hi]
  have hjK : pt (yoneda.obj (U j))
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
            (w j)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK) =
      pt (yoneda.obj (U j))
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
            (w j)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y'K) := by
    have key : ∀ (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
        pt (yoneda.obj (U j))
            (((w j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
                t.op.toLoc).toFunctor.obj s).snd) =
          t ≫ pt (yoneda.obj (U j))
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
                (w j)).app ⟨op S⟩).toFunctor.obj s) :=
      fun s => hom_eq (yoneda.obj (U j))
        (((w j).naturality t.op.toLoc).hom.toNatTrans.app s.snd)
    change pt (yoneda.obj (U j))
        (((w j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK.snd) =
      pt (yoneda.obj (U j))
        (((w j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y'K.snd)
    rw [key y, key y', hj]
  obtain ⟨γ⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_etaleIso X hX W hW V
      hV v hv f hf_et hf_sep hf_stab U hU w hw_init i j K yK y'K hiK hjK
  have hptK : pt (yoneda.obj (M i j))
        (((c i j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK) =
      pt (yoneda.obj (M i j))
        (((c i j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y'K) :=
    hom_eq (yoneda.obj (M i j))
      (((c i j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map γ.hom)
  have hpy : ∀ (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (M i j))
          (((c i j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
              t.op.toLoc).toFunctor.obj s)) =
        t ≫ pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj s) :=
    fun s => hom_eq (yoneda.obj (M i j))
      (((c i j).naturality t.op.toLoc).hom.toNatTrans.app s)
  rw [hpy y, hpy y'] at hptK
  exact hptK

end HodgeAtoms.Stack
