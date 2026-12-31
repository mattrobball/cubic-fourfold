module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare_coarse_etale_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Geometric-point compatibility of double-chart objects: over the spectrum of an
algebraically closed field `K`, two objects of the double chart `W i ×_X W j` whose first
components have the same coarse point in `U i` and whose second components have the same
coarse point in `U j` are isomorphic over `Spec K`. The first components are isomorphic by
the single-chart coarse-point lemma, and the induced isomorphism in `X` lifts to the second
components by fullness of the chart comparison, giving an isomorphism of double-chart objects
(Stacks Project, Theorem 106.13.9, Tag 0DUT). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_compare_etale_iso"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_etaleIso
    (X : StackInGroupoids.{u})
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
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (i j : I) (K : Type u) [Field K] [IsAlgClosed K]
      (y y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj
        ⟨op (Spec (CommRingCat.of K))⟩),
      pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y') →
      pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y') →
      Nonempty (y ≅ y') := by
  intro i j K _ _ y y' hi hj
  obtain ⟨γi⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso
      (W i) (hW i) (V i) (hV i) (v i) (hv i) (U i) (hU i) (w i) (hw_init i) K y.fst y'.fst hi
  have hv' : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v j) :=
    ⟨(schemeStack (V j)).isGroupoid, (W j).isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, h⟩ := hv j T t
      exact ⟨R, Z, e, p, h⟩⟩
  obtain ⟨γj, hγα, -⟩ := glueWellNighAffine_localComparison_full X hX (W j) (hW j)
    (V j) (hV j) (v j) hv' (f j) (hf_et j) (hf_sep j) (hf_stab j)
    (U j) (hU j) (w j) (hw_init j) (op (Spec (CommRingCat.of K))) y.snd y'.snd
    (y.iso.inv ≫ ((f i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map γi.hom ≫ y'.iso.hom)
    (homOfEq (yoneda.obj (U j)) hj)
  have hw : ((f i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map γi.hom ≫ y'.iso.hom =
      y.iso.hom ≫ ((f j).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map γj := by
    rw [hγα]
    simp only [Iso.hom_inv_id_assoc]
  exact ⟨CategoricalPullback.mkIso γi (asIso γj) hw⟩

end HodgeAtoms.Stack
