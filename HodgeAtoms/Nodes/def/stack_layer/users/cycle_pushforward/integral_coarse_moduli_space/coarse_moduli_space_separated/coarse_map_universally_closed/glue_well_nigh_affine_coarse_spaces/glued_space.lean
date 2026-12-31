module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_quotient
import TauCeti.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Let an algebraic stack receive a jointly surjective family of étale, separated,
  stabilizer-preserving maps from well-nigh affine algebraic stacks, each with an affine scheme
  initial among its maps to algebraic spaces. Their affine schemes map étale and jointly
  surjectively to a common algebraic space. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace (X : StackInGroupoids.{u})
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
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (f i))))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (M' : AlgSpace.{u}) (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'),
      (∀ i, MorphismProperty.presheaf @Etale (g i).hom) ∧
      (∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom)) ∧
      (∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (g i).hom.app (op T)
            (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (g j).hom.app (op T) uⱼ ↔
          ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
            (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
              ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
            pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) := by
  obtain ⟨R, s, t, hRel, hRelation⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init
  obtain ⟨M', g, hg_etale, hg_cover, hR_kernel⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_quotient U R s t hRel
  have h_kernel :
      ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (g i).hom.app (op T)
            (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (g j).hom.app (op T) uⱼ ↔
          ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
            (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
              ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
            pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ := by
    intro i j T zᵢ uⱼ
    have hOverlap := hRelation i j T zᵢ uⱼ
    rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff] at hOverlap
    exact (hR_kernel i j T
      (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) uⱼ).trans
      hOverlap
  exact ⟨M', g, hg_etale, hg_cover, h_kernel⟩

end HodgeAtoms.Stack
