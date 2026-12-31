module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.object_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.family_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.chart_map_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_chart_object
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.chart_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Once the local coarse spaces have been glued, the stack map and the local cartesian
compatibilities descend to the glued algebraic space. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_map_and_lifts"]
theorem glue_wellNighAffine_coarseSpaces_mapAndLifts (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i, IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) (v i))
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
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M' : AlgSpace.{u})
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCovM : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (hGlue : ∀ (i j : I) (T : Scheme.{u}) (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩)
      (uⱼ : T ⟶ U j),
      (g i).hom.app (op T) (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (g j).hom.app (op T) uⱼ ↔
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) :
    ∃ π' : StackInGroupoids.Hom X (ofAlgSpace M'),
      (∀ i,
        let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
          HodgeAtoms.Stack.ofPresheafHom (g i).hom
        letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
          Pseudofunctor.StrongTrans.homCategory
        ∃ comm : (f i).vcomp π' ≅ (w i).vcomp gSt,
          (∀ (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
            pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
            ∃ z : (W i).toSchPseudofunctor.obj ⟨op L⟩,
              ∃ _e : ((f i).app ⟨op L⟩).toFunctor.obj z ≅ y,
              pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z) = uᵢ)) := by
  have _ := hX
  have _ := hW
  have _ := hV
  have _ := hv
  have _ := hU
  have _ := hw_init
  have _ := hEt
  have _ := hCovM
  -- If f_i(z) ≅ f_j(z'), the "if" half of hGlue forces g_i(w_i(z)) = g_j(w_j(z')).
  have hAgree :
      ∀ (i j : I) (T : Scheme.{u})
        (z : (W i).toSchPseudofunctor.obj ⟨op T⟩)
        (z' : (W j).toSchPseudofunctor.obj ⟨op T⟩)
        (e : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
          ((f j).app ⟨op T⟩).toFunctor.obj z'),
        (g i).hom.app (op T)
            (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z)) =
          (g j).hom.app (op T)
            (pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z')) := by
    intro i j T z z' e
    exact (hGlue i j T z
        (pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj z'))).mpr
      ⟨z', e, rfl⟩
  have hCov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (stackPointsMap (f i)) := by
    intro x
    obtain ⟨i, p, hp⟩ := hf_cov x
    refine ⟨i, p, ?_⟩
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, z⟩ := a
      rw [stackPointsMap_mk]
      exact ((Classical.choose_spec (stackPoints_map_continuous (f i))).2
        ⟨S, hS, z⟩).symm.trans hp
  have hObj := glue_wellNighAffine_coarseSpaces_objectLift X W f hf_et hCov
  have hPt := glue_wellNighAffine_coarseSpaces_chartMapPoint U w M' g
  let ψ : ∀ i, StackInGroupoids.Hom (W i) (ofAlgSpace M') :=
    fun i => (w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (g i).hom)
  have hAgreeψ :
      ∀ (i j : I) (T : Scheme.{u})
        (z : (W i).toSchPseudofunctor.obj ⟨op T⟩)
        (z' : (W j).toSchPseudofunctor.obj ⟨op T⟩)
        (e : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
          ((f j).app ⟨op T⟩).toFunctor.obj z'),
        pt M'.obj (((ψ i).app ⟨op T⟩).toFunctor.obj z) =
          pt M'.obj (((ψ j).app ⟨op T⟩).toFunctor.obj z') := by
    intro i j T z z' e
    have hψi : ψ i = (w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (g i).hom) := rfl
    have hψj : ψ j = (w j).vcomp (HodgeAtoms.Stack.ofPresheafHom (g j).hom) := rfl
    rw [hψi, hψj, hPt i T z, hPt j T z']
    exact hAgree i j T z z' e
  have hDesc := glue_wellNighAffine_coarseSpaces_familyDescent X W f hObj M' ψ hAgreeψ
  have hLocal := glue_wellNighAffine_coarseSpaces_localChartObject X W f hObj U w M' g hGlue
    hDesc.choose hDesc.choose_spec
  have hv' : ∀ i, IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hv i
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, Z, T', p, hp, ⟨e⟩⟩ := h3 T t
    obtain ⟨⟨⟨hfin, hflat⟩, hlfp⟩, hsurj⟩ := hp
    haveI : IsIso e.hom.left := Arrow.isIso_left e.hom
    haveI : IsIso e.hom.right := Arrow.isIso_right e.hom
    let r : T' ⟶ T := yoneda.preimage e.hom.right
    have hr : yoneda.map r = e.hom.right := Functor.map_preimage yoneda e.hom.right
    haveI : IsIso r := by
      refine ⟨⟨yoneda.preimage e.inv.right, ?_, ?_⟩⟩
      · apply yoneda.map_injective
        simp [hr]
      · apply yoneda.map_injective
        simp [hr]
    refine ⟨R, Z, asIso e.hom.left, p ≫ r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [asIso_hom, Functor.map_comp, hr]
      exact e.hom.w
    · haveI := hfin
      infer_instance
    · haveI := hflat
      infer_instance
    · haveI := hlfp
      infer_instance
    · haveI := hsurj
      infer_instance
  have hCompare : ∀ (i : I) (T : Scheme.{u})
      (z z' : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z') →
      ∀ (e : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
          ((f i).app ⟨op T⟩).toFunctor.obj z'),
        ∃! d : z ≅ z',
          (((f i).app ⟨op T⟩).toFunctor.map d.hom) = e.hom := by
    intro i T z z' hpt e
    obtain ⟨γ, hγα, -⟩ := glueWellNighAffine_localComparison_full X hX (W i) (hW i)
      (V i) (hV i) (v i) (hv' i) (f i) (hf_et i) (hf_sep i) (hf_stab i)
      (U i) (hU i) (w i) (hw_init i) (op T) z z' e.hom (homOfEq (yoneda.obj (U i)) hpt)
    refine ⟨asIso γ, by simpa using hγα, ?_⟩
    intro d hd
    have hbij := (isStabilizerPreserving_iff (f i)).mp (hf_stab i) T z
    have hauto : ((f i).app ⟨op T⟩).toFunctor.map (d.hom ≫ inv γ) = 𝟙 _ := by
      simp [hd, hγα]
    have hid : d.hom ≫ inv γ = 𝟙 z :=
      hbij.1 (hauto.trans (((f i).app ⟨op T⟩).toFunctor.map_id z).symm)
    have hcancel := congrArg (fun δ : z ⟶ z => δ ≫ γ) hid
    have hdγ : d.hom = γ := by simpa using hcancel
    apply Iso.ext
    simpa using hdγ
  refine ⟨hDesc.choose, ?_⟩
  intro i
  refine ⟨Classical.choice (hDesc.choose_spec i), ?_⟩
  intro L y uᵢ hpt
  exact glue_wellNighAffine_coarseSpaces_chartLifts X W f hf_et hf_sep hf_stab U w hCompare M' g hGlue
    hDesc.choose hDesc.choose_spec hLocal i L y uᵢ hpt

end HodgeAtoms.Stack
