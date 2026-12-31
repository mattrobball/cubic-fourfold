module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_lifted_equality
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_etale_base_descent
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Local moduli maps induced by one morphism out of `X` agree on pairwise overlaps. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap"]
theorem glueWellNighAffine_localOverlap (X : StackInGroupoids.{u})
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
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M' : AlgSpace.{u})
    (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hLocal : ∀ i,
      let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
        HodgeAtoms.Stack.ofPresheafHom (g i).hom
      letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
        Pseudofunctor.StrongTrans.homCategory
      ∃ comm : (f i).vcomp π' ≅ (w i).vcomp gSt,
        (∀ (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
          pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
          ∃ z : (W i).toSchPseudofunctor.obj ⟨op L⟩,
            ∃ _e : ((f i).app ⟨op L⟩).toFunctor.obj z ≅ y,
            pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z) = uᵢ))
    (hcart : ∀ i, IsTwoCartesian (f i) (w i) π'
      (HodgeAtoms.Stack.ofPresheafHom (g i).hom))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A))
    (d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A)
    (hμ : ∀ i,
      letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace A)) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (d i).hom))
        ((f i).vcomp h)))
    (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j)
    (hgj : (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ) :
    (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ := by
  classical
  -- The comparison morphism `qi : V i ⟶ U i` supplied by
  -- `wellNighAffine_coarse_mod_map`, after converting `hv i` from the
  -- `MorphismProperty.map` form to a scheme representative at every point map.
  have hconv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    intro T t
    obtain ⟨R, hR⟩ := (hv i).2.2 T t
    obtain ⟨X', Y', f', hf', ⟨φ⟩⟩ := hR
    have hfin : IsFinite f' := hf'.1.1.1
    have hflat : Flat f' := hf'.1.1.2
    have hlfp : LocallyOfFinitePresentation f' := hf'.1.2
    have hsurj : Surjective f' := hf'.2
    haveI : IsIso φ.hom.left := by infer_instance
    haveI : IsIso φ.hom.right := by infer_instance
    let r : Y' ⟶ T := CategoryTheory.Yoneda.fullyFaithful.preimage φ.hom.right
    have hr : yoneda.map r = φ.hom.right :=
      CategoryTheory.Yoneda.fullyFaithful.map_preimage _
    haveI : IsIso (yoneda.map r) := by rw [hr]; infer_instance
    haveI : IsIso r := CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map r
    refine ⟨R, X', asIso φ.hom.left, f' ≫ r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [yoneda.map_comp, hr]
      exact φ.hom.w
    · haveI := hfin; infer_instance
    · haveI := hflat; infer_instance
    · haveI := hlfp; infer_instance
    · haveI := hsurj; infer_instance
  obtain ⟨qi, hqi_int, hqi_surj, hqi_inj, hqi_mod⟩ :=
    wellNighAffine_coarse_mod_map (W := (⟨W i, w i⟩ : StackOver (U i))) (hW i)
      (V i) (hV i) (v i) hconv (U i) (w i) (hw_init i)
  letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
    Pseudofunctor.StrongTrans.homCategory
  obtain ⟨comm_i, -⟩ := hLocal i
  obtain ⟨-, hliftj⟩ := hLocal j
  have hπi : ∀ (T : Scheme.{u}) (z : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt M'.obj (((π').app ⟨op T⟩).toFunctor.obj (((f i).app ⟨op T⟩).toFunctor.obj z)) =
        (g i).hom.app (op T)
          (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z)) := by
    intro T z
    have h1 := hom_eq M'.obj ((comm_i.hom.as.app ⟨op T⟩).toNatTrans.app z)
    exact h1
  -- The two overlap maps out of the fibre product presheaf of `U i` and `U j`
  -- over `M'`, and their agreement at points lifting through `qi`.
  set F : SchemePresheaf.{u} := pullback (g i).hom (g j).hom with hFdef
  have hFalg : IsAlgebraicSpace F :=
    isAlgebraicSpace_pullback _ _ (IsAlgebraicSpace.yoneda_obj _)
      (IsAlgebraicSpace.yoneda_obj _) M'.property
  have hφet : MorphismProperty.presheaf @Etale (pullback.fst (g i).hom (g j).hom) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (@Etale : MorphismProperty Scheme.{u})).of_isPullback
      (IsPullback.of_hasPullback (g i).hom (g j).hom).flip (hEt j)
  set α : F ⟶ A.obj := pullback.fst (g i).hom (g j).hom ≫ (d i).hom with hαdef
  set β : F ⟶ A.obj := pullback.snd (g i).hom (g j).hom ≫ (d j).hom with hβdef
  have hαβ : α = β :=
    glueWellNighAffine_localOverlap_etaleBaseDescent A (U i) (V i) (hU i) (hV i) qi
      hqi_int hqi_surj hqi_inj hFalg _ hφet α β (by
      intro T x vT hx
      have hgjT : (g i).hom.app (op T)
            ((pullback.fst (g i).hom (g j).hom).app (op T) x) =
          (g j).hom.app (op T)
            ((pullback.snd (g i).hom (g j).hom).app (op T) x) :=
        congrArg (fun γ : F ⟶ M'.obj => γ.app (op T) x)
          (pullback.condition (f := (g i).hom) (g := (g j).hom))
      exact glueWellNighAffine_localOverlap_liftedEquality X (W i) (W j) (f i) (f j)
        (U i) (U j) (w i) (w j) (V i) (v i) qi hqi_mod M' π' (g i) (g j) hπi hliftj
        A h (d i) (d j) (hμ i) (hμ j) T _ _ vT hgjT hx.symm)
  -- Evaluate at the point of `F` over `L` cut out by `uᵢ` and `uⱼ`.
  have hcone : yoneda.map uᵢ ≫ (g i).hom = yoneda.map uⱼ ≫ (g j).hom := by
    ext ⟨T⟩ f
    show (g i).hom.app (op T) (f ≫ uᵢ) = (g j).hom.app (op T) (f ≫ uⱼ)
    have hi : (g i).hom.app (op T) (f ≫ uᵢ) =
        M'.obj.map f.op ((g i).hom.app (op L) uᵢ) :=
      (g i).hom.naturality_apply f.op uᵢ
    have hj : (g j).hom.app (op T) (f ≫ uⱼ) =
        M'.obj.map f.op ((g j).hom.app (op L) uⱼ) :=
      (g j).hom.naturality_apply f.op uⱼ
    rw [hi, hj, hgj]
  set tL : F.obj (op L) :=
    (pullback.lift (yoneda.map uᵢ) (yoneda.map uⱼ) hcone).app (op L) (𝟙 L) with htLdef
  have hval := congrArg (fun γ : F ⟶ A.obj => γ.app (op L) tL) hαβ
  have hfst : (pullback.fst (g i).hom (g j).hom).app (op L) tL = uᵢ :=
    congrArg (fun γ : yoneda.obj L ⟶ yoneda.obj (U i) => γ.app (op L) (𝟙 L))
      (pullback.lift_fst (yoneda.map uᵢ) (yoneda.map uⱼ) hcone)
  have hsnd : (pullback.snd (g i).hom (g j).hom).app (op L) tL = uⱼ :=
    congrArg (fun γ : yoneda.obj L ⟶ yoneda.obj (U j) => γ.app (op L) (𝟙 L))
      (pullback.lift_snd (yoneda.map uᵢ) (yoneda.map uⱼ) hcone)
  rw [← hfst, ← hsnd]
  exact hval

end HodgeAtoms.Stack
