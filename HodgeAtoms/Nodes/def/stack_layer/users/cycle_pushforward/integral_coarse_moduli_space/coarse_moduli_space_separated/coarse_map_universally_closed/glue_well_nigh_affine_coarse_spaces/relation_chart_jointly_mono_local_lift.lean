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
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_common_extension
import TauCeti.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Geometric-point lift of two maps into the pairwise coarse scheme through the initial
morphism `c` from the double chart: for two geometric points of `M i j` (maps from the
spectrum of an algebraically closed field `K`), after a morphism `ι` from the spectrum of a
further algebraically closed field `L`, both pullbacks are points of `M i j` coming from
objects of the double chart `W i x_X W j` over `Spec L`. No etale-local lift over an
arbitrary scheme is asserted: a coarse-space morphism need not admit etale-local lifts of
scheme-valued points (in characteristic `p`, `[A^1/μ_p] → A^1` sends `x` to `x^p`, and the
identity of `A^1` does not lift etale-locally near `0`). The coarse point of the double
chart over a geometric point of `M i j` comes from a double-chart object after a field
extension (Stacks Project, Theorem 106.13.9, Tag 0DUT). Route: a scheme presentation `P` of
the double chart with surjective `q : P ⟶ M i j` compatible with `c` (the presentation
child), a geometric point lift along `q`, and a common algebraically closed extension for
the two points (the common-extension child). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift (X : StackInGroupoids.{u})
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
    ∀ (i j : I) (K : Type u) [Field K] [IsAlgClosed K]
      (r s : Spec (CommRingCat.of K) ⟶ M i j),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (y y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj
            ⟨op (Spec (CommRingCat.of L))⟩),
          pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) = ι ≫ r ∧
          pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y') = ι ≫ s := by
  classical
  intro i j K instK instAlgK r s
  obtain ⟨P, d, q, hqsurj, hmod⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation X hX W hW V hV v hv f
      hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j
  have hsingle : ∀ (K0 : Type u) [Field K0] [IsAlgClosed K0]
      (r0 : Spec (CommRingCat.of K0) ⟶ M i j),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K0))
          (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj
            ⟨op (Spec (CommRingCat.of L))⟩),
          pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) = ι ≫ r0 := by
    intro K0 instKF instKAlg r0
    letI := instKF
    letI := instKAlg
    haveI := hqsurj
    obtain ⟨L, instFL, instAlgL, instAlgKL, y0, hy0⟩ :=
      q.exists_comp_eq_specMap_comp_of_surjective r0
    letI := instFL
    letI := instAlgL
    letI := instAlgKL
    let t0 : (schemeStack P).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map y0)).app
        ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of L)))))
    have hpt_t0 : pt (yoneda.obj P) t0 = y0 := by
      show (𝟙 (Spec (CommRingCat.of L))) ≫ y0 = y0
      exact Category.id_comp y0
    refine ⟨L, instFL, instAlgL, Spec.map (CommRingCat.ofHom (algebraMap K0 L)),
      ((d.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0), ?_⟩
    obtain ⟨μ⟩ := hmod
    have hptmod : pt (yoneda.obj (M i j))
        ((((d.vcomp (c i j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
        pt (yoneda.obj (M i j))
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
            ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) :=
      hom_eq (yoneda.obj (M i j)) ((μ.app ⟨op (Spec (CommRingCat.of L))⟩).toNatTrans.app t0)
    have hright : pt (yoneda.obj (M i j))
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) = y0 ≫ q := by
      have h := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map q) t0
      have h' : Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of L))) t0 = y0 :=
        hpt_t0
      rw [h'] at h
      exact h
    have hleft : ((((d.vcomp (c i j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
        (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((d.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0))) := rfl
    rw [hleft] at hptmod
    exact hptmod.trans (hright.trans hy0)
  obtain ⟨L1, instF1, instAlg1, ι1, y1, hy1⟩ := hsingle K r
  obtain ⟨L2, instF2, instAlg2, ι2, y2, hy2⟩ := hsingle K s
  obtain ⟨L, instFL, instAlgL, a, b, hab⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_commonExtension K L1 L2 ι1 ι2
  letI := instFL
  letI := instAlgL
  refine ⟨L, instFL, instAlgL, a ≫ ι1,
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map a.op.toLoc).toFunctor.obj y1,
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map b.op.toLoc).toFunctor.obj y2, ?_, ?_⟩
  · have hnat : pt (yoneda.obj (M i j))
        ((((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map a.op.toLoc).toFunctor.obj
            y1))) =
        pt (yoneda.obj (M i j))
          ((((schemeStack (M i j)).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
            (((c i j).app ⟨op (Spec (CommRingCat.of L1))⟩).toFunctor.obj y1))) :=
      hom_eq (yoneda.obj (M i j)) (((c i j).naturalityObjIso a.op.toLoc y1).hom)
    have hmap : pt (yoneda.obj (M i j))
        ((((schemeStack (M i j)).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
          (((c i j).app ⟨op (Spec (CommRingCat.of L1))⟩).toFunctor.obj y1))) =
        a ≫ pt (yoneda.obj (M i j))
          (((c i j).app ⟨op (Spec (CommRingCat.of L1))⟩).toFunctor.obj y1) := by
      have h := pt_map (yoneda.obj (M i j)) a
        (((c i j).app ⟨op (Spec (CommRingCat.of L1))⟩).toFunctor.obj y1)
      rwa [yoneda_obj_map] at h
    exact hnat.trans (hmap.trans
      ((congrArg (fun t => a ≫ t) hy1).trans (Category.assoc a ι1 r).symm))
  · have hnat : pt (yoneda.obj (M i j))
        ((((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map b.op.toLoc).toFunctor.obj
            y2))) =
        pt (yoneda.obj (M i j))
          ((((schemeStack (M i j)).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            (((c i j).app ⟨op (Spec (CommRingCat.of L2))⟩).toFunctor.obj y2))) :=
      hom_eq (yoneda.obj (M i j)) (((c i j).naturalityObjIso b.op.toLoc y2).hom)
    have hmap : pt (yoneda.obj (M i j))
        ((((schemeStack (M i j)).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          (((c i j).app ⟨op (Spec (CommRingCat.of L2))⟩).toFunctor.obj y2))) =
        b ≫ pt (yoneda.obj (M i j))
          (((c i j).app ⟨op (Spec (CommRingCat.of L2))⟩).toFunctor.obj y2) := by
      have h := pt_map (yoneda.obj (M i j)) b
        (((c i j).app ⟨op (Spec (CommRingCat.of L2))⟩).toFunctor.obj y2)
      rwa [yoneda_obj_map] at h
    exact hnat.trans (hmap.trans ((congrArg (fun t => b ≫ t) hy2).trans
      ((Category.assoc b ι2 s).symm.trans (congrArg (fun t => t ≫ s) hab.symm))))

end HodgeAtoms.Stack
