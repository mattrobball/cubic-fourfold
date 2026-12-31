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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_coarse
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover
import TauCeti.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Geometric points of the pairwise coarse scheme come from the double chart after a field
extension: in the setting of
`glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation` (the same
hypotheses), for every algebraically closed field `K` and every `r : Spec K ⟶ M i j` there
are an algebraically closed field `L`, a morphism `ι : Spec L ⟶ Spec K`, and an object `y`
of the double chart `W i ×_X W j` over `Spec L` whose image under the initial morphism `c`
is `ι ≫ r`. Route: over an affine open of `M i j` this is the well-nigh affine
globals-injectivity argument applied to the representing scheme of
`V i ×_{W i} (W i ×_X W j)` (finite flat surjective over the double chart, integral over
`M i j`); at a geometric point the representing scheme over `Spec L` is nonempty because
its ring of global sections injects after the finite flat base change. Decomposed into the
saturated-piece coarse data and the openness/joint-surjectivity of the piece comparison
maps; the assembly from those pieces is the proof below. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift (X : StackInGroupoids.{u})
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
      (r : Spec (CommRingCat.of K) ⟶ M i j),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj
            ⟨op (Spec (CommRingCat.of L))⟩),
          pt (yoneda.obj (M i j))
              (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) = ι ≫ r := by
  classical
  intro i j K instK instAlgK r
  letI := instK
  letI := instAlgK
  obtain ⟨S, qS, s, Idx, Ak, hAk, ιk, Ok, ok, ak, Uk, wk, qk, dk,
      hEtS, hSepS, hmodfst, hreps, hιopen, hιcov, hsat, hcart, horeps, hareps,
      halg, hinitw, hqsurj, hmodawq, hmodocwd⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceCoarse
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ
      i j
  obtain ⟨hdopen, hdcov⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ
      i j S qS s Idx Ak hAk ιk Ok ok ak Uk wk qk dk
      hEtS hSepS hmodfst hreps hιopen hιcov hsat hcart horeps hareps
      halg hinitw hqsurj hmodawq hmodocwd
  obtain ⟨k, y0, hy0⟩ := hdcov (r default)
  haveI := hdopen k
  have hrange : Set.range (r : ↥(Spec (CommRingCat.of K)) → ↥(M i j)) ⊆
      Set.range ((dk k) : ↥(Uk k) → ↥(M i j)) := by
    rintro _ ⟨x', rfl⟩
    refine ⟨y0, ?_⟩
    have hx' : x' = default := Subsingleton.elim _ _
    rw [hx']
    exact hy0
  let rU : Spec (CommRingCat.of K) ⟶ Uk k := IsOpenImmersion.lift (dk k) r hrange
  have hrU : rU ≫ dk k = r := IsOpenImmersion.lift_fac _ _ _
  haveI := hqsurj k
  obtain ⟨L, instFL, instAlgL, instAlgKL, s0, hs0⟩ :=
    (qk k).exists_comp_eq_specMap_comp_of_surjective rU
  letI := instFL
  letI := instAlgL
  letI := instAlgKL
  let t0 : (schemeStack (Ak k)).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩ :=
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map s0)).app
      ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of L)))))
  have hpt_t0 : pt (yoneda.obj (Ak k)) t0 = s0 := by
    show (𝟙 (Spec (CommRingCat.of L))) ≫ s0 = s0
    exact Category.id_comp s0
  refine ⟨L, instFL, instAlgL, Spec.map (CommRingCat.ofHom (algebraMap K L)),
    ((ok k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
      (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0), ?_⟩
  have hpt_aw : pt (yoneda.obj (Uk k))
      (((wk k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) = s0 ≫ qk k := by
    obtain ⟨μ⟩ := hmodawq k
    have hptmod : pt (yoneda.obj (Uk k))
        ((((ak k).vcomp (wk k)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0) =
        pt (yoneda.obj (Uk k))
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (qk k))).app
            ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) :=
      hom_eq (yoneda.obj (Uk k)) ((μ.app ⟨op (Spec (CommRingCat.of L))⟩).toNatTrans.app t0)
    have hright : pt (yoneda.obj (Uk k))
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (qk k))).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) = s0 ≫ qk k := by
      have h := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (qk k)) t0
      have h' : Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of L))) t0 = s0 :=
        hpt_t0
      rw [h'] at h
      exact h
    exact hptmod.trans hright
  obtain ⟨μ2⟩ := hmodocwd k
  have hptmod2 : pt (yoneda.obj (M i j))
      ((((ok k).vcomp (c i j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
      pt (yoneda.obj (M i j))
        ((((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dk k)))).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) :=
    hom_eq (yoneda.obj (M i j))
      ((μ2.app ⟨op (Spec (CommRingCat.of L))⟩).toNatTrans.app
        (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0))
  calc pt (yoneda.obj (M i j))
        (((c i j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((ok k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)))
      = pt (yoneda.obj (M i j))
        ((((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dk k)))).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) := hptmod2
    _ = s0 ≫ qk k ≫ dk k := by
        have h := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (yoneda.map (dk k))
          (((wk k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0))
        have h' : Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of L)))
            (((wk k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (((ak k).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj t0)) =
            s0 ≫ qk k := hpt_aw
        rw [h'] at h
        exact h
    _ = (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ rU) ≫ dk k :=
        congrArg (fun t => t ≫ dk k) hs0
    _ = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ r := by
        rw [Category.assoc, hrU]

end HodgeAtoms.Stack
