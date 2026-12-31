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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_geometric_diagonal

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The two maps from the pairwise coarse scheme to the local coarse schemes are jointly
monic. Route (Stacks Project, Theorem 106.13.9, Tag 0DUT): two maps into `M i j` agreeing
after both `mi` and `mj` agree on every geometric point after a field extension (geometric
points of `M i j` lift to the double chart, and separatedness of the chart maps through
the initiality of `c` identifies their coarse images), and etaleness of `mi` promotes
geometric agreement to equality via its diagonal open immersion. No etale-local lift over
an arbitrary scheme is used: a coarse-space morphism need not be etale. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono (X : StackInGroupoids.{u})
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
    ∀ i j, JointlyMono₂ (mi i j) (mj i j) := by
  intro i j
  refine ⟨?_⟩
  intro Y a b hai hb
  have hptI : ∀ (S : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y) ≫ mi i j := by
    intro S y
    obtain ⟨μ⟩ := hTriI i j
    have hpt : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U i)) ((μ.app ⟨op S⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mi i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mi i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj y)
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hpt.symm.trans hleft
  have hptJ : ∀ (S : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y) ≫ mj i j := by
    intro S y
    obtain ⟨μ⟩ := hTriJ i j
    have hpt : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U j)) ((μ.app ⟨op S⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mj i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mj i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj y)
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hpt.symm.trans hleft
  have hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Y),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)), ι ≫ t ≫ a = ι ≫ t ≫ b := by
    intro K instK instAlgK t
    letI := instK
    letI := instAlgK
    obtain ⟨L, instFL, instAlgL, ι, y, y', hy, hy'⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift X hX W hW V hV v hv f
        hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j K (t ≫ a) (t ≫ b)
    letI := instFL
    letI := instAlgL
    refine ⟨L, instFL, instAlgL, ι, ?_⟩
    have hcompI : pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y') := by
      rw [hptI _ y, hptI _ y', hy, hy']
      simp only [CategoryTheory.Category.assoc, hai]
    have hcompJ : pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y') := by
      rw [hptJ _ y, hptJ _ y', hy, hy']
      simp only [CategoryTheory.Category.assoc, hb]
    have hcc := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare X hX W hW V hV v hv f
      hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j
      (Spec (CommRingCat.of L)) y y' hcompI hcompJ
    rw [hy, hy'] at hcc
    exact hcc
  exact glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_geometricDiagonal (mi i j)
    (hEt i j).1 a b hai hgeo

end HodgeAtoms.Stack
