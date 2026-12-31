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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare_coarse_etale_iso
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Geometric case of the local lift for the backward direction of the point
characterisation: over a geometric point `t : Spec K ⟶ T` of the base, the point
`r : T ⟶ M i j` (over the coarse point of `zᵢ` and over `uⱼ`) lifts, after a field
extension `ι : Spec L ⟶ Spec K`, to an object of `W j` over `Spec L` mapping
isomorphically in `X` to the pullback of `f i zᵢ` and with coarse point the pullback
of `uⱼ`. Route: the geometric point `t ≫ r` of `M i j` lifts through the initial
morphism `c` from the double chart after a field extension
(`relation_chart_jointly_mono_local_lift`), giving a double-chart object
`(a, b)` over `Spec L` whose `W i`-component `a` has the same coarse point as the
pullback of `zᵢ`; over an algebraically closed field the coarse point identifies
the isomorphism class (the local comparison for `W i`, using the well-nigh affine
presentation, separatedness and stabilizer preservation), so `b` transports to an
object over the pullback of `f i zᵢ`; its coarse point is the pullback of `uⱼ` by
the triangle compatibility for `c` and `hTriJ`. The comparison is applied over the
algebraically closed field `L`, giving a finite flat cover of `Spec L`; a geometric point
of that cover (after a further extension) pulls the comparison back over a field. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_local_lift_geometric"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_geometric (X : StackInGroupoids.{u})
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
    ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
        ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
          letI := instFL
          letI := instAlgL
          ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
            (zⱼ : (W j).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩),
            Nonempty (((f j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ ≅
              (X.toSchPseudofunctor.map (ι ≫ t).op.toLoc).toFunctor.obj
                (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)) ∧
            pt (yoneda.obj (U j))
                (((w j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ) =
              (ι ≫ t) ≫ uⱼ := by
  classical
  intro i j T zᵢ uⱼ r hri hrj K instK instAlgK t
  obtain ⟨L, instFL, instAlgL, ι, y, _y', hy, _hy'⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift X hX W hW V hV v hv f
      hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j K (t ≫ r) (t ≫ r)
  letI := instFL
  letI := instAlgL
  have hpt_fst : ∀ (S : Scheme.{u})
      (yy : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U i)) (((w i).app ⟨op S⟩).toFunctor.obj yy.fst) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj yy) ≫ mi i j := by
    intro S yy
    obtain ⟨μ⟩ := hTriI i j
    have hpt : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj yy) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj yy) :=
      hom_eq (yoneda.obj (U i)) ((μ.app ⟨op S⟩).toNatTrans.app yy)
    have hleft : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj yy) =
        (AlgSpace.ofScheme.map (mi i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj yy)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mi i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj yy)
    have hright : pt (yoneda.obj (U i))
        ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
            (w i)).app ⟨op S⟩).toFunctor.obj yy) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op S⟩).toFunctor.obj yy.fst) := rfl
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hright.symm.trans (hpt.symm.trans hleft)
  have hpt_snd : ∀ (S : Scheme.{u})
      (yy : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U j)) (((w j).app ⟨op S⟩).toFunctor.obj yy.snd) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj yy) ≫ mj i j := by
    intro S yy
    obtain ⟨μ⟩ := hTriJ i j
    have hpt : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj yy) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj yy) :=
      hom_eq (yoneda.obj (U j)) ((μ.app ⟨op S⟩).toNatTrans.app yy)
    have hleft : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj yy) =
        (AlgSpace.ofScheme.map (mj i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj yy)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mj i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj yy)
    have hright : pt (yoneda.obj (U j))
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
            (w j)).app ⟨op S⟩).toFunctor.obj yy) =
        pt (yoneda.obj (U j)) (((w j).app ⟨op S⟩).toFunctor.obj yy.snd) := rfl
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hright.symm.trans (hpt.symm.trans hleft)
  have hpt_wi_pull : ∀ {S : Scheme.{u}} (g : S ⟶ T)
      (z : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj (U i))
          (((w i).app ⟨op S⟩).toFunctor.obj
            (((W i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z)) =
        g ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z) := by
    intro S g z
    have hnat : pt (yoneda.obj (U i))
        (((w i).app ⟨op S⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z)) =
        pt (yoneda.obj (U i))
          ((((schemeStack (U i)).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (((w i).app ⟨op T⟩).toFunctor.obj z))) :=
      hom_eq (yoneda.obj (U i)) (((w i).naturalityObjIso g.op.toLoc z).hom)
    have hmap : pt (yoneda.obj (U i))
        ((((schemeStack (U i)).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (((w i).app ⟨op T⟩).toFunctor.obj z))) =
        g ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z) := by
      have h := pt_map (yoneda.obj (U i)) g (((w i).app ⟨op T⟩).toFunctor.obj z)
      rwa [yoneda_obj_map] at h
    exact hnat.trans hmap
  have hsame : pt (yoneda.obj (U i)) (((w i).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj y.fst) =
      pt (yoneda.obj (U i))
        (((w i).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map (ι ≫ t).op.toLoc).toFunctor.obj zᵢ)) := by
    rw [hpt_fst _ y, hy, hpt_wi_pull]
    simp only [Category.assoc]
    rw [hri]
  obtain ⟨γ⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso
      (W i) (hW i) (V i) (hV i) (v i) (hv i) (U i) (hU i) (w i) (hw_init i)
      L y.fst
      (((W i).toSchPseudofunctor.map (ι ≫ t).op.toLoc).toFunctor.obj zᵢ) hsame
  refine ⟨L, instFL, instAlgL, ι, y.snd, ⟨?_⟩, ?_⟩
  · exact (y.iso.symm ≪≫
      ((f i).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso γ ≪≫
      (f i).naturalityObjIso (ι ≫ t).op.toLoc zᵢ)
  · rw [hpt_snd _ y, hy]
    simp only [Category.assoc]
    rw [hrj]

end HodgeAtoms.Stack
