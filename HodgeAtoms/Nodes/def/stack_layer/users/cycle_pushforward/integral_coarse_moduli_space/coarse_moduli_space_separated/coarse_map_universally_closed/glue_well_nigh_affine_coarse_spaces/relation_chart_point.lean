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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_descend
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Forward direction of the point characterisation: a pair `(zᵢ, zⱼ)` with an isomorphism in
`X` is an object of the double chart, and its image under `c` is a point of `M i j` over the
coarse points of `zᵢ` and `zⱼ`, by the two triangle compatibilities. -/
@[blueprint "HodgeAtoms.Stack.glue_wellNighAffine_coarseSpaces_relationChartPoint_forward"]
private theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_forward
    {X : StackInGroupoids.{u}} {I : Type u}
    {W : I → StackInGroupoids.{u}} {f : ∀ i, StackInGroupoids.Hom (W i) X}
    {U : I → Scheme.{u}} {w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i))}
    {M : I → I → Scheme.{u}} {mi : ∀ i j, M i j ⟶ U i} {mj : ∀ i j, M i j ⟶ U j}
    {c : ∀ i j, Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor}
    (hTriI : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hTriJ : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))
    (i j : I) (T : Scheme.{u})
    (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩)
    (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
    (e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
      ((f j).app ⟨op T⟩).toFunctor.obj zⱼ)
    (uⱼ : T ⟶ U j)
    (hptj : pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) :
    ∃ r : T ⟶ M i j,
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
      r ≫ mj i j = uⱼ := by
  let y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op T⟩ :=
    ⟨zᵢ, zⱼ, e⟩
  refine ⟨pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj y), ?_, ?_⟩
  · obtain ⟨μ⟩ := hTriI i j
    have hpt : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op T⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U i)) ((μ.app ⟨op T⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mi i j)).hom.app (op T)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mi i j)).hom (((c i j).app ⟨op T⟩).toFunctor.obj y)
    have hright : pt (yoneda.obj (U i))
        ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
            (w i)).app ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) := rfl
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hleft.symm.trans (hpt.trans hright)
  · obtain ⟨μ⟩ := hTriJ i j
    have hpt : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op T⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U j)) ((μ.app ⟨op T⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mj i j)).hom.app (op T)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op T⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mj i j)).hom (((c i j).app ⟨op T⟩).toFunctor.obj y)
    have hright : pt (yoneda.obj (U j))
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
            (w j)).app ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) := rfl
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact (hleft.symm.trans (hpt.trans hright)).trans hptj

/-- Point characterisation of maps into the pairwise coarse scheme: a `T`-point of `M i j`
over the coarse point of `zᵢ` and a given `uⱼ : T ⟶ U j` exists exactly when `zᵢ` identifies
in `X` with an object of `W j` over `uⱼ`. Forward: the pair is an object of the double chart,
mapped by `c` (point computation as in `chart_map_point`). Backward: lift the identification
after the finite flat well-nigh cover, descend with `localComparison_full` and stabilizer
preservation (the `chart_lifts` step). Stacks Project,
Theorem 106.13.9 (Tag 0DUT). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint (X : StackInGroupoids.{u})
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
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))
    (hMono : ∀ i j, JointlyMono₂ (mi i j) (mj i j)) :
    ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
      (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
        (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
          ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
      ∃ r : T ⟶ M i j,
        r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
        r ≫ mj i j = uⱼ := by
  intro i j T zᵢ uⱼ
  constructor
  · rintro ⟨zⱼ, e, hptj⟩
    exact glue_wellNighAffine_coarseSpaces_relationChartPoint_forward hTriI hTriJ i j T zᵢ zⱼ e
      uⱼ hptj
  · rintro ⟨r, hri, hrj⟩
    have hv' : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v j) :=
      ⟨(schemeStack (V j)).isGroupoid, (W j).isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hv j T t
        exact ⟨R, Z, e, p, h⟩⟩
    have hCompare : ∀ (S : Scheme.{u})
        (z z' : (W j).toSchPseudofunctor.obj ⟨op S⟩),
        pt (yoneda.obj (U j)) (((w j).app ⟨op S⟩).toFunctor.obj z) =
            pt (yoneda.obj (U j)) (((w j).app ⟨op S⟩).toFunctor.obj z') →
        ∀ (e : ((f j).app ⟨op S⟩).toFunctor.obj z ≅
            ((f j).app ⟨op S⟩).toFunctor.obj z'),
          ∃! d : z ≅ z',
            (((f j).app ⟨op S⟩).toFunctor.map d.hom) = e.hom := by
      intro S z z' hpt e
      obtain ⟨γ, hγα, -⟩ := glueWellNighAffine_localComparison_full X hX (W j) (hW j)
        (V j) (hV j) (v j) hv' (f j) (hf_et j) (hf_sep j) (hf_stab j)
        (U j) (hU j) (w j) (hw_init j) (op S) z z' e.hom (homOfEq (yoneda.obj (U j)) hpt)
      refine ⟨asIso γ, by simpa using hγα, ?_⟩
      intro d hd
      have hbij := (isStabilizerPreserving_iff (f j)).mp (hf_stab j) S z
      have hauto : ((f j).app ⟨op S⟩).toFunctor.map (d.hom ≫ inv γ) = 𝟙 _ := by
        simp [hd, hγα]
      have hid : d.hom ≫ inv γ = 𝟙 z :=
        hbij.1 (hauto.trans (((f j).app ⟨op S⟩).toFunctor.map_id z).symm)
      have hcancel := congrArg (fun δ : z ⟶ z => δ ≫ γ) hid
      have hdγ : d.hom = γ := by simpa using hcancel
      apply Iso.ext
      simpa using hdγ
    obtain ⟨Z, p, het, hsurj, zⱼ, eZ, hptZ⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift X hX W hW V hV v hv f
        hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j T zᵢ uⱼ r
        hri hrj
    obtain ⟨zT, eT, hptT⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartPoint_descend X (W j) (f j) (U j) (w j)
        hCompare T Z p het hsurj (((f i).app ⟨op T⟩).toFunctor.obj zᵢ) uⱼ zⱼ eZ hptZ
    exact ⟨zT, eT.symm, hptT⟩

end HodgeAtoms.Stack

