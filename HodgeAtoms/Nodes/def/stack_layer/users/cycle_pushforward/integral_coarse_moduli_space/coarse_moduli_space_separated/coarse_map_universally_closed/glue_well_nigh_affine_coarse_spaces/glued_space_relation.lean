module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.scheme_coproduct_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The stack-overlap part of the gluing theorem: the pairwise identifications of the local
coarse-space charts form an étale equivalence relation on their disjoint union. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation (X : StackInGroupoids.{u})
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
    ∃ (R : Scheme.{u}) (s t : R ⟶ (∐ U)),
      EtaleEquivRel s t ∧
      ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        TauCeti.CategoryTheory.Rel.ofPairHom t s T
            ((pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) ≫ Sigma.ι U i)
            (uⱼ ≫ Sigma.ι U j) ↔
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ := by
    obtain ⟨M, mi, mj, het, hchar⟩ :=
      glue_wellNighAffine_coarseSpaces_gluedSpace_relation_chart X hX W hW V hV v hv f hf_et
        hf_sep hf_stab U hU w hw_init
    obtain ⟨e, σ, c, he, hσ, hc⟩ :=
      glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid X hX W hW V hV v hv f hf_et
        hf_sep hf_stab U hU w hw_init M mi mj het hchar
    refine ⟨(∐ (fun p : I × I => M p.1 p.2)),
      Sigma.desc fun p : I × I => mj p.1 p.2 ≫ Sigma.ι U p.2,
      Sigma.desc fun p : I × I => mi p.1 p.2 ≫ Sigma.ι U p.1,
      glue_wellNighAffine_coarseSpaces_gluedSpace_relation_equiv U M mi mj het e σ c he hσ hc,
      ?_⟩
    intro i j T zᵢ uⱼ
    constructor
    · intro h
      obtain ⟨r, hr₁, hr₂⟩ := (TauCeti.CategoryTheory.Rel.ofPairHom_iff).mp h
      have hempty : ∀ p : I × I, p ≠ (i, j) →
          IsEmpty ((pullback (Sigma.ι (fun p : I × I => M p.1 p.2) p) r : Scheme)) := by
        intro p hp
        by_contra hne
        obtain ⟨x⟩ := not_isEmpty_iff.mp hne
        by_cases hp1 : p.1 = i
        · have hp2 : p.2 ≠ j := fun h => hp (Prod.ext hp1 h)
          have cond_s : (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
              mj p.1 p.2) ≫ Sigma.ι U p.2 =
              (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ uⱼ) ≫ Sigma.ι U j := by
            calc (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ mj p.1 p.2) ≫
                  Sigma.ι U p.2
                = pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (mj p.1 p.2 ≫ Sigma.ι U p.2) := Category.assoc _ _ _
              _ = pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (Sigma.ι (fun p : I × I => M p.1 p.2) p ≫
                      Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) := by
                  rw [← Sigma.ι_comp_desc (fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) p]
              _ = (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    Sigma.ι (fun p : I × I => M p.1 p.2) p) ≫
                    Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2 :=
                  (Category.assoc _ _ _).symm
              _ = (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ r) ≫
                    Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2 := by
                  rw [pullback.condition]
              _ = pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (r ≫ Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) :=
                  Category.assoc _ _ _
              _ = pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (uⱼ ≫ Sigma.ι U j) := by rw [hr₂]
              _ = (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ uⱼ) ≫
                    Sigma.ι U j := (Category.assoc _ _ _).symm
          exact AlgebraicGeometry.isEmpty_pullback_sigmaι_of_ne U hp2 |>.elim
            (pullback.lift (pullback.fst _ _ ≫ mj p.1 p.2) (pullback.snd _ _ ≫ uⱼ) cond_s |>.base x)
        · have cond_t : (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
              mi p.1 p.2) ≫ Sigma.ι U p.1 =
              (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) ≫ Sigma.ι U i := by
            calc (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ mi p.1 p.2) ≫
                  Sigma.ι U p.1
                = pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (mi p.1 p.2 ≫ Sigma.ι U p.1) := Category.assoc _ _ _
              _ = pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (Sigma.ι (fun p : I × I => M p.1 p.2) p ≫
                      Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) := by
                  rw [← Sigma.ι_comp_desc (fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) p]
              _ = (pullback.fst (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    Sigma.ι (fun p : I × I => M p.1 p.2) p) ≫
                    Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1 :=
                  (Category.assoc _ _ _).symm
              _ = (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫ r) ≫
                    Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1 := by
                  rw [pullback.condition]
              _ = pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (r ≫ Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) :=
                  Category.assoc _ _ _
              _ = pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ≫
                      Sigma.ι U i) := by rw [hr₁]
              _ = (pullback.snd (Sigma.ι (fun p : I × I => M p.1 p.2) p) r ≫
                    pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) ≫
                    Sigma.ι U i := (Category.assoc _ _ _).symm
          exact AlgebraicGeometry.isEmpty_pullback_sigmaι_of_ne U hp1 |>.elim
            (pullback.lift (pullback.fst _ _ ≫ mi p.1 p.2)
              (pullback.snd _ _ ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ))
              cond_t |>.base x)
      obtain ⟨k, hk⟩ := HodgeAtoms.coproductFactor_of_isEmpty_pieces r (i, j) hempty
      refine (hchar i j T zᵢ uⱼ).mpr ⟨k, ?_, ?_⟩
      · have hmi : (k ≫ mi i j) ≫ Sigma.ι U i =
            pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ≫ Sigma.ι U i := by
          calc (k ≫ mi i j) ≫ Sigma.ι U i
              = k ≫ (mi i j ≫ Sigma.ι U i) := Category.assoc _ _ _
            _ = k ≫ (Sigma.ι (fun p : I × I => M p.1 p.2) (i, j) ≫
                  Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) := by
                rw [← Sigma.ι_comp_desc (fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) (i, j)]
            _ = (k ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (i, j)) ≫
                  Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1 :=
                  (Category.assoc _ _ _).symm
            _ = r ≫ Sigma.desc fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1 := by rw [hk]
            _ = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ≫ Sigma.ι U i := hr₁
        exact (cancel_mono (Sigma.ι U i)).mp hmi
      · have hmj : (k ≫ mj i j) ≫ Sigma.ι U j = uⱼ ≫ Sigma.ι U j := by
          calc (k ≫ mj i j) ≫ Sigma.ι U j
              = k ≫ (mj i j ≫ Sigma.ι U j) := Category.assoc _ _ _
            _ = k ≫ (Sigma.ι (fun p : I × I => M p.1 p.2) (i, j) ≫
                  Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) := by
                rw [← Sigma.ι_comp_desc (fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) (i, j)]
            _ = (k ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (i, j)) ≫
                  Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2 :=
                  (Category.assoc _ _ _).symm
            _ = r ≫ Sigma.desc fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2 := by rw [hk]
            _ = uⱼ ≫ Sigma.ι U j := hr₂
        exact (cancel_mono (Sigma.ι U j)).mp hmj
    · rintro ⟨zⱼ, e_iso, hu⟩
      obtain ⟨r', hr'₁, hr'₂⟩ := (hchar i j T zᵢ uⱼ).mp ⟨zⱼ, e_iso, hu⟩
      rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      refine ⟨r' ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (i, j), ?_, ?_⟩
      · have key : Sigma.ι (fun p : I × I => M p.1 p.2) (i, j) ≫
            Sigma.desc (fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) =
            mi i j ≫ Sigma.ι U i :=
          Sigma.ι_comp_desc (fun q : I × I => mi q.1 q.2 ≫ Sigma.ι U q.1) (i, j)
        rw [Category.assoc, key, ← Category.assoc, hr'₁]
      · have key : Sigma.ι (fun p : I × I => M p.1 p.2) (i, j) ≫
            Sigma.desc (fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) =
            mj i j ≫ Sigma.ι U j :=
          Sigma.ι_comp_desc (fun q : I × I => mj q.1 q.2 ≫ Sigma.ι U q.2) (i, j)
        rw [Category.assoc, key, ← Category.assoc, hr'₂]

end HodgeAtoms.Stack
