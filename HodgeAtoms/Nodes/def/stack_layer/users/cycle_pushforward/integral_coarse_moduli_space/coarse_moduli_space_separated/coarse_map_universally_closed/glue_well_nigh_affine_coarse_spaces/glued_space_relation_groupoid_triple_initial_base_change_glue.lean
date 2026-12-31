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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent.local_maps_glue
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem glueBaseChange_map_id {B Q : Scheme.{u}} {A : AlgSpace.{u}}
    (χ : AlgSpace.ofScheme.obj Q ⟶ A) (gc : B ⟶ Q) :
    A.obj.map gc.op (χ.hom.app (op Q) (𝟙 Q)) = χ.hom.app (op B) gc :=
  (NatTrans.naturality_apply χ.hom gc.op (𝟙 Q)).symm.trans (congrArg _ rfl)

private theorem glueBaseChange_overlap {I : Type u} {X : StackInGroupoids.{u}}
    {W : I → StackInGroupoids.{u}} (f : ∀ i, StackInGroupoids.Hom (W i) X) {i j : I}
    {Mij P : Scheme.{u}} (fstP : P ⟶ Mij) (hfstP : Etale fstP)
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack Mij).toSchPseudofunctor)
    {A : AlgSpace.{u}}
    (θ : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
      (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map fstP).hom))
      (ofAlgSpace A).toSchPseudofunctor)
    (ρ : ∀ (B : Scheme.{u}) (e : B ⟶ P), Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map fstP).hom)))
    (𝒰 : P.AffineOpenCover)
    (φ : ∀ a : 𝒰.I₀, AlgSpace.ofScheme.obj (Spec (𝒰.X a)) ⟶ A)
    (hφmod : ∀ a : 𝒰.I₀, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (φ a).hom))
      ((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ)))
    (hfactorcomp : ∀ (B W : Scheme.{u}) (e : B ⟶ P) (s : W ⟶ B)
      (φB : AlgSpace.ofScheme.obj B ⟶ A),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom))
        ((ρ B e).vcomp θ)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom))
        ((ρ W (s ≫ e)).vcomp θ)))
    (hAff : ∀ {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ Mij} (_hb : Etale b)
      (A' : AlgSpace.{u})
      (θ' : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
        (ofAlgSpace A').toSchPseudofunctor),
      ∃! φ' : AlgSpace.ofScheme.obj B ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ'.hom)) θ')) :
    ∀ (a b : 𝒰.I₀) (T : Scheme.{u}) (t₁ : T ⟶ Spec (𝒰.X a)) (t₂ : T ⟶ Spec (𝒰.X b)),
      t₁ ≫ 𝒰.f a = t₂ ≫ 𝒰.f b → (φ a).hom.app (op T) t₁ = (φ b).hom.app (op T) t₂ := by
    intro a b T t₁ t₂ ht
    set Q : Scheme.{u} := pullback (𝒰.f a) (𝒰.f b) with hQdef
    set 𝒱 := Q.affineOpenCover with h𝒱def
    have hφaQ := hfactorcomp (Spec (𝒰.X a)) Q (𝒰.f a)
      (pullback.fst (𝒰.f a) (𝒰.f b)) (φ a) (hφmod a)
    have hφbQ := hfactorcomp (Spec (𝒰.X b)) Q (𝒰.f b)
      (pullback.snd (𝒰.f a) (𝒰.f b)) (φ b) (hφmod b)
    have hsecQ : (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
          (op Q) (𝟙 Q) =
        (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
          (op Q) (𝟙 Q) := by
      have hcoverQ : ∀ x : Q, ∃ c, x ∈ Set.range (𝒱.f c) :=
        fun x => ⟨𝒱.idx x, 𝒱.covers x⟩
      have hEtQ : ∀ c, Etale (𝒱.f c) := fun c => inferInstance
      have hBfppfQ : Presieve.ofArrows (fun c => Spec (𝒱.X c)) 𝒱.f ∈
          Scheme.fppfPrecoverage Q := by
        have h2 : (∀ x : Q, ∃ c, x ∈ Set.range (𝒱.f c)) ∧ ∀ c,
            (@Flat ⊓ @LocallyOfFinitePresentation) (𝒱.f c) :=
          ⟨hcoverQ, fun c => ⟨(Etale.iff_flat_and_formallyUnramified.mp (hEtQ c)).1,
            (Etale.iff_flat_and_formallyUnramified.mp (hEtQ c)).2.2⟩⟩
        have h3 := (Scheme.ofArrows_mem_precoverage_iff
          (@Flat ⊓ @LocallyOfFinitePresentation)).mpr h2
        simpa [Scheme.fppfPrecoverage] using h3
      have hIsSheaf : Presheaf.IsSheaf Scheme.fppfTopology A.obj := A.property.isSheaf
      have hIsSheaf' : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
        (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A.obj).1 hIsSheaf
      have hSheafQ : Presieve.IsSheafFor A.obj
          (Presieve.ofArrows (fun c => Spec (𝒱.X c)) 𝒱.f) :=
        hIsSheaf'.isSheafFor_of_mem_precoverage hBfppfQ
      apply hSheafQ.isSeparatedFor.ext
      intro Wc gc hgc
      obtain ⟨c⟩ := hgc
      have hφaW := hfactorcomp Q (Spec (𝒱.X c))
        (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a) (𝒱.f c)
        (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a) hφaQ
      have hφbW := hfactorcomp Q (Spec (𝒱.X c))
        (pullback.snd (𝒰.f a) (𝒰.f b) ≫ 𝒰.f b) (𝒱.f c)
        (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b) hφbQ
      have hmapP : 𝒱.f c ≫ (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a) =
          𝒱.f c ≫ (pullback.snd (𝒰.f a) (𝒰.f b) ≫ 𝒰.f b) := by
        rw [pullback.condition]
      rw [← hmapP] at hφbW
      have hbW : Etale ((𝒱.f c ≫ (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a)) ≫ fstP) := by
        haveI : Etale fstP := hfstP
        infer_instance
      have heqW : (AlgSpace.ofScheme.map (𝒱.f c) ≫
            (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a)) =
          (AlgSpace.ofScheme.map (𝒱.f c) ≫
            (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b)) :=
        (hAff inferInstance hbW A
          ((ρ (Spec (𝒱.X c)) (𝒱.f c ≫ (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a))).vcomp θ)).unique
          hφaW hφbW
      have happ : (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
            (op (Spec (𝒱.X c))) (𝒱.f c) =
          (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
            (op (Spec (𝒱.X c))) (𝒱.f c) := by
        have h := congrArg (fun χ : AlgSpace.ofScheme.obj (Spec (𝒱.X c)) ⟶ A =>
          χ.hom.app (op (Spec (𝒱.X c))) (𝟙 (Spec (𝒱.X c)))) heqW
        exact h
      have hleft : A.obj.map (𝒱.f c).op
            ((AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
              (op Q) (𝟙 Q)) =
          (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
            (op (Spec (𝒱.X c))) (𝒱.f c) :=
        glueBaseChange_map_id (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a) (𝒱.f c)
      have hright : A.obj.map (𝒱.f c).op
            ((AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
              (op Q) (𝟙 Q)) =
          (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
            (op (Spec (𝒱.X c))) (𝒱.f c) :=
        glueBaseChange_map_id (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b) (𝒱.f c)
      rw [hleft, hright, happ]
    set liftQ : T ⟶ Q := pullback.lift t₁ t₂ ht with hliftQdef
    have e1 : A.obj.map liftQ.op
          ((AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
            (op Q) (𝟙 Q)) = (φ a).hom.app (op T) t₁ := by
      calc A.obj.map liftQ.op
            ((AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
              (op Q) (𝟙 Q))
          = (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a).hom.app
              (op T) liftQ :=
            glueBaseChange_map_id (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a) liftQ
        _ = (φ a).hom.app (op T) t₁ := by
            show (φ a).hom.app (op T) (liftQ ≫ pullback.fst (𝒰.f a) (𝒰.f b)) = _
            rw [pullback.lift_fst]
    have e2 : A.obj.map liftQ.op
          ((AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
            (op Q) (𝟙 Q)) = (φ b).hom.app (op T) t₂ := by
      calc A.obj.map liftQ.op
            ((AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
              (op Q) (𝟙 Q))
          = (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
              (op T) liftQ :=
            glueBaseChange_map_id (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b) liftQ
        _ = (φ b).hom.app (op T) t₂ := by
            show (φ b).hom.app (op T) (liftQ ≫ pullback.snd (𝒰.f a) (𝒰.f b)) = _
            rw [pullback.lift_snd]
    rw [← e1, ← e2, hsecQ]

/-- Glueing the affine-base base change over an affine open cover: in the situation of the
relation-chart step, given the initial pairwise chart map for `(i, j)` and given that the
second projection from the 2-fibre product of the double chart and any affine scheme over
`M i j` by an etale morphism is initial among morphisms to algebraic spaces, the second
projection from the 2-fibre product of the double chart and the pullback chart
`M i j ×_{{U j}} M j k` over `M i j` to the pullback chart is initial among morphisms from
that fibre product to algebraic spaces. The local factorizations over an affine open cover
of the pullback chart glue by etale descent for morphisms to an algebraic space, and the
uniqueness is checked on the same cover. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_glue"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_glue (X : StackInGroupoids.{u})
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
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ)
    {i j k : I}
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hAff : ∀ {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ M i j} (_hb : Etale b)
      (A : AlgSpace.{u})
      (θ : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map b).hom))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj B ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom)) θ)) :
    ∀ (A : AlgSpace.{u})
      (θ : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj (pullback (mj i j) (mi j k)) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd ψij (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pullback.fst (mj i j) (mi j k))).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom)) θ) := by
  intro A θ
  let P : Scheme.{u} := pullback (mj i j) (mi j k)
  let fstP : P ⟶ M i j := pullback.fst (mj i j) (mi j k)
  let βP : Pseudofunctor.StrongTrans (schemeStack P).toSchPseudofunctor
      (schemeStack (M i j)).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map fstP).hom
  have hEtaleFstP : Etale fstP := by
    have h1 : Etale (mi j k) := (het j k).1
    infer_instance
  have hρ : ∀ (B : Scheme.{u}) (e : B ⟶ P), ∃ ρ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom))
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij βP),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij βP))
        ((TauCeti.Stack.twoFiberProduct.snd ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom))) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.vcomp (TauCeti.Stack.twoFiberProduct.fst ψij βP))
        (TauCeti.Stack.twoFiberProduct.fst ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom))) := by
    intro B e
    set βa : Pseudofunctor.StrongTrans (schemeStack B).toSchPseudofunctor
        (schemeStack (M i j)).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom with hβa
    set emap : Pseudofunctor.StrongTrans (schemeStack B).toSchPseudofunctor
        (schemeStack P).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom with hemap
    have hhom : (AlgSpace.ofScheme.map (e ≫ fstP)).hom =
        (AlgSpace.ofScheme.map e).hom ≫ (AlgSpace.ofScheme.map fstP).hom := by
      rw [AlgSpace.ofScheme.map_comp]
      rfl
    have hcompIso : @Iso _ Pseudofunctor.StrongTrans.homCategory βa (emap.vcomp βP) := by
      show @Iso _ Pseudofunctor.StrongTrans.homCategory βa
        (emap.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map fstP).hom))
      rw [hβa, hemap, hhom]
      exact Pseudofunctor.ofPresheafMapComp _ _
    have hcell : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij βa).vcomp ψij)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βa).vcomp emap).vcomp βP) :=
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} ψij βa) ≪≫
        (CategoryTheory.Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βa) hcompIso) ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm
    refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ψij βP _ _ hcell, ⟨?_⟩, ⟨?_⟩⟩
    · exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ψij βP _ _ hcell
    · exact TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ψij βP _ _ hcell
  choose ρ hρsnd hρfst using hρ
  set 𝒰 := P.affineOpenCover with h𝒰def
  have hlocal : ∀ a : 𝒰.I₀, ∃! φ : AlgSpace.ofScheme.obj (Spec (𝒰.X a)) ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom))
        ((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ)) := by
    intro a
    have hb : Etale (𝒰.f a ≫ fstP) := by infer_instance
    exact hAff inferInstance hb A ((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ)
  choose φ hφmod hφuniq using hlocal
  have hρpt : ∀ (B : Scheme.{u}) (e : B ⟶ P) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).obj
          ⟨op T⟩),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
          ⟨op T⟩).toFunctor.obj (((ρ B e).app ⟨op T⟩).toFunctor.obj x)) =
        pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj x) ≫ e := by
    intro B e T x
    obtain ⟨iρ⟩ := hρsnd B e
    have h := hom_eq (yoneda.obj P)
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iρ ⟨op T⟩)).hom).app x)
    have hmap : (AlgSpace.ofScheme.map e).hom = yoneda.map e := rfl
    refine h.trans ?_
    show ((AlgSpace.ofScheme.map e).hom.app (op T))
        (pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj x)) = _
    rw [hmap]
    rfl
  have hliftobj : ∀ (B : Scheme.{u}) (e : B ⟶ P) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij βP).obj ⟨op T⟩) (t : T ⟶ B),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
          ⟨op T⟩).toFunctor.obj x) = t ≫ e →
      ∃ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).obj ⟨op T⟩,
        Nonempty (((ρ B e).app ⟨op T⟩).toFunctor.obj y ≅ x) ∧
        pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) = t := by
    intro B e T x t ht
    have hptx : pt (yoneda.obj P) x.snd = t ≫ e := ht
    have hobj : ((HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (e ≫ fstP)).hom).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t)) =
        (βP.app ⟨op T⟩).toFunctor.obj x.snd := by
      apply ULift.ext
      apply Discrete.ext
      show pt (yoneda.obj (M i j))
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) =
        pt (yoneda.obj (M i j)) ((βP.app ⟨op T⟩).toFunctor.obj x.snd)
      have h1 : pt (yoneda.obj (M i j))
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) = t ≫ (e ≫ fstP) := rfl
      have h2 : pt (yoneda.obj (M i j)) ((βP.app ⟨op T⟩).toFunctor.obj x.snd) =
          (t ≫ e) ≫ fstP := by
        show ((AlgSpace.ofScheme.map fstP).hom.app (op T)) (pt (yoneda.obj P) x.snd) = _
        rw [show (AlgSpace.ofScheme.map fstP).hom = yoneda.map fstP from rfl]
        show (pt (yoneda.obj P) x.snd) ≫ fstP = _
        rw [hptx]
      rw [h1, h2, Category.assoc]
    have hobj2 : ((HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map e).hom).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t)) = x.snd := by
      apply ULift.ext
      apply Discrete.ext
      show pt (yoneda.obj P)
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map e).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) = pt (yoneda.obj P) x.snd
      have h1 : pt (yoneda.obj P)
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map e).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) = t ≫ e := rfl
      rw [h1, hptx]
    obtain ⟨ifst⟩ := hρfst B e
    obtain ⟨isnd⟩ := hρsnd B e
    refine ⟨⟨x.fst, ULift.up (Discrete.mk t), x.iso.trans (eqToIso hobj).symm⟩, ⟨?_⟩, rfl⟩
    exact Limits.CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ifst ⟨op T⟩)).app
        ⟨x.fst, ULift.up (Discrete.mk t), x.iso.trans (eqToIso hobj).symm⟩)
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isnd ⟨op T⟩)).app
        ⟨x.fst, ULift.up (Discrete.mk t), x.iso.trans (eqToIso hobj).symm⟩).trans
        (eqToIso hobj2))
      Discrete.hom_eq
  have hfactorcomp : ∀ (B W : Scheme.{u}) (e : B ⟶ P) (s : W ⟶ B)
      (φB : AlgSpace.ofScheme.obj B ⟶ A),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom))
        ((ρ B e).vcomp θ)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom))
        ((ρ W (s ≫ e)).vcomp θ)) := by
    intro B W e s φB ⟨mB⟩
    rw [modification_pointwise_iff]
    have hmB := modification_pointwise_iff.mp ⟨mB⟩
    intro T y
    have hptx := hρpt W (s ≫ e) T y
    obtain ⟨yB, ⟨iρB⟩, hyB⟩ := hliftobj B e T
      (((ρ W (s ≫ e)).app ⟨op T⟩).toFunctor.obj y)
      (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s)
      (by rw [hptx]; exact (Category.assoc _ _ _).symm)
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        pt A.obj ((((ρ W (s ≫ e)).vcomp θ).app ⟨op T⟩).toFunctor.obj y)
    have hL : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        φB.hom.app (op T)
          (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s) := rfl
    have hLB : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom)).app ⟨op T⟩).toFunctor.obj yB) =
        φB.hom.app (op T)
          (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s) := by
      show φB.hom.app (op T)
          (pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj yB)) = _
      rw [hyB]
    have hmBpt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom)).app ⟨op T⟩).toFunctor.obj yB) =
        pt A.obj ((((ρ B e).vcomp θ).app ⟨op T⟩).toFunctor.obj yB) := hmB T yB
    exact hL.trans (hLB.symm.trans (hmBpt.trans
      (hom_eq A.obj ((θ.app ⟨op T⟩).toFunctor.mapIso iρB).hom)))
  have hFactor : ∀ (a : 𝒰.I₀) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij βP).obj ⟨op T⟩)
      (t : T ⟶ Spec (𝒰.X a)),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
          ⟨op T⟩).toFunctor.obj x) = t ≫ 𝒰.f a →
      pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x) = (φ a).hom.app (op T) t := by
    intro a T x t ht
    obtain ⟨yB, ⟨iρB⟩, hyB⟩ := hliftobj (Spec (𝒰.X a)) (𝒰.f a) T x t ht
    have hm := modification_pointwise_iff.mp (hφmod a) T yB
    have hmpt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ a).hom)).app ⟨op T⟩).toFunctor.obj yB) =
        pt A.obj (((θ.app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj yB))) := hm
    have hLB : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ a).hom)).app ⟨op T⟩).toFunctor.obj yB) =
        (φ a).hom.app (op T) t := by
      show (φ a).hom.app (op T)
          (pt (yoneda.obj (Spec (𝒰.X a)))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom
                (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj yB)) = _
      rw [hyB]
    exact (hom_eq A.obj ((θ.app ⟨op T⟩).toFunctor.mapIso iρB).hom).symm.trans
      (hmpt.symm.trans hLB)
  have hOverlap := glueBaseChange_overlap f fstP hEtaleFstP ψij θ ρ 𝒰 φ hφmod hfactorcomp hAff
  have hcoverPts : ∀ x : P, ∃ a, x ∈ Set.range (𝒰.f a) :=
    fun x => ⟨𝒰.idx x, 𝒰.covers x⟩
  have hEt𝒰 : ∀ a, Etale (𝒰.f a) := fun a => inferInstance
  have hCoverEt : Presieve.ofArrows (fun a => Spec (𝒰.X a)) 𝒰.f ∈
      Scheme.etalePrecoverage P :=
    (Scheme.ofArrows_mem_precoverage_iff (@Etale)).mpr ⟨hcoverPts, hEt𝒰⟩
  have hBfppfP : Presieve.ofArrows (fun a => Spec (𝒰.X a)) 𝒰.f ∈
      Scheme.fppfPrecoverage P := by
    have h2 : (∀ x : P, ∃ a, x ∈ Set.range (𝒰.f a)) ∧ ∀ a,
        (@Flat ⊓ @LocallyOfFinitePresentation) (𝒰.f a) :=
      ⟨hcoverPts, fun a => ⟨(Etale.iff_flat_and_formallyUnramified.mp (hEt𝒰 a)).1,
        (Etale.iff_flat_and_formallyUnramified.mp (hEt𝒰 a)).2.2⟩⟩
    have h3 := (Scheme.ofArrows_mem_precoverage_iff
      (@Flat ⊓ @LocallyOfFinitePresentation)).mpr h2
    simpa [Scheme.fppfPrecoverage] using h3
  have hOverlap' : Presieve.Arrows.Compatible A.obj 𝒰.f
      (fun a => AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a)) := by
    intro a b Z ga gb h
    have hi : (φ a).hom.app (op Z) ga
        = A.obj.map ga.op (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a)) := by
      have h1 := AlgSpace.homFromSchemeEquiv_symm_app (Spec (𝒰.X a)) A
        (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a)) Z ga
      rwa [Equiv.symm_apply_apply] at h1
    have hj : (φ b).hom.app (op Z) gb
        = A.obj.map gb.op (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X b)) A (φ b)) := by
      have h1 := AlgSpace.homFromSchemeEquiv_symm_app (Spec (𝒰.X b)) A
        (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X b)) A (φ b)) Z gb
      rwa [Equiv.symm_apply_apply] at h1
    show A.obj.map ga.op (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a))
        = A.obj.map gb.op (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X b)) A (φ b))
    rw [← hi, ← hj]
    exact hOverlap a b Z ga gb h
  obtain ⟨φ0, hAmalg⟩ := wellNighAffineCoarseAmongSpacesEtaleDescentLocalMapsGlue
    P A 𝒰.I₀ (fun a => Spec (𝒰.X a)) 𝒰.f φ hCoverEt hOverlap'
  have hRestriction : ∀ (a : 𝒰.I₀) (T : Scheme.{u}) (t : T ⟶ Spec (𝒰.X a)),
      φ0.hom.app (op T) (t ≫ 𝒰.f a) = (φ a).hom.app (op T) t := by
    intro a T t
    have hrestr : A.obj.map (𝒰.f a).op (AlgSpace.homFromSchemeEquiv P A φ0)
        = AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a) := by
      have h := (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows _ _ _ _).mp hAmalg a
      simpa using h
    have e0 : φ0.hom.app (op T) (t ≫ 𝒰.f a)
        = A.obj.map ((t ≫ 𝒰.f a).op) (AlgSpace.homFromSchemeEquiv P A φ0) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app P A
        (AlgSpace.homFromSchemeEquiv P A φ0) T (t ≫ 𝒰.f a)
      rwa [Equiv.symm_apply_apply] at h
    have ea : (φ a).hom.app (op T) t
        = A.obj.map t.op (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a)) := by
      have h := AlgSpace.homFromSchemeEquiv_symm_app (Spec (𝒰.X a)) A
        (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A (φ a)) T t
      rwa [Equiv.symm_apply_apply] at h
    rw [e0, ea, ← hrestr]
    simp [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
  have hMod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)) θ) := by
    refine modification_pointwise_iff.mpr ?_
    intro T x
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)).app ⟨op T⟩).toFunctor.obj x) =
      pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)
    have hA : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)).app ⟨op T⟩).toFunctor.obj x) =
        φ0.hom.app (op T)
          (pt (yoneda.obj P)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
              ⟨op T⟩).toFunctor.obj x)) := rfl
    rw [hA]
    set u : T ⟶ P := pt (yoneda.obj P)
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
        ⟨op T⟩).toFunctor.obj x) with hu
    have hT : (Presieve.ofArrows (fun a => Spec (𝒰.X a)) 𝒰.f).pullbackArrows u ∈
        Scheme.fppfPrecoverage T :=
      Precoverage.pullbackArrows_mem u hBfppfP
    have hSheaf : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).1 A.property.isSheaf
    have hIsSheafFor : Presieve.IsSheafFor A.obj
        ((Presieve.ofArrows (fun a => Spec (𝒰.X a)) 𝒰.f).pullbackArrows u) := by
      have h := (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange
        (J := Scheme.fppfPrecoverage) A.obj).1 hSheaf
      exact h _ hT
    apply hIsSheafFor.isSeparatedFor.ext
    intro Y f hf
    obtain ⟨W, k, hk⟩ := hf
    obtain ⟨a⟩ := hk
    have hcond : Limits.pullback.fst (𝒰.f a) u ≫ 𝒰.f a =
        Limits.pullback.snd (𝒰.f a) u ≫ u :=
      Limits.pullback.condition
    let xi : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij βP).obj
        ⟨op (Limits.pullback (𝒰.f a) u)⟩ :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ψij βP).map
        (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj x
    have hFactorize : pt (yoneda.obj P)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
          ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
        Limits.pullback.fst (𝒰.f a) u ≫ 𝒰.f a := by
      have hnat : pt (yoneda.obj P)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
            ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
          pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
              ⟨op T⟩).toFunctor.obj x)) :=
        hom_eq (yoneda.obj P) ((Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).naturality
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc)).hom.app x)
      have hpt : pt (yoneda.obj P)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
            ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
          (yoneda.obj P).map (Limits.pullback.snd (𝒰.f a) u).op u :=
        hnat.trans (pt_map (yoneda.obj P) (Limits.pullback.snd (𝒰.f a) u)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
            ⟨op T⟩).toFunctor.obj x))
      rw [hpt]
      exact hcond.symm
    have hH : pt A.obj ((θ.app ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
        (φ a).hom.app (op (Limits.pullback (𝒰.f a) u))
          (Limits.pullback.fst (𝒰.f a) u) :=
      hFactor a _ xi _ hFactorize
    have hL : A.obj.map (Limits.pullback.snd (𝒰.f a) u).op (φ0.hom.app (op T) u) =
        (φ a).hom.app (op (Limits.pullback (𝒰.f a) u))
          (Limits.pullback.fst (𝒰.f a) u) := by
      calc A.obj.map (Limits.pullback.snd (𝒰.f a) u).op (φ0.hom.app (op T) u)
          = φ0.hom.app (op (Limits.pullback (𝒰.f a) u))
              (Limits.pullback.snd (𝒰.f a) u ≫ u) :=
            (NatTrans.naturality_apply φ0.hom (Limits.pullback.snd (𝒰.f a) u).op u).symm
        _ = φ0.hom.app (op (Limits.pullback (𝒰.f a) u))
              (Limits.pullback.fst (𝒰.f a) u ≫ 𝒰.f a) := by rw [← hcond]
        _ = (φ a).hom.app (op (Limits.pullback (𝒰.f a) u))
              (Limits.pullback.fst (𝒰.f a) u) :=
            hRestriction a _ _
    have hR : A.obj.map (Limits.pullback.snd (𝒰.f a) u).op
          (pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)) =
        (φ a).hom.app (op (Limits.pullback (𝒰.f a) u))
          (Limits.pullback.fst (𝒰.f a) u) := by
      have hnat_h : pt A.obj
          ((θ.app ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
          pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj
            ((θ.app ⟨op T⟩).toFunctor.obj x)) :=
        hom_eq A.obj ((Cat.Hom.toNatIso
          (θ.naturality (Limits.pullback.snd (𝒰.f a) u).op.toLoc)).hom.app x)
      have hpt_h : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj
            ((θ.app ⟨op T⟩).toFunctor.obj x)) =
          A.obj.map (Limits.pullback.snd (𝒰.f a) u).op
            (pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)) :=
        pt_map A.obj (Limits.pullback.snd (𝒰.f a) u)
          ((θ.app ⟨op T⟩).toFunctor.obj x)
      exact (hnat_h.trans hpt_h).symm.trans hH
    exact hL.trans hR.symm
  refine ⟨φ0, hMod0, ?_⟩
  intro φ' hφ'
  obtain ⟨m'⟩ := hφ'
  have hlocal' : ∀ a : 𝒰.I₀, AlgSpace.ofScheme.map (𝒰.f a) ≫ φ' = φ a := by
    intro a
    apply hφuniq a
    refine modification_pointwise_iff.mpr ?_
    intro T y
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝒰.f a) ≫ φ').hom)).app
            ⟨op T⟩).toFunctor.obj y) =
      pt A.obj ((((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ).app ⟨op T⟩).toFunctor.obj y)
    have h1 : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝒰.f a) ≫ φ').hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        φ'.hom.app (op T)
          (pt (yoneda.obj (Spec (𝒰.X a)))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom
                (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).app
              ⟨op T⟩).toFunctor.obj y) ≫ 𝒰.f a) := rfl
    have hm' := modification_pointwise_iff.mp ⟨m'⟩ T
      (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)
    have hm'pt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) =
        pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) := hm'
    have h2 : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) =
        φ'.hom.app (op T)
          (pt (yoneda.obj P)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij βP).app
              ⟨op T⟩).toFunctor.obj
              (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y))) := rfl
    rw [hρpt (Spec (𝒰.X a)) (𝒰.f a) T y] at h2
    rw [h1, ← h2, hm'pt]
    rfl
  have hlocal0 : ∀ a : 𝒰.I₀, AlgSpace.ofScheme.map (𝒰.f a) ≫ φ0 = φ a := by
    intro a
    apply (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A).injective
    rw [AlgSpace.homFromSchemeEquiv_precomp, AlgSpace.homFromSchemeEquiv_apply,
      AlgSpace.homFromSchemeEquiv_apply, glueBaseChange_map_id φ0 (𝒰.f a)]
    exact hRestriction a (Spec (𝒰.X a)) (𝟙 (Spec (𝒰.X a)))
  have hSheafP : Presieve.IsSheafFor A.obj
      (Presieve.ofArrows (fun a => Spec (𝒰.X a)) 𝒰.f) := by
    have hIsSheaf : Presheaf.IsSheaf Scheme.fppfTopology A.obj := A.property.isSheaf
    have hIsSheaf' : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
      (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A.obj).1 hIsSheaf
    exact hIsSheaf'.isSheafFor_of_mem_precoverage hBfppfP
  have hsec : φ'.hom.app (op P) (𝟙 P) = φ0.hom.app (op P) (𝟙 P) := by
    apply hSheafP.isSeparatedFor.ext
    intro Wc gc hgc
    obtain ⟨a⟩ := hgc
    rw [glueBaseChange_map_id φ' (𝒰.f a), glueBaseChange_map_id φ0 (𝒰.f a)]
    have h1 : φ'.hom.app (op (Spec (𝒰.X a))) (𝒰.f a) =
        (φ a).hom.app (op (Spec (𝒰.X a))) (𝟙 (Spec (𝒰.X a))) := by
      have h := congrArg (fun χ : AlgSpace.ofScheme.obj (Spec (𝒰.X a)) ⟶ A =>
        χ.hom.app (op (Spec (𝒰.X a))) (𝟙 (Spec (𝒰.X a)))) (hlocal' a)
      exact h
    have h2 : φ0.hom.app (op (Spec (𝒰.X a))) (𝒰.f a) =
        (φ a).hom.app (op (Spec (𝒰.X a))) (𝟙 (Spec (𝒰.X a))) := by
      have h := congrArg (fun χ : AlgSpace.ofScheme.obj (Spec (𝒰.X a)) ⟶ A =>
        χ.hom.app (op (Spec (𝒰.X a))) (𝟙 (Spec (𝒰.X a)))) (hlocal0 a)
      exact h
    rw [h1, h2]
  apply (AlgSpace.homFromSchemeEquiv P A).injective
  rw [AlgSpace.homFromSchemeEquiv_apply, AlgSpace.homFromSchemeEquiv_apply]
  exact hsec



end HodgeAtoms.Stack
