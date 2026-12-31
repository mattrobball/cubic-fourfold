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
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.universally_closed_affine_of_separated_quasi_finite_to_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_lift
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Presentation data for the pulled-back presentation: in the situation of the
relation-chart step, given the initial pairwise chart map for `(i, j)`, an affine scheme
`B` and a morphism `b : B -> M i j`, there is a scheme `S` presenting the double chart
`W i ×_X W j` (with the finite, flat, locally of finite presentation, surjective
representation property), a scheme morphism `σ : S ⟶ M i j` compatible with the
presentation followed by `ψij`, and an affine scheme `P` with `πS : P ⟶ S` and
`p1 : P ⟶ B` forming a pullback square over `M i j` (`P` realizes `S ×_{M i j} B`),
together with `vS : h_P ⟶` (the 2-fibre product of the double
chart and `B` over `M i j`) whose first projection is a modification of `πS` followed by
the presentation and whose second projection is a modification of the morphism induced
by `p1`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_presentation_data"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_presentation_data (X : StackInGroupoids.{u})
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
    {i j : I}
    {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ M i j}
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (_hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (S : Scheme.{u}) (σ : S ⟶ M i j)
      (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack (f i) (f j))),
      (∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
        ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (s.vcomp ψij) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ))) ∧
      ∃ (P : Scheme.{u}) (_hP : IsAffine P) (πS : P ⟶ S) (p1 : P ⟶ B),
        IsPullback πS p1 σ b ∧
        ∃ vS : StackInGroupoids.Hom (schemeStack P)
            (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
              (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (vS.vcomp (TauCeti.Stack.twoFiberProduct.fst ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS)).vcomp s)) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (vS.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) := by
  classical
  obtain ⟨S, g, hg_et, hg_sep, s, _hgmod, hsrep, _K, _A, _hA, _ι, -, -, -, -⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation X W V hV v hv f hf_et hf_sep i j
  haveI : Etale g := hg_et
  haveI : IsSeparated g := hg_sep
  haveI : LocallyQuasiFinite g := LocallyQuasiFinite.of_formallyUnramified g
  obtain ⟨σ, hσmod⟩ := schemeStackStrongTrans_exists_yonedaMap (s.vcomp ψij)
  haveI : UniversallyClosed σ :=
    (coarseInduced_etale_of_wellNighAffineTarget_separatedCover_atlas
      (twoFibreProductStack (f i) (f j)) S s hsrep (V i) (hV i) g hg_et hg_sep (M i j) ψij
      _hψij_init σ hσmod).2
  have hσaff : IsAffineHom σ :=
    universallyClosed_isAffineHom_of_isSeparated_locallyQuasiFinite_to_affine
      (σ := σ) (g := g) (hV i)
  have hσeq : s.vcomp ψij = HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ) :=
    strongTrans_eq_of_modification_ofAlgSpace (M := AlgSpace.ofScheme.obj (M i j))
      (η := s.vcomp ψij)
      (θ := HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ)) hσmod
  have hhom : homOfStrongTrans (s.vcomp ψij) = yoneda.map σ :=
    (congrArg homOfStrongTrans hσeq).trans
      (show homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ))
        = yoneda.map σ from rfl)
  refine ⟨S, σ, s, hsrep, hσmod, pullback σ b, ?_, pullback.fst σ b, pullback.snd σ b,
    IsPullback.of_hasPullback σ b, ?_⟩
  · haveI : IsAffineHom σ := hσaff
    haveI : IsAffine B := _hB
    haveI : IsAffineHom (pullback.snd σ b) := inferInstance
    exact isAffine_of_isAffineHom (pullback.snd σ b)
  · have heq : yoneda.map (pullback.fst σ b) ≫ homOfStrongTrans (s.vcomp ψij)
        = yoneda.map (pullback.snd σ b) ≫ (AlgSpace.ofScheme.map b).hom := by
      rw [hhom, ← yoneda.map_comp, pullback.condition, yoneda.map_comp]
      rfl
    obtain ⟨vS, hvS1, hvS2⟩ := presentationPullbackLift
      (twoFibreProductStack (f i) (f j))
      (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j))
          (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      S B (pullback σ b) s (AlgSpace.ofScheme.obj (M i j)) ψij
      (AlgSpace.ofScheme.map b).hom
      (TauCeti.Stack.twoFiberProduct.fst ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      (TauCeti.Stack.twoFiberProduct.snd ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      (stackTwoFibreProductCartesianCell_isTwoCartesian _ _)
      (pullback.fst σ b) (pullback.snd σ b) heq
    obtain ⟨hvS1⟩ := hvS1
    obtain ⟨hvS2⟩ := hvS2
    exact ⟨vS,
      ⟨(@Iso.hom _ Pseudofunctor.StrongTrans.homCategory _ _ hvS1).as⟩,
      ⟨(@Iso.hom _ Pseudofunctor.StrongTrans.homCategory _ _ hvS2).as⟩⟩

end HodgeAtoms.Stack
