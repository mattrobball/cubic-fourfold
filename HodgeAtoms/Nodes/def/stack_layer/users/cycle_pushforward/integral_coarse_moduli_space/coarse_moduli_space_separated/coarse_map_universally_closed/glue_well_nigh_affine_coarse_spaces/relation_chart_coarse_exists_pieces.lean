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
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The saturated affine pieces of one double chart `W' ×_X W''` and their affine coarse
schemes: the presentation of
`glue_wellNighAffine_coarseSpaces_relationChartPresentation` applied to the pair
`(W', W'')`, with each open substack `O k` shown algebraic (an open substack of the
algebraic double chart) and given its affine coarse scheme by
`wellNighAffine_coarse_affine`. This is the piece-wise input for glueing the coarse
scheme of the double chart in
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExists`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_pieces"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsPieces (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W' W'' : StackInGroupoids.{u})
    (hW' : IsAlgebraicStack W') (hW'' : IsAlgebraicStack W'')
    (V' V'' : Scheme.{u})
    (hV' : IsAffine V') (hV'' : IsAffine V'')
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v'' : StackInGroupoids.Hom (schemeStack V'') W'')
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv'' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W''),
      ∃ (R : SpaceRep v'' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (hf'_et : IsRepresentableWith (HoldsViaSome @Etale) f')
    (hf'_sep : IsRepresentableWith IsSeparatedHom f')
    (hf'_stab : IsStabilizerPreserving f')
    (hf''_et : IsRepresentableWith (HoldsViaSome @Etale) f'')
    (hf''_sep : IsRepresentableWith IsSeparatedHom f'')
    (hf''_stab : IsStabilizerPreserving f'') :
    ∃ (S : Scheme.{u}) (q : S ⟶ V'), Etale q ∧ IsSeparated q ∧
      ∃ (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f'')),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (s.vcomp (TauCeti.Stack.twoFiberProduct.fst (f' ) (f'')))
          ((ofPresheafHom (yoneda.map q)).vcomp v')) ∧
        (∀ (T : Scheme.{u})
          (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
          ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
        ∃ (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
          (ι : ∀ k, A k ⟶ S),
          (∀ k, IsOpenImmersion (ι k)) ∧
          (∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x) ∧
          (∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
            Nonempty
              ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
                (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
            ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂)) ∧
          ∃ (O : K → StackInGroupoids.{u})
            (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
            (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k)),
            (∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
              (ofPresheafHom (yoneda.map (ι k))) (o k) s) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
              ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) (O k)),
              ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧
                IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
            ∃ (U : K → Scheme.{u})
              (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
              (qq : ∀ k, A k ⟶ U k),
              (∀ k, IsAffine (U k)) ∧
              (∀ k, IsIntegralHom (qq k)) ∧
              (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
                ((a k).vcomp (w k))
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (qq k))))) ∧
              (∀ k (A' : AlgSpace.{u})
                (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
                ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
                  Nonempty (Pseudofunctor.StrongTrans.Modification
                    ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) := by
  classical
  let W2 : ULift.{u} Bool → StackInGroupoids.{u} :=
    fun i => match i.down with | true => W' | false => W''
  let V2 : ULift.{u} Bool → Scheme.{u} :=
    fun i => match i.down with | true => V' | false => V''
  have hV2 : ∀ i, IsAffine (V2 i) := by
    rintro ⟨b⟩; cases b
    · exact hV''
    · exact hV'
  let v2 : ∀ i, StackInGroupoids.Hom (schemeStack (V2 i)) (W2 i) :=
    fun i => match i with | ⟨true⟩ => v' | ⟨false⟩ => v''
  have hv2 : ∀ (i : ULift.{u} Bool) (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (W2 i)),
      ∃ (R : SpaceRep (v2 i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    rintro ⟨b⟩ T t; cases b
    · exact hv'' T t
    · exact hv' T t
  let f2 : ∀ i, StackInGroupoids.Hom (W2 i) X :=
    fun i => match i with | ⟨true⟩ => f' | ⟨false⟩ => f''
  have hfEt2 : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f2 i) := by
    rintro ⟨b⟩; cases b
    · exact hf''_et
    · exact hf'_et
  have hfSep2 : ∀ i, IsRepresentableWith IsSeparatedHom (f2 i) := by
    rintro ⟨b⟩; cases b
    · exact hf''_sep
    · exact hf'_sep
  obtain ⟨S, q, hqEt, hqSep, s, hmod, hsrep, K, A, hA, ι, hιopen, hιcov, hsat,
    O, o, a, hcart, hopen, hfin⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation X W2 V2 hV2 v2 hv2 f2
      hfEt2 hfSep2 ⟨true⟩ ⟨false⟩
  have hD : IsAlgebraicStack (twoFibreProductStack f' f'') :=
    twoFibreProduct_isAlgebraicStack f' f'' hW' hX hW''
  have hOalg : ∀ k, IsAlgebraicStack (O k) := fun k =>
    isAlgebraicStack_of_open_substack (o k) hD
      ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hopen k T t
        exact ⟨R, Z, e, p, h⟩⟩
  choose U w qq hUaff hqqint hqqmod hwinit using fun k =>
    wellNighAffine_coarse_affine (O k) (hOalg k) (A k) (hA k) (a k) (hfin k)
  exact ⟨S, q, hqEt, hqSep, s, hmod, hsrep, K, A, hA, ι, hιopen, hιcov, hsat, O, o, a,
    hcart, hopen, hfin, U, w, qq, hUaff, hqqint, hqqmod, hwinit⟩

end HodgeAtoms.Stack
