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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_surj_of_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_open_cover_factor_through_union

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The saturated affine pieces of one double chart and their comparison maps to its
coarse scheme `M`: the presentation
`glue_wellNighAffine_coarseSpaces_relationChartPresentation` gives, for each saturated
affine piece, an open substack `O k` of the double chart (openness of `o k` stated in
the same `SpaceRep` form as in `relationChartPresentation`) with an affine presentation
`a k`, and `wellNighAffine_coarse_affine` gives its affine coarse scheme `Uk` with
initial map `w k`; initiality of `w k` applied to `O k → M` gives the comparison map
`e k : Uk ⟶ M`, compatible with `c` through `o k` and `w k` up to modification. Each
`e k` is an open immersion (the coarse scheme of an open substack is open in the
coarse scheme of the ambient stack) and the `e k` are jointly surjective on points:
the union of their images is the open subscheme of `M` through which `c` factors
when restricted to the pieces covering the double chart, so initiality of `c` by
uniqueness forces the union to be all of `M`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover
    (X : StackInGroupoids.{u})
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
    (hf''_stab : IsStabilizerPreserving f'')
    (U' U'' : Scheme.{u})
    (hU' : IsAffine U') (hU'' : IsAffine U'')
    (w' : StackInGroupoids.Hom W' (schemeStack U'))
    (w'' : StackInGroupoids.Hom W'' (schemeStack U''))
    (hw'_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw''_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W'' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U'' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w'').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (mi : M ⟶ U') (mj : M ⟶ U'')
    (hmi : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')))
    (hmj : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w''))) :
    ∃ (K : Type u) (Uk : K → Scheme.{u}) (e : ∀ k, Uk k ⟶ M)
      (O : K → StackInGroupoids.{u})
      (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
      (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (Uk k)))
      (Ak : K → Scheme.{u}) (hAk : ∀ k, IsAffine (Ak k))
      (a : ∀ k, StackInGroupoids.Hom (schemeStack (Ak k)) (O k)),
      (∀ k, IsAffine (Uk k)) ∧
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
        ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
          (p : Z ⟶ T),
          ei.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
      (∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
        ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
          (p : Z ⟶ T),
          ei.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∀ k (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj (Uk k) ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) ∧
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((o k).vcomp c)
        ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k)))))) ∧
      (∀ k, IsOpenImmersion (e k)) ∧
      (∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (e k).base y = x) := by
  classical
  -- The presentation step for the pair `(W', W'')`, via the `Bool` family.
  let Wb : ULift.{u} Bool → StackInGroupoids.{u} := fun b => cond b.down W'' W'
  let Vb : ULift.{u} Bool → Scheme.{u} := fun b => cond b.down V'' V'
  let vb : ∀ b, StackInGroupoids.Hom (schemeStack (Vb b)) (Wb b) :=
    fun b => match b with | ⟨false⟩ => v' | ⟨true⟩ => v''
  let hvb : ∀ b (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (Wb b)),
      ∃ (R : SpaceRep (vb b) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p :=
    fun b => match b with | ⟨false⟩ => hv' | ⟨true⟩ => hv''
  let fb : ∀ b, StackInGroupoids.Hom (Wb b) X :=
    fun b => match b with | ⟨false⟩ => f' | ⟨true⟩ => f''
  let hVb : ∀ b, IsAffine (Vb b) :=
    fun b => match b with | ⟨false⟩ => hV' | ⟨true⟩ => hV''
  let hfetb : ∀ b, IsRepresentableWith (HoldsViaSome @Etale) (fb b) :=
    fun b => match b with | ⟨false⟩ => hf'_et | ⟨true⟩ => hf''_et
  let hfsepb : ∀ b, IsRepresentableWith IsSeparatedHom (fb b) :=
    fun b => match b with | ⟨false⟩ => hf'_sep | ⟨true⟩ => hf''_sep
  obtain ⟨S, qS, hq_et, hq_sep, s, hmodfst, hs_rep, K, Ak, hAk, ιk,
      hιopen, hιcov, hsat, Ok, ok, ak, hcart, ho_open, ha_fin⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation X Wb Vb hVb vb hvb fb
      hfetb hfsepb ⟨false⟩ ⟨true⟩
  -- Each saturated piece is an algebraic stack (open substack of the double chart).
  have hDalg : IsAlgebraicStack (twoFibreProductStack f' f'') :=
    twoFibreProduct_isAlgebraicStack f' f'' hW' hX hW''
  have hOk : ∀ k, IsAlgebraicStack (Ok k) := by
    intro k
    apply isAlgebraicStack_of_open_substack (ok k) hDalg
    refine ⟨(Ok k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, hp⟩ := ho_open k T t
    exact ⟨R, Z, e, p, he, hp⟩
  -- The affine coarse scheme of each piece and its comparison map to `M`.
  have hpiece : ∀ k, ∃ (Uk : Scheme.{u})
      (wk : StackInGroupoids.Hom (Ok k) (schemeStack Uk)) (qk : Ak k ⟶ Uk) (ek : Uk ⟶ M),
      IsAffine Uk ∧ IsIntegralHom qk ∧ Surjective qk ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ak k).vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ok k).vcomp c)
        ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))) ∧
      (∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom (Ok k) (ofAlgSpace B)),
        ∃! δ : AlgSpace.ofScheme.obj Uk ⟶ B,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h)) := by
    intro k
    obtain ⟨Uk, wk, qk, hUk, hqint, hmod, hinit⟩ :=
      wellNighAffine_coarse_affine (Ok k) (hOk k) (Ak k) (hAk k) (ak k) (ha_fin k)
    have hvrep : IsRepresentableWith
        (fun Y T (g : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ g = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (ak k) :=
      ⟨(schemeStack (Ak k)).isGroupoid, (Ok k).isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := ha_fin k T t
        exact ⟨R, Z, e, p, h⟩⟩
    have haff : ∀ (A' : Scheme.{u}) (_hA' : IsAffine A')
        (h : StackInGroupoids.Hom (Ok k) (schemeStack A')),
        ∃! d' : Uk ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))) h) := by
      intro A' _ h
      obtain ⟨δ, hδ, hδuniq⟩ := hinit (AlgSpace.ofScheme.obj A') h
      let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
      refine ⟨FF.preimage δ, ?_, ?_⟩
      · obtain ⟨μ⟩ := hδ
        have hdmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
        have hdhom : δ.hom = yoneda.map (FF.preimage δ) := by
          rw [← hdmap]
          simpa using AlgSpace.ofScheme_map_hom (FF.preimage δ)
        rw [hdhom] at μ
        exact ⟨μ⟩
      · intro d' hd'
        obtain ⟨μ⟩ := hd'
        have hδ' : Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map d').hom)) h) := by
          rw [AlgSpace.ofScheme_map_hom d']
          exact ⟨μ⟩
        obtain ⟨μδ⟩ := hδ'
        have hmap : AlgSpace.ofScheme.map d' = δ := hδuniq _ ⟨μδ⟩
        calc d' = FF.preimage (AlgSpace.ofScheme.map d') := (FF.preimage_map d').symm
          _ = FF.preimage δ := congrArg FF.preimage hmap
    have hqsurj : Surjective qk :=
      wellNighAffine_coarse_spaces_q_surjective (Ok k) (hOk k) (Ak k) (hAk k) (ak k) hvrep
        Uk wk qk hUk hqint hmod haff
    obtain ⟨δ, hδ, -⟩ := hinit (AlgSpace.ofScheme.obj M) ((ok k).vcomp c)
    let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
    refine ⟨Uk, wk, qk, FF.preimage δ, hUk, hqint, hqsurj, hmod, ?_, hinit⟩
    obtain ⟨μ⟩ := hδ
    have hdmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
    have hdhom : δ.hom = yoneda.map (FF.preimage δ) := by
      rw [← hdmap]
      simpa using AlgSpace.ofScheme_map_hom (FF.preimage δ)
    rw [hdhom] at μ
    exact @strongTransModification_symm_ofPresheaf _
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj M)) (yoneda.obj M) _ _ μ
  choose Uk wk qk ek hUk hqint hqsurj hmodawq hcompat hwinit using hpiece
  -- Each comparison map is an open immersion (saturated-piece step).
  have heopen : ∀ k, IsOpenImmersion (ek k) := fun k =>
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion
      X hX W' W'' hW' hW'' V' V'' hV' hV'' v' v'' hv' hv'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
      U' U'' hU' hU'' w' w'' hw'_init hw''_init M c hc_init mi mj hmi hmj
      S qS s (Ak k) (hAk k) (ιk k) (Ok k) (ok k) (ak k) (Uk k) (wk k) (qk k) (ek k)
      hq_et hq_sep hmodfst hs_rep (hιopen k) (hsat k) (hcart k) (ho_open k) (ha_fin k)
      (hOk k) (hUk k) (hwinit k) (hqint k) (hqsurj k) (hmodawq k) (hcompat k)
  -- The pieces cover `M`: `c` factors through the union of the images of the `ek`.
  obtain ⟨Wopen, cW, hfac, hWcov⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_factorThroughUnion
      X hX W' W'' hW' hW'' V' V'' hV' hV'' v' v'' hv' hv'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
      U' U'' hU' hU'' w' w'' hw'_init hw''_init M c hc_init mi mj hmi hmj
      S qS s K Ak hAk ιk Ok ok ak Uk wk qk ek
      hq_et hq_sep hmodfst hs_rep hιopen hιcov hsat hcart ho_open ha_fin
      (fun k => ⟨hOk k, hUk k⟩) hwinit hqsurj hmodawq hcompat heopen
  have hcover : ∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (ek k).base y = x := by
    intro x
    obtain ⟨y, hy⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_surj_of_factor
        c hc_init Wopen cW hfac x
    obtain ⟨k, y2, hy2⟩ := hWcov y
    exact ⟨k, y2, hy2.trans hy⟩
  exact ⟨K, Uk, ek, Ok, ok, wk, Ak, hAk, ak, hUk, ho_open, ha_fin, hwinit, hcompat,
    heopen, hcover⟩

end HodgeAtoms.Stack
