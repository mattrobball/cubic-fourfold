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
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_pieces_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_pieces_piece_coarse
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_pieces_piece_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_pieces_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Covering pieces for Tag 0DUS (`coarseInduced_etale_of_wellNighAffineTarget`): in the
setting of that lemma, `Y'` is covered by open substacks `O k` obtained from invariant
affine opens of the pullback presentation `Y' ×_Y V`, each `O k` is well-nigh affine via
an affine presentation `a k`, its affine coarse scheme `U k` maps to `M` by an open
immersion `e k`, the `e k` jointly cover `M` on points, and the composite `O k → Y`
(through `o k` and `h`) is representable étale and stabilizer-preserving. This is the
covering step of the proof of Stacks Project Tag 0DUS. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_pieces"]
theorem coarseInduced_etale_of_wellNighAffineTarget_pieces (Y' Y : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) Y)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u}) (hU : IsAffine U)
    (w : StackInGroupoids.Hom Y (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (h : StackInGroupoids.Hom Y' Y)
    (hh_et : IsRepresentableWith (HoldsViaSome @Etale) h)
    (hh_sep : IsRepresentableWith IsSeparatedHom h)
    (hh_stab : IsStabilizerPreserving h)
    (m : M ⟶ U)
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      ((h).vcomp w))) :
    ∃ (K : Type u) (Uk : K → Scheme.{u}) (e : ∀ k, Uk k ⟶ M)
      (O : K → StackInGroupoids.{u})
      (o : ∀ k, StackInGroupoids.Hom (O k) Y')
      (wk : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (Uk k)))
      (Ak : K → Scheme.{u}) (hAk : ∀ k, IsAffine (Ak k))
      (a : ∀ k, StackInGroupoids.Hom (schemeStack (Ak k)) (O k)),
      (∀ k, IsAffine (Uk k)) ∧
      (∀ k (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) Y'),
        ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
          (p : Z ⟶ T),
          ei.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
      (∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
        ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
          (p : Z ⟶ T),
          ei.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∀ k (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj (Uk k) ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h')) ∧
      (∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((o k).vcomp c)
        ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k)))))) ∧
      (∀ k, IsOpenImmersion (e k)) ∧
      (∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (e k).base y = x) ∧
      (∀ k, IsRepresentableWith (HoldsViaSome @Etale) ((o k).vcomp h) ∧
        IsStabilizerPreserving ((o k).vcomp h)) := by
  classical
  -- Equality of strong transformations into an algebraic-space stack from a modification.
  have eq_of_mod : ∀ {Yt : StackInGroupoids.{u}} {At : AlgSpace.{u}}
      {η θ : StackInGroupoids.Hom Yt (ofAlgSpace At)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    intro Yt At η θ hmod
    obtain ⟨μ⟩ := hmod
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq At.obj ((μ.app ⟨op T⟩).toNatTrans.app x)
  -- Step 1: the pullback presentation and its saturated affine pieces.
  obtain ⟨P, gP, hgP_et, hgP_sep, vP, hvP, hcartP, hmodP, K, Ak, hAk, ι, hιopen,
    hιcov, hsat, O, o, a, hcartO, hoop, hafin⟩ :=
    coarseInduced_etale_of_wellNighAffineTarget_pieces_presentation
      Y' Y V hV v hv h hh_et hh_sep
  -- Step 2: one affine coarse piece at a time.
  have hB : ∀ k, ∃ (Uk : Scheme.{u}) (wk : StackInGroupoids.Hom (O k) (schemeStack Uk))
      (ek : Uk ⟶ M) (qk : Ak k ⟶ Uk) (pM : P ⟶ M),
      IsAffine Uk ∧ IsIntegralHom qk ∧ Surjective qk ∧
      (∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h')) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((a k).vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((o k).vcomp c) (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM))) ∧
      qk ≫ ek = ι k ≫ pM := fun k =>
    coarseInduced_etale_of_wellNighAffineTarget_pieceCoarse
      Y' M c hc_init P vP (Ak k) (hAk k) (ι k) (O k) (o k) (a k) (hcartO k) (hafin k)
  choose Uk wk ek qk pM hUk hqint hqsurj hwkinit hqmod hcompat hpMmod hqeq using hB
  -- The morphism `pM` is independent of the piece.
  obtain ⟨pM0, hpM0mod⟩ := schemeStackStrongTrans_exists_yonedaMap (vP.vcomp c)
  have hpMk : ∀ k, pM k = pM0 := by
    intro k
    have e1 := @eq_of_mod (schemeStack P) (AlgSpace.ofScheme.obj M) (vP.vcomp c)
      (ofPresheafHom (yoneda.map (pM k))) (hpMmod k)
    have e2 := @eq_of_mod (schemeStack P) (AlgSpace.ofScheme.obj M) (vP.vcomp c)
      (ofPresheafHom (yoneda.map pM0)) hpM0mod
    have hpt := congrArg (fun η : StackInGroupoids.Hom (schemeStack P)
      (schemeStack M) => pt (yoneda.obj M)
        ((η.app ⟨op P⟩).toFunctor.obj ⟨⟨𝟙 P⟩⟩)) (e1.symm.trans e2)
    change 𝟙 P ≫ pM k = 𝟙 P ≫ pM0 at hpt
    simp only [Category.id_comp] at hpt
    exact hpt
  have hqeq0 : ∀ k, qk k ≫ ek k = ι k ≫ pM0 := fun k => by rw [hqeq k, hpMk k]
  -- Step 3: each `ek` is an open immersion, and the `ek` jointly cover `M`.
  have heopen : ∀ k, IsOpenImmersion (ek k) := fun k =>
    coarseInduced_etale_of_wellNighAffineTarget_pieceOpen
      Y' M c hc_init P vP hvP V hV gP hgP_et hgP_sep (Ak k) (hAk k) (ι k) (hιopen k)
      (hsat k) (O k) (o k) (a k) (hcartO k) (hafin k) (hoop k) (Uk k) (hUk k)
      (wk k) (hwkinit k) (qk k) (hqint k) (hqsurj k) (hqmod k) (ek k) (pM k)
      (hpMmod k) (hcompat k) (hqeq k)
  have hpM0surj : Surjective pM0 :=
    (coarseInduced_etale_of_wellNighAffineTarget_separatedCover_atlas
      Y' P vP hvP V hV gP hgP_et hgP_sep M c hc_init pM0 hpM0mod).1
  have hcover : ∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (ek k).base y = x :=
    coarseInduced_etale_of_wellNighAffineTarget_piecesCover
      Y' M c hc_init P vP hvP pM0 hpM0mod hpM0surj K Ak ι hιopen hιcov Uk ek qk hqsurj hqeq0
  -- Step 4: the composites `O k → Y' → Y` are representable étale and
  -- stabilizer-preserving.
  have ho_rep : ∀ k, IsRepresentableWith
      (fun Yt T (r : Yt ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Yt) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) (o k) :=
    fun k => ⟨(O k).isGroupoid, Y'.isGroupoid, fun T t => hoop k T t⟩
  have ho_et : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k) := by
    intro k
    refine ⟨(O k).isGroupoid, Y'.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hp, hopen⟩ := hoop k T t
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    show Etale (yoneda.preimage (e.hom ≫ R.toBase))
    rw [hp, yoneda.preimage_map]
    haveI := hopen
    infer_instance
  have hog : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) ((o k).vcomp h) ∧
      IsStabilizerPreserving ((o k).vcomp h) := by
    intro k
    refine ⟨compositionRepresentableEtale (o k) h (ho_et k) hh_et, ?_⟩
    have h1 := isStabilizerPreserving_of_isRepresentableOpenImmersion (ho_rep k)
    rw [isStabilizerPreserving_iff] at h1 ⊢
    intro T x
    exact (((isStabilizerPreserving_iff h).mp hh_stab) T
      (((o k).app ⟨op T⟩).toFunctor.obj x)).comp (h1 T x)
  exact ⟨K, Uk, ek, O, o, wk, Ak, hAk, a, hUk, hoop, hafin, hwkinit, hcompat,
    heopen, hcover, hog⟩

end HodgeAtoms.Stack
