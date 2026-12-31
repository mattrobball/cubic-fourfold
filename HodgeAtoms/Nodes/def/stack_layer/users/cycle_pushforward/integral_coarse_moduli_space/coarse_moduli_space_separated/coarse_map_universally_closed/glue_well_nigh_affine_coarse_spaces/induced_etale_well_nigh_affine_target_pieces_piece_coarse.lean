module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- One covering piece for Tag 0DUS
(`coarseInduced_etale_of_wellNighAffineTarget_pieces`): for one saturated affine piece
`A` of the pullback presentation `vP : h_P → Y'`, with open substack `O`, the affine
coarse scheme `Uk` of `O` (Tag 0DUP/0DUR), the comparison `ek : Uk → M` induced by
`o ≫ c`, the scheme morphism `pM : P → M` induced by `vP ≫ c`, and the integral
surjective comparison `qk : A → Uk`, satisfying `qk ≫ ek = ι ≫ pM`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_pieces_piece_coarse"]
theorem coarseInduced_etale_of_wellNighAffineTarget_pieceCoarse
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (A : Scheme.{u}) (hA : IsAffine A) (ι : A ⟶ P)
    (O : StackInGroupoids.{u}) (o : StackInGroupoids.Hom O Y')
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) a
      (ofPresheafHom (yoneda.map ι)) o vP)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) :
    ∃ (Uk : Scheme.{u}) (wk : StackInGroupoids.Hom O (schemeStack Uk))
      (ek : Uk ⟶ M) (qk : A ⟶ Uk) (pM : P ⟶ M),
      IsAffine Uk ∧ IsIntegralHom qk ∧ Surjective qk ∧
      (∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h')) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (o.vcomp c) (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM))) ∧
      qk ≫ ek = ι ≫ pM := by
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
  -- Step 1: `O` is algebraic, via the flat, surjective presentation `a`.
  have hrep : ∀ (Pprop : MorphismProperty Scheme.{u}),
      (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
        IsFinite f → Flat f → LocallyOfFinitePresentation f → Surjective f → Pprop f) →
      IsRepresentableWith (HoldsViaSome Pprop) a := by
    intro Pprop hP
    refine ⟨(schemeStack A).isGroupoid, O.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := ha T t
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    show Pprop (yoneda.preimage (e.hom ≫ R.toBase))
    rw [hp]
    change Pprop (yoneda.preimage (yoneda.map p))
    rw [yoneda.preimage_map]
    exact hP p hfin hflat hlfp hsurj
  have hOalg : IsAlgebraicStack O :=
    (finiteInertia_sliceQuotientAlgebraic A O a
      (hrep (@Flat ⊓ @LocallyOfFinitePresentation) (fun f _ hf1 hf2 _ => ⟨hf1, hf2⟩))
      (hrep @Surjective (fun f _ _ _ hf3 => hf3))).1
  -- Step 2: the affine coarse scheme of `O` from Tag 0DUP/0DUR.
  obtain ⟨Uk, wk, qk, hUk, hqint, hqmod, hwk_init⟩ :=
    wellNighAffine_coarse_affine O hOalg A hA a ha
  -- Step 3: `qk` is surjective.
  have hv_rep : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) a :=
    ⟨(schemeStack A).isGroupoid, O.isGroupoid, fun T t => ha T t⟩
  have hqsurj : Surjective qk := by
    have haff : ∀ (A' : Scheme.{u}) (_hA' : IsAffine A')
        (h' : StackInGroupoids.Hom O (schemeStack A')),
        ∃! d : Uk ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) h') := by
      intro A' _ h'
      obtain ⟨δ, hδ, hδuniq⟩ := hwk_init (AlgSpace.ofScheme.obj A') h'
      let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
      refine ⟨FF.preimage δ, ?_, ?_⟩
      · have hmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
        rw [← hmap] at hδ
        exact hδ
      · intro d' hd'
        apply FF.map_injective
        rw [FF.map_preimage]
        exact hδuniq (AlgSpace.ofScheme.map d') hd'
    exact wellNighAffine_coarse_spaces_q_surjective O hOalg A hA a hv_rep Uk wk qk hUk
      hqint hqmod haff
  -- Step 4: the comparison `ek` from initiality of `wk`, and `pM` from `vP ≫ c`.
  obtain ⟨pM, hpMmod⟩ := schemeStackStrongTrans_exists_yonedaMap (vP.vcomp c)
  obtain ⟨δ0, hδ0, -⟩ := hwk_init (AlgSpace.ofScheme.obj M) (o.vcomp c)
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  let ek : Uk ⟶ M := FF.preimage δ0
  have hekmap : AlgSpace.ofScheme.map ek = δ0 := FF.map_preimage δ0
  have hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      (o.vcomp c) (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))) := by
    have hαβ : (yoneda.map ek : yoneda.obj Uk ⟶ yoneda.obj M) =
        (AlgSpace.ofScheme.map ek).hom := rfl
    rw [hαβ, hekmap]
    refine modification_pointwise_iff.mpr (fun T x => ?_)
    exact (modification_pointwise_iff.mp hδ0 T x).symm
  -- Step 5: `qk ≫ ek = ι ≫ pM`, by equality of the two strong transformations
  -- `h_A → h_M` both modification-related to `a ≫ o ≫ c`.
  have hcartmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp o) ((ofPresheafHom (yoneda.map ι)).vcomp vP)) := by
    obtain ⟨e⟩ := hcart.twoCell
    exact ⟨e.hom.as⟩
  have hmodηθ : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map qk)).vcomp (ofPresheafHom (yoneda.map ek)))
      ((ofPresheafHom (yoneda.map ι)).vcomp (ofPresheafHom (yoneda.map pM)))) := by
    refine modification_pointwise_iff.mpr (fun T x => ?_)
    obtain ⟨μ⟩ := hcartmod
    have h1 := modification_pointwise_iff.mp hqmod T x
    have h2 := modification_pointwise_iff.mp hcompat T
      ((a.app ⟨op T⟩).toFunctor.obj x)
    have hφ := hom_eq (yoneda.obj M)
      (((c.app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app x)))
    have h4 := modification_pointwise_iff.mp hpMmod T
      (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)
    calc pt (yoneda.obj M)
          ((((ofPresheafHom (yoneda.map qk)).vcomp
            (ofPresheafHom (yoneda.map ek))).app ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj Uk)
            (((ofPresheafHom (yoneda.map qk)).app ⟨op T⟩).toFunctor.obj x) ≫ ek := rfl
      _ = pt (yoneda.obj Uk)
            (((a.vcomp wk).app ⟨op T⟩).toFunctor.obj x) ≫ ek :=
          congrArg (· ≫ ek) h1.symm
      _ = pt (yoneda.obj M)
            (((wk.vcomp (ofPresheafHom (yoneda.map ek))).app ⟨op T⟩).toFunctor.obj
              ((a.app ⟨op T⟩).toFunctor.obj x)) := rfl
      _ = pt (yoneda.obj M)
            (((o.vcomp c).app ⟨op T⟩).toFunctor.obj
              ((a.app ⟨op T⟩).toFunctor.obj x)) := h2.symm
      _ = pt (yoneda.obj M)
            (((vP.vcomp c).app ⟨op T⟩).toFunctor.obj
              (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)) := hφ
      _ = pt (yoneda.obj M)
            (((ofPresheafHom (yoneda.map pM)).app ⟨op T⟩).toFunctor.obj
              (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)) := h4
      _ = pt (yoneda.obj M)
            ((((ofPresheafHom (yoneda.map ι)).vcomp
              (ofPresheafHom (yoneda.map pM))).app ⟨op T⟩).toFunctor.obj x) := rfl
  have hqk_eq : qk ≫ ek = ι ≫ pM := by
    have hηθ := @eq_of_mod (schemeStack A) (AlgSpace.ofScheme.obj M)
      ((ofPresheafHom (yoneda.map qk)).vcomp (ofPresheafHom (yoneda.map ek)))
      ((ofPresheafHom (yoneda.map ι)).vcomp (ofPresheafHom (yoneda.map pM))) hmodηθ
    have hpt := congrArg (fun η : StackInGroupoids.Hom (schemeStack A)
      (schemeStack M) => pt (yoneda.obj M)
        ((η.app ⟨op A⟩).toFunctor.obj ⟨⟨𝟙 A⟩⟩)) hηθ
    change 𝟙 A ≫ qk ≫ ek = 𝟙 A ≫ ι ≫ pM at hpt
    simp only [Category.id_comp] at hpt
    exact hpt
  exact ⟨Uk, wk, ek, qk, pM, hUk, hqint, hqsurj, hwk_init, hqmod, hcompat, hpMmod, hqk_eq⟩

end HodgeAtoms.Stack
