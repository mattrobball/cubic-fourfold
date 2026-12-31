module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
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
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent.local_maps_glue
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Open base-change initiality for a single well-nigh affine piece, with the
concrete finite relation presentation kept: `a : h_A ⟶ O` represents every
2-fibre product by a scheme finite, flat, locally of finite presentation and
surjective over the test scheme (`hfin`), so the kernel pair of `a` is a
finite locally free groupoid on the affine scheme `A`; `qq : A ⟶ U` is the
invariant quotient map of that groupoid (the `w`-point of the tautological
object, invariant under isomorphisms in `O` between `a`-points), and `f : V ⟶ U`
is an open immersion, so `V` is a saturated open for `qq`. Then the second
projection from `O ×_U V` to `V` is initial among morphisms to algebraic
spaces. The proof restricts the finite groupoid and its invariant quotient to
the saturated open `qq ⁻¹ V` in `A` and descends along the actual finite flat
cover on `A`; it does not assume that bare initiality of `w` survives
restriction to opens. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality_open_basechange_initial"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitialityOpenBasechangeInitial
    (O : StackInGroupoids.{u})
    (A U V : Scheme.{u}) (hA : IsAffine A)
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hfin : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (w : StackInGroupoids.Hom O (schemeStack U))
    (hwinit : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : A ⟶ U)
    (hqq : pt (yoneda.obj U)
        (((w).app ⟨op A⟩).toFunctor.obj
          (((a).app ⟨op A⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 A))))) = qq)
    (hqqinv : ∀ (T : Scheme.{u}) (x₁ x₂ : T ⟶ A),
      Nonempty ((((ofPresheafHom (yoneda.map x₁)).vcomp a).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map x₂)).vcomp a).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) →
      x₁ ≫ qq = x₂ ≫ qq)
    (f : V ⟶ U) (hf : IsOpenImmersion f) :
    ∀ (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom
        (twoFibreProductStack w
          (show StackInGroupoids.Hom (schemeStack V) (schemeStack U)
            from ofPresheafHom (yoneda.map f))) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj V ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
            (show StackInGroupoids.Hom (schemeStack V) (schemeStack U)
              from ofPresheafHom (yoneda.map f)))).vcomp
            (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  classical
  -- The finite flat presentation makes `O` an algebraic stack.
  have haFlatLfp : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a := by
    refine ⟨(schemeStack A).isGroupoid, O.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hcomm, -, hflat, hlfp, -⟩ := hfin T t
    refine ⟨R, { U := Z, a := e.hom, isEtaleAtlas := EtaleAtlas.of_isIso e.hom }, ?_⟩
    show (@Flat ⊓ @LocallyOfFinitePresentation) (yoneda.preimage (e.hom ≫ R.toBase))
    rw [hcomm]
    simpa using ⟨hflat, hlfp⟩
  have haSurj : IsRepresentableWith (HoldsViaSome @Surjective) a := by
    refine ⟨(schemeStack A).isGroupoid, O.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hcomm, -, -, -, hsurj⟩ := hfin T t
    refine ⟨R, { U := Z, a := e.hom, isEtaleAtlas := EtaleAtlas.of_isIso e.hom }, ?_⟩
    show Surjective (yoneda.preimage (e.hom ≫ R.toBase))
    rw [hcomm]
    simpa using hsurj
  have hOalg : IsAlgebraicStack O :=
    (finiteInertia_sliceQuotientAlgebraic A O a haFlatLfp haSurj).1
  -- Representability form of `hfin` used by the well-nigh affine machinery.
  have hvRep : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack A).toSchPseudofunctor) (G := O.toSchPseudofunctor) a := by
    refine ⟨(schemeStack A).isGroupoid, O.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, h⟩ := hfin T t
    exact ⟨R, Z, e, p, h⟩
  -- `a` followed by `w` is the scheme map `qq`, up to modification.
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp w) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qq))) := by
    obtain ⟨q0, hmod0⟩ := schemeStackStrongTrans_exists_yonedaMap (a.vcomp w)
    have hq0 : q0 = qq := by
      have h2 : pt (yoneda.obj U) ((((a.vcomp w).app ⟨op A⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 A))))) = q0 := by
        have h := modification_pointwise_iff.mp hmod0 A (ULift.up (Discrete.mk (𝟙 A)))
        exact h.trans (CategoryTheory.Category.id_comp q0)
      rw [← hqq]
      exact h2.symm
    rw [hq0] at hmod0
    exact hmod0
  -- Affine-target initiality of `w`, from algebraic-space initiality.
  have haff : ∀ (T : Scheme.{u}) (_hT : IsAffine T)
      (h : StackInGroupoids.Hom O (schemeStack T)),
      ∃! d : U ⟶ T,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) h) := by
    intro T _hT h
    obtain ⟨σ, hσ, hσuniq⟩ := hwinit (AlgSpace.ofScheme.obj T) h
    refine ⟨yoneda.preimage σ.hom, ?_, ?_⟩
    · obtain ⟨m⟩ := hσ
      have hmap : yoneda.map (yoneda.preimage σ.hom) = σ.hom :=
        yoneda.map_preimage _
      rw [hmap]
      exact ⟨m⟩
    · intro d hdmod
      have hmodAlg : Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map d).hom)) h) := by
        rw [AlgSpace.ofScheme_map_hom]
        exact hdmod
      have heq := hσuniq (AlgSpace.ofScheme.map d) hmodAlg
      have hpre := congrArg (fun f : AlgSpace.ofScheme.obj U ⟶ AlgSpace.ofScheme.obj T =>
        yoneda.preimage f.hom) heq
      rw [AlgSpace.ofScheme_map_hom, yoneda.preimage_map] at hpre
      exact hpre
  -- Identify `U` with the affine coarse scheme of `O` from `wellNighAffine_coarse_affine`.
  obtain ⟨U', w', q', hU'aff, hq'int, hmod', hw'init⟩ :=
    wellNighAffine_coarse_affine O hOalg A hA a hfin
  obtain ⟨σ, hσmod, hσuniq⟩ := hwinit (AlgSpace.ofScheme.obj U') w'
  obtain ⟨τ, hτmod, hτuniq⟩ := hw'init (AlgSpace.ofScheme.obj U) w
  have mcomp : ∀ {P Q R : AlgSpace.{u}} (x : P ⟶ Q) (y : Q ⟶ R),
      Pseudofunctor.StrongTrans.Modification (HodgeAtoms.Stack.ofPresheafHom (x ≫ y).hom)
        ((HodgeAtoms.Stack.ofPresheafHom x.hom).vcomp
          (HodgeAtoms.Stack.ofPresheafHom y.hom)) := by
    intro P Q R x y
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp x.hom y.hom).hom.as
  obtain ⟨mσ⟩ := hσmod
  obtain ⟨mτ⟩ := hτmod
  have hidmodU : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U)))) w) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj U) (((w.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U)))).app
        ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)
    show (pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)) ≫ (𝟙 U) =
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)
    exact CategoryTheory.Category.comp_id _
  have hidmodU' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w'.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U')))) w') := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj U') (((w'.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U')))).app
        ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)
    show (pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)) ≫ (𝟙 U') =
      pt (yoneda.obj U') ((w'.app ⟨op T⟩).toFunctor.obj x)
    exact CategoryTheory.Category.comp_id _
  have hστ : σ ≫ τ = 𝟙 (AlgSpace.ofScheme.obj U) := by
    have hcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
        (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (σ ≫ τ).hom)) w) :=
      ⟨(Pseudofunctor.StrongTrans.whiskerLeft w ⟨mcomp σ τ⟩).as.vcomp
        ((Pseudofunctor.StrongTrans.associator w
            (HodgeAtoms.Stack.ofPresheafHom σ.hom)
            (HodgeAtoms.Stack.ofPresheafHom τ.hom)).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight ⟨mσ⟩
              (HodgeAtoms.Stack.ofPresheafHom τ.hom)).as.vcomp mτ))⟩
    have h := (hwinit (AlgSpace.ofScheme.obj U) w).unique hcomp hidmodU
    apply (AlgSpace.homFromSchemeEquiv U (AlgSpace.ofScheme.obj U)).injective
    rw [AlgSpace.homFromSchemeEquiv_apply, AlgSpace.homFromSchemeEquiv_apply, h]
    simp only [CategoryTheory.Category.id_comp]
    rfl
  have hτσ : τ ≫ σ = 𝟙 (AlgSpace.ofScheme.obj U') := by
    have hcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
        (w'.vcomp (HodgeAtoms.Stack.ofPresheafHom (τ ≫ σ).hom)) w') :=
      ⟨(Pseudofunctor.StrongTrans.whiskerLeft w' ⟨mcomp τ σ⟩).as.vcomp
        ((Pseudofunctor.StrongTrans.associator w'
            (HodgeAtoms.Stack.ofPresheafHom τ.hom)
            (HodgeAtoms.Stack.ofPresheafHom σ.hom)).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight ⟨mτ⟩
              (HodgeAtoms.Stack.ofPresheafHom σ.hom)).as.vcomp mσ))⟩
    have h := (hw'init (AlgSpace.ofScheme.obj U') w').unique hcomp hidmodU'
    apply (AlgSpace.homFromSchemeEquiv U' (AlgSpace.ofScheme.obj U')).injective
    rw [AlgSpace.homFromSchemeEquiv_apply, AlgSpace.homFromSchemeEquiv_apply, h]
    simp only [CategoryTheory.Category.id_comp]
    rfl
  let eU : U ⟶ U' := yoneda.preimage σ.hom
  let eU' : U' ⟶ U := yoneda.preimage τ.hom
  have heU : yoneda.map eU = σ.hom := yoneda.map_preimage _
  have heU' : yoneda.map eU' = τ.hom := yoneda.map_preimage _
  have hcompU : eU ≫ eU' = 𝟙 U := by
    apply CategoryTheory.Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
    rw [yoneda.map_comp, heU, heU', yoneda.map_id]
    exact congrArg (fun f : AlgSpace.ofScheme.obj U ⟶ AlgSpace.ofScheme.obj U => f.hom) hστ
  have hcompU' : eU' ≫ eU = 𝟙 U' := by
    apply CategoryTheory.Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
    rw [yoneda.map_comp, heU, heU', yoneda.map_id]
    exact congrArg (fun f : AlgSpace.ofScheme.obj U' ⟶ AlgSpace.ofScheme.obj U' => f.hom) hτσ
  haveI : IsIso eU := ⟨⟨eU', hcompU, hcompU'⟩⟩
  haveI : IsIso eU' := ⟨⟨eU, hcompU', hcompU⟩⟩
  haveI : IsAffine U' := hU'aff
  have hUaff : IsAffine U := IsAffine.of_isIso eU
  have hqqU' : qq ≫ eU = q' := by
    apply CategoryTheory.Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
    ext X t
    obtain ⟨T⟩ := X
    obtain ⟨m⟩ := hmod
    obtain ⟨m'⟩ := hmod'
    have hpt : ∀ (Y : Scheme.{u}) (u : Y ⟶ A),
        pt (yoneda.obj U) ((((a.vcomp w).app ⟨op Y⟩).toFunctor.obj
          (ULift.up (Discrete.mk u)))) = u ≫ qq := by
      intro Y u
      exact modification_pointwise_iff.mp ⟨m⟩ Y (ULift.up (Discrete.mk u))
    have hpt' : ∀ (Y : Scheme.{u}) (u : Y ⟶ A),
        pt (yoneda.obj U') ((((a.vcomp w').app ⟨op Y⟩).toFunctor.obj
          (ULift.up (Discrete.mk u)))) = u ≫ q' := by
      intro Y u
      exact modification_pointwise_iff.mp ⟨m'⟩ Y (ULift.up (Discrete.mk u))
    have h1 : pt (yoneda.obj U') ((((a.vcomp w').app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)))) =
        pt (yoneda.obj U') (((a.vcomp (w.vcomp
          (HodgeAtoms.Stack.ofPresheafHom σ.hom))).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t))) := by
      have h := modification_pointwise_iff.mp
        (⟨(Pseudofunctor.StrongTrans.whiskerLeft a ⟨mσ⟩).as⟩ :
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (a.vcomp (w.vcomp (HodgeAtoms.Stack.ofPresheafHom σ.hom)))
            (a.vcomp w'))) T
        (ULift.up (Discrete.mk t))
      exact h.symm
    have h2 : pt (yoneda.obj U') (((a.vcomp (w.vcomp
          (HodgeAtoms.Stack.ofPresheafHom σ.hom))).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t))) =
        pt (yoneda.obj U) ((((a.vcomp w).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t)))) ≫ eU := by
      show σ.hom.app (op T)
          (pt (yoneda.obj U) ((((a.vcomp w).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))))) =
        pt (yoneda.obj U) ((((a.vcomp w).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk t)))) ≫ eU
      rw [← heU]
      rfl
    show t ≫ (qq ≫ eU) = t ≫ q'
    rw [← hpt' T t, h1, h2, hpt T t]
    exact (CategoryTheory.Category.assoc t qq eU).symm
  have hqqeq : qq = q' ≫ eU' := by
    calc qq = qq ≫ (eU ≫ eU') := by rw [hcompU, CategoryTheory.Category.comp_id]
      _ = (qq ≫ eU) ≫ eU' := (CategoryTheory.Category.assoc qq eU eU').symm
      _ = q' ≫ eU' := by rw [hqqU']
  have hqint : IsIntegralHom qq := by
    haveI : IsIntegralHom (qq ≫ eU) := hqqU' ▸ hq'int
    exact AlgebraicGeometry.IsIntegralHom.of_comp qq eU
  -- Affine flat base change: for affine `B` flat over `U`, the second projection
  -- `O ×_U B → B` is initial among morphisms to algebraic spaces. This is the
  -- flat base change of affine-target initiality (`baseChangeInitial`), upgraded
  -- from affine schemes to algebraic spaces for the pulled-back presentation.
  have hAff : ∀ {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ U} (_hb : Flat b)
      (A' : AlgSpace.{u})
      (θ : StackInGroupoids.Hom
        (twoFibreProductStack w
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack U)
            from HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))) (ofAlgSpace A')),
      ∃! φ : AlgSpace.ofScheme.obj B ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
            (show StackInGroupoids.Hom (schemeStack B) (schemeStack U)
              from HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom)) θ) := by
    intro B hB b hb A' θ
    haveI : IsAffine B := hB
    haveI : IsAffine U := hUaff
    haveI : IsAffine A := hA
    haveI : IsIntegralHom qq := hqint
    let eSSt : StackInGroupoids.Hom (schemeStack B) (schemeStack U) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)
    let Ws : StackInGroupoids.{u} := twoFibreProductStack w eSSt
    let fst : StackInGroupoids.Hom Ws O :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} w eSSt
    let snd : StackInGroupoids.Hom Ws (schemeStack B) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w eSSt
    have hWsAlg : IsAlgebraicStack Ws :=
      twoFibreProduct_isAlgebraicStack w eSSt hOalg
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)).isAlgebraicStack
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj B)).isAlgebraicStack
    have hcomm : Nonempty (Pseudofunctor.StrongTrans.Modification
        (snd.vcomp eSSt) (fst.vcomp w)) :=
      ⟨(TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} w eSSt).inv.as⟩
    have hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd w eSSt :=
      stackTwoFibreProductCartesianCell_isTwoCartesian w eSSt
    have hqSurj : Surjective qq :=
      wellNighAffine_coarse_spaces_q_surjective O hOalg A hA a hvRep U w qq hUaff hqint
        hmod haff
    haveI : Surjective qq := hqSurj
    set P : Scheme.{u} := Limits.pullback qq b with hPdef
    set e1 : P ⟶ A := Limits.pullback.fst qq b with he1def
    set p1 : P ⟶ B := Limits.pullback.snd qq b with hp1def
    have hpull : e1 ≫ qq = p1 ≫ b := Limits.pullback.condition
    have hPaff : IsAffine P := by
      rw [hPdef]
      infer_instance
    have hp1int : IsIntegralHom p1 := by
      rw [hp1def]
      infer_instance
    have hp1surj : Surjective p1 := by
      rw [hp1def]
      infer_instance
    have hmodCopy := hmod
    obtain ⟨m⟩ := hmodCopy
    let F1 : StackInGroupoids.Hom (schemeStack P) (schemeStack U) :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp a).vcomp w
    let F2 : StackInGroupoids.Hom (schemeStack P) (schemeStack U) :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)).vcomp eSSt
    have hobjEq : ∀ (T : Scheme.{u}) (x : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
        (F1.app ⟨op T⟩).toFunctor.obj x = (F2.app ⟨op T⟩).toFunctor.obj x := by
      intro T x
      apply ULift.ext
      apply Discrete.ext
      show pt (yoneda.obj U) ((F1.app ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x)
      set t : T ⟶ P := x.down.as with ht
      set yV : (schemeStack A).toSchPseudofunctor.obj ⟨op T⟩ :=
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).app ⟨op T⟩).toFunctor.obj x with hyV
      have hptV : pt (yoneda.obj A) yV = t ≫ e1 := rfl
      have hm := hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app yV)
      have hptQ : pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qq)).app ⟨op T⟩).toFunctor.obj yV) =
          (t ≫ e1) ≫ qq := by
        show (pt (yoneda.obj A) yV) ≫ qq = (t ≫ e1) ≫ qq
        rw [hptV]
      have hptR : pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x) =
          (t ≫ p1) ≫ b := rfl
      calc pt (yoneda.obj U) ((F1.app ⟨op T⟩).toFunctor.obj x)
          = pt (yoneda.obj U) (((a.vcomp w).app ⟨op T⟩).toFunctor.obj yV) := rfl
        _ = pt (yoneda.obj U)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qq)).app ⟨op T⟩).toFunctor.obj yV) :=
            hm
        _ = (t ≫ e1) ≫ qq := hptQ
        _ = t ≫ (e1 ≫ qq) := CategoryTheory.Category.assoc t e1 qq
        _ = t ≫ (p1 ≫ b) := congrArg (fun s => t ≫ s) hpull
        _ = (t ≫ p1) ≫ b := (CategoryTheory.Category.assoc t p1 b).symm
        _ = pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x) := hptR.symm
    have hcell : @Iso ((schemeStack P).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory F1 F2 :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => eqToIso (hobjEq b.as.unop x))
          (fun {x y} f => Discrete.hom_eq)))
        (by
          intro a' b' f
          ext x
          exact Discrete.hom_eq)
    let vS : StackInGroupoids.Hom (schemeStack P) Ws :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w eSSt
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp a)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)) hcell
    have hl1 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ O.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (vS.vcomp fst)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp a)) :=
      ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} w eSSt _ _ hcell⟩
    have hl2 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (vS.vcomp snd)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) :=
      ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} w eSSt _ _ hcell⟩
    have hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
        (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) :=
      ⟨hl2.some.hom.as⟩
    have hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
        (vS.vcomp fst)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp a)) :=
      ⟨hl1.some.hom.as⟩
    have hCartV : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack A) vS
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)) fst a := by
      apply presentationPullbackPaste O Ws A B P a (AlgSpace.ofScheme.obj U) w
        (yoneda.map b) fst snd hCart e1 p1 _ vS hl1 hl2
      intro T x y hxy
      have hmT : pt (yoneda.obj U)
            (((a.vcomp w).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) = x ≫ qq := by
        have hm := hom_eq (yoneda.obj U)
          ((m.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        calc pt (yoneda.obj U)
              (((a.vcomp w).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
            = pt (yoneda.obj U)
                (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qq)).app ⟨op T⟩).toFunctor.obj
                  (ULift.up (Discrete.mk x))) := hm
          _ = x ≫ qq := rfl
      have heq : x ≫ qq = y ≫ b := hmT.symm.trans hxy
      exact ⟨Limits.pullback.lift x y heq,
        ⟨Limits.pullback.lift_fst x y heq, Limits.pullback.lift_snd x y heq⟩,
        fun t ht => Limits.pullback.hom_ext
          (ht.1.trans (Limits.pullback.lift_fst x y heq).symm)
          (ht.2.trans (Limits.pullback.lift_snd x y heq).symm)⟩
    have hvS : IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ r = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
        O A hA a hvRep Ws fst P e1 vS hCartV
    have haffB := wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial
      O hOalg A hA a hvRep U w qq hUaff hqint hmod haff B hB b hb Ws fst snd hWsAlg
      hcomm hCart P e1 p1 hPaff hp1int hp1surj hpull vS hvS hmodSnd hmodFst
    have hvAll : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Ws),
        ∃ (R : SpaceRep vS t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
      intro T t
      obtain ⟨R, hR⟩ := hvS.2.2 T t
      exact ⟨R, hR⟩
    exact wellNighAffine_coarse_among_spaces Ws hWsAlg P hPaff vS hvAll B snd p1 hB
      hp1int hmodSnd haffB A' θ
  intro A θ
  haveI : IsOpenImmersion f := hf
  have hmapid : ∀ {B Q : Scheme.{u}} {S : AlgSpace.{u}}
      (χ : AlgSpace.ofScheme.obj Q ⟶ S) (gc : B ⟶ Q),
      S.obj.map gc.op (χ.hom.app (op Q) (𝟙 Q)) = χ.hom.app (op B) gc := by
    intro B Q S χ gc
    exact (NatTrans.naturality_apply χ.hom gc.op (𝟙 Q)).symm.trans (congrArg _ rfl)
  let P : Scheme.{u} := V
  let fstP : P ⟶ U := f
  let βP : Pseudofunctor.StrongTrans (schemeStack P).toSchPseudofunctor
      (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map fstP).hom
  have hEtaleFstP : Etale fstP := by
    show Etale f
    haveI : IsOpenImmersion f := hf
    infer_instance
  have hρ : ∀ (B : Scheme.{u}) (e : B ⟶ P), ∃ ρ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom))
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} w βP),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.vcomp (TauCeti.Stack.twoFiberProduct.snd w βP))
        ((TauCeti.Stack.twoFiberProduct.snd w
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom))) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.vcomp (TauCeti.Stack.twoFiberProduct.fst w βP))
        (TauCeti.Stack.twoFiberProduct.fst w
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom))) := by
    intro B e
    set βa : Pseudofunctor.StrongTrans (schemeStack B).toSchPseudofunctor
        (schemeStack U).toSchPseudofunctor :=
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
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} w βa).vcomp w)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βa).vcomp emap).vcomp βP) :=
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} w βa) ≪≫
        (CategoryTheory.Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βa) hcompIso) ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm
    refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w βP _ _ hcell, ⟨?_⟩, ⟨?_⟩⟩
    · exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} w βP _ _ hcell
    · exact TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} w βP _ _ hcell
  choose ρ hρsnd hρfst using hρ
  set 𝒰 := P.affineOpenCover with h𝒰def
  have hlocal : ∀ a : 𝒰.I₀, ∃! φ : AlgSpace.ofScheme.obj (Spec (𝒰.X a)) ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom))
        ((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ)) := by
    intro a
    have hb : Flat (𝒰.f a ≫ fstP) := by infer_instance
    exact hAff inferInstance hb A ((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ)
  choose φ hφmod hφuniq using hlocal
  have hρpt : ∀ (B : Scheme.{u}) (e : B ⟶ P) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).obj
          ⟨op T⟩),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
          ⟨op T⟩).toFunctor.obj (((ρ B e).app ⟨op T⟩).toFunctor.obj x)) =
        pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj x) ≫ e := by
    intro B e T x
    obtain ⟨iρ⟩ := hρsnd B e
    have h := hom_eq (yoneda.obj P)
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iρ ⟨op T⟩)).hom).app x)
    have hmap : (AlgSpace.ofScheme.map e).hom = yoneda.map e := rfl
    refine h.trans ?_
    show ((AlgSpace.ofScheme.map e).hom.app (op T))
        (pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj x)) = _
    rw [hmap]
    rfl
  have hliftobj : ∀ (B : Scheme.{u}) (e : B ⟶ P) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w βP).obj ⟨op T⟩) (t : T ⟶ B),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
          ⟨op T⟩).toFunctor.obj x) = t ≫ e →
      ∃ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).obj ⟨op T⟩,
        Nonempty (((ρ B e).app ⟨op T⟩).toFunctor.obj y ≅ x) ∧
        pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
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
      show pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) =
        pt (yoneda.obj U) ((βP.app ⟨op T⟩).toFunctor.obj x.snd)
      have h1 : pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) = t ≫ (e ≫ fstP) := rfl
      have h2 : pt (yoneda.obj U) ((βP.app ⟨op T⟩).toFunctor.obj x.snd) =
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
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom))
        ((ρ B e).vcomp θ)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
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
      (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
        (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s)
      (by rw [hptx]; exact (Category.assoc _ _ _).symm)
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        pt A.obj ((((ρ W (s ≫ e)).vcomp θ).app ⟨op T⟩).toFunctor.obj y)
    have hL : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map s ≫ φB).hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        φB.hom.app (op T)
          (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s) := rfl
    have hLB : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom)).app ⟨op T⟩).toFunctor.obj yB) =
        φB.hom.app (op T)
          (pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map ((s ≫ e) ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj y) ≫ s) := by
      show φB.hom.app (op T)
          (pt (yoneda.obj B) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
            (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj yB)) = _
      rw [hyB]
    have hmBpt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (e ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φB.hom)).app ⟨op T⟩).toFunctor.obj yB) =
        pt A.obj ((((ρ B e).vcomp θ).app ⟨op T⟩).toFunctor.obj yB) := hmB T yB
    exact hL.trans (hLB.symm.trans (hmBpt.trans
      (hom_eq A.obj ((θ.app ⟨op T⟩).toFunctor.mapIso iρB).hom)))
  have hFactor : ∀ (a : 𝒰.I₀) (T : Scheme.{u})
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w βP).obj ⟨op T⟩)
      (t : T ⟶ Spec (𝒰.X a)),
      pt (yoneda.obj P) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
          ⟨op T⟩).toFunctor.obj x) = t ≫ 𝒰.f a →
      pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x) = (φ a).hom.app (op T) t := by
    intro a T x t ht
    obtain ⟨yB, ⟨iρB⟩, hyB⟩ := hliftobj (Spec (𝒰.X a)) (𝒰.f a) T x t ht
    have hm := modification_pointwise_iff.mp (hφmod a) T yB
    have hmpt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ a).hom)).app ⟨op T⟩).toFunctor.obj yB) =
        pt A.obj (((θ.app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj yB))) := hm
    have hLB : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ a).hom)).app ⟨op T⟩).toFunctor.obj yB) =
        (φ a).hom.app (op T) t := by
      show (φ a).hom.app (op T)
          (pt (yoneda.obj (Spec (𝒰.X a)))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
              (HodgeAtoms.Stack.ofPresheafHom
                (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).app ⟨op T⟩).toFunctor.obj yB)) = _
      rw [hyB]
    exact (hom_eq A.obj ((θ.app ⟨op T⟩).toFunctor.mapIso iρB).hom).symm.trans
      (hmpt.symm.trans hLB)
  have hOverlap : ∀ (a b : 𝒰.I₀) (T : Scheme.{u}) (t₁ : T ⟶ Spec (𝒰.X a)) (t₂ : T ⟶ Spec (𝒰.X b)),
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
      have hbW : Flat ((𝒱.f c ≫ (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a)) ≫ fstP) := by
        haveI : Etale fstP := hEtaleFstP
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
        hmapid (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a) (𝒱.f c)
      have hright : A.obj.map (𝒱.f c).op
            ((AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
              (op Q) (𝟙 Q)) =
          (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b).hom.app
            (op (Spec (𝒱.X c))) (𝒱.f c) :=
        hmapid (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b) (𝒱.f c)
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
            hmapid (AlgSpace.ofScheme.map (pullback.fst (𝒰.f a) (𝒰.f b)) ≫ φ a) liftQ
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
            hmapid (AlgSpace.ofScheme.map (pullback.snd (𝒰.f a) (𝒰.f b)) ≫ φ b) liftQ
        _ = (φ b).hom.app (op T) t₂ := by
            show (φ b).hom.app (op T) (liftQ ≫ pullback.snd (𝒰.f a) (𝒰.f b)) = _
            rw [pullback.lift_snd]
    rw [← e1, ← e2, hsecQ]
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
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)) θ) := by
    refine modification_pointwise_iff.mpr ?_
    intro T x
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)).app ⟨op T⟩).toFunctor.obj x) =
      pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj x)
    have hA : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ0.hom)).app ⟨op T⟩).toFunctor.obj x) =
        φ0.hom.app (op T)
          (pt (yoneda.obj P)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
              ⟨op T⟩).toFunctor.obj x)) := rfl
    rw [hA]
    set u : T ⟶ P := pt (yoneda.obj P)
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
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
    let xi : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w βP).obj
        ⟨op (Limits.pullback (𝒰.f a) u)⟩ :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w βP).map
        (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj x
    have hFactorize : pt (yoneda.obj P)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
          ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
        Limits.pullback.fst (𝒰.f a) u ≫ 𝒰.f a := by
      have hnat : pt (yoneda.obj P)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
            ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
          pt (yoneda.obj P) (((schemeStack P).toSchPseudofunctor.map
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
              ⟨op T⟩).toFunctor.obj x)) :=
        hom_eq (yoneda.obj P) ((Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).naturality
            (Limits.pullback.snd (𝒰.f a) u).op.toLoc)).hom.app x)
      have hpt : pt (yoneda.obj P)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
            ⟨op (Limits.pullback (𝒰.f a) u)⟩).toFunctor.obj xi) =
          (yoneda.obj P).map (Limits.pullback.snd (𝒰.f a) u).op u :=
        hnat.trans (pt_map (yoneda.obj P) (Limits.pullback.snd (𝒰.f a) u)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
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
    show pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝒰.f a) ≫ φ').hom)).app
            ⟨op T⟩).toFunctor.obj y) =
      pt A.obj ((((ρ (Spec (𝒰.X a)) (𝒰.f a)).vcomp θ).app ⟨op T⟩).toFunctor.obj y)
    have h1 : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
          (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (𝒰.f a) ≫ φ').hom)).app
            ⟨op T⟩).toFunctor.obj y) =
        φ'.hom.app (op T)
          (pt (yoneda.obj (Spec (𝒰.X a)))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w
              (HodgeAtoms.Stack.ofPresheafHom
                (AlgSpace.ofScheme.map (𝒰.f a ≫ fstP)).hom)).app
              ⟨op T⟩).toFunctor.obj y) ≫ 𝒰.f a) := rfl
    have hm' := modification_pointwise_iff.mp ⟨m'⟩ T
      (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)
    have hm'pt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) =
        pt A.obj ((θ.app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) := hm'
    have h2 : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).app ⟨op T⟩).toFunctor.obj
          (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y)) =
        φ'.hom.app (op T)
          (pt (yoneda.obj P)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w βP).app
              ⟨op T⟩).toFunctor.obj
              (((ρ (Spec (𝒰.X a)) (𝒰.f a)).app ⟨op T⟩).toFunctor.obj y))) := rfl
    rw [hρpt (Spec (𝒰.X a)) (𝒰.f a) T y] at h2
    rw [h1, ← h2, hm'pt]
    rfl
  have hlocal0 : ∀ a : 𝒰.I₀, AlgSpace.ofScheme.map (𝒰.f a) ≫ φ0 = φ a := by
    intro a
    apply (AlgSpace.homFromSchemeEquiv (Spec (𝒰.X a)) A).injective
    rw [AlgSpace.homFromSchemeEquiv_precomp, AlgSpace.homFromSchemeEquiv_apply,
      AlgSpace.homFromSchemeEquiv_apply, hmapid φ0 (𝒰.f a)]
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
    rw [hmapid φ' (𝒰.f a), hmapid φ0 (𝒰.f a)]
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
