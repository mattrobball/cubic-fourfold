module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion_universally_injective`:
in a double chart `W' ×_X W''` of two well-nigh affine stacks (affine presentations
`v'`, `v''`, initial coarse maps `w'`, `w''` to affine schemes `U'`, `U''`), with `f'`
stabilizer-preserving, `c` a morphism from the double chart to a scheme `M` and
`mi`, `mj` the maps to `U'`, `U''` characterised by the two triangle compatibilities,
the coarse map `c` is injective on geometric points: two objects of the double chart
over `Spec K` (`K` algebraically closed) with the same point of `M` under `c` have
first components with the same point of `U'` and second components with the same point
of `U''`, hence isomorphic components by geometric injectivity of the coarse maps of
well-nigh affine stacks (`well_nigh_affine_coarse_geometric_injective`); adjusting the
first isomorphism by an automorphism of its source lifted through the
stabilizer-preserving `f'` makes the pair compatible over `X`, giving an isomorphism
in the double chart. -/
@[blueprint "relation_chart_coarse_geometric_injective"]
theorem relationChart_coarse_geometric_injective
    (X : StackInGroupoids.{u})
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
    (hf'_stab : IsStabilizerPreserving f')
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
    (mi : M ⟶ U') (mj : M ⟶ U'')
    (hmi : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')))
    (hmj : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w''))) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x x' : (twoFibreProductStack f' f'').toSchPseudofunctor.obj
        ⟨op (Spec (.of K))⟩),
      pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
        pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x') := by
  intro K _ _ x x' hx
  -- The well-nigh affine presentations in representable form.
  have hvrep' : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v' := by
    refine ⟨fun _ => inferInstance, fun _ => inferInstance, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hp⟩ := hv' T t
    exact ⟨R, Z, e, p, hp⟩
  have hvrep'' : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v'' := by
    refine ⟨fun _ => inferInstance, fun _ => inferInstance, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hp⟩ := hv'' T t
    exact ⟨R, Z, e, p, hp⟩
  -- Geometric injectivity of the two chart coarse maps.
  have hgeo' := wellNighAffine_coarse_geometric_injective W' hW' V' hV' v' hvrep'
    U' hU' w' hw'_init
  have hgeo'' := wellNighAffine_coarse_geometric_injective W'' hW'' V'' hV'' v'' hvrep''
    U'' hU'' w'' hw''_init
  -- Point transfer through the two triangle compatibilities.
  have key' : pt (yoneda.obj U')
        ((w'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.fst)
      = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mi := by
    have hm := modification_pointwise_iff.mp hmi (Spec (.of K)) x
    calc pt (yoneda.obj U') ((w'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.fst)
        = pt (yoneda.obj U')
            ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w').app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x) := rfl
      _ = pt (yoneda.obj U')
            (((c.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map mi).hom)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x) := hm.symm
      _ = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mi := by
          rw [AlgSpace.ofScheme_map_hom]
          rfl
  have key'x' : pt (yoneda.obj U')
        ((w'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x'.fst)
      = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mi := by
    have hm := modification_pointwise_iff.mp hmi (Spec (.of K)) x'
    calc pt (yoneda.obj U') ((w'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x'.fst)
        = pt (yoneda.obj U')
            ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w').app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x') := rfl
      _ = pt (yoneda.obj U')
            (((c.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map mi).hom)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x') := hm.symm
      _ = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mi := by
          rw [AlgSpace.ofScheme_map_hom]
          rfl
  have key'' : pt (yoneda.obj U'')
        ((w''.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.snd)
      = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mj := by
    have hm := modification_pointwise_iff.mp hmj (Spec (.of K)) x
    calc pt (yoneda.obj U'') ((w''.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.snd)
        = pt (yoneda.obj U'')
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'').app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x) := rfl
      _ = pt (yoneda.obj U'')
            (((c.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map mj).hom)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x) := hm.symm
      _ = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) ≫ mj := by
          rw [AlgSpace.ofScheme_map_hom]
          rfl
  have key''x' : pt (yoneda.obj U'')
        ((w''.app ⟨op (Spec (.of K))⟩).toFunctor.obj x'.snd)
      = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mj := by
    have hm := modification_pointwise_iff.mp hmj (Spec (.of K)) x'
    calc pt (yoneda.obj U'') ((w''.app ⟨op (Spec (.of K))⟩).toFunctor.obj x'.snd)
        = pt (yoneda.obj U'')
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'').app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x') := rfl
      _ = pt (yoneda.obj U'')
            (((c.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map mj).hom)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x') := hm.symm
      _ = pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') ≫ mj := by
          rw [AlgSpace.ofScheme_map_hom]
          rfl
  obtain ⟨φ⟩ := hgeo' K x.fst x'.fst
    (key'.trans ((congrArg (fun g => g ≫ mi) hx).trans key'x'.symm))
  obtain ⟨ψ⟩ := hgeo'' K x.snd x'.snd
    (key''.trans ((congrArg (fun g => g ≫ mj) hx).trans key''x'.symm))
  -- Adjust `φ` by a lift of the defect automorphism through `f'`.
  let Aiso : (f'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.fst ≅
      (f'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x'.fst :=
    x.iso.trans (((f''.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso ψ).trans x'.iso.symm)
  let defect : (f'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.fst ≅
      (f'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x.fst :=
    Aiso.trans ((f'.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso φ).symm
  have hbi : Function.Bijective
      (fun α : x.fst ⟶ x.fst =>
        (f'.app ⟨op (Spec (.of K))⟩).toFunctor.map α) :=
    (isStabilizerPreserving_iff f').mp hf'_stab (Spec (.of K)) x.fst
  obtain ⟨σ, hσ⟩ := hbi.2 defect.hom
  obtain ⟨τ, hτ⟩ := hbi.2 defect.inv
  dsimp only at hσ hτ
  have hστ : σ ≫ τ = 𝟙 x.fst := by
    apply hbi.1
    dsimp only
    rw [Functor.map_comp, hσ, hτ, CategoryTheory.Functor.map_id]
    exact defect.hom_inv_id
  have hτσ : τ ≫ σ = 𝟙 x.fst := by
    apply hbi.1
    dsimp only
    rw [Functor.map_comp, hσ, hτ, CategoryTheory.Functor.map_id]
    exact defect.inv_hom_id
  let σiso : x.fst ≅ x.fst := ⟨σ, τ, hστ, hτσ⟩
  let φnew : x.fst ≅ x'.fst := σiso.trans φ
  have hcompat : (f'.app ⟨op (Spec (.of K))⟩).toFunctor.map φnew.hom ≫ x'.iso.hom
      = x.iso.hom ≫ (f''.app ⟨op (Spec (.of K))⟩).toFunctor.map ψ.hom := by
    have hφnew : (f'.app ⟨op (Spec (.of K))⟩).toFunctor.map φnew.hom = Aiso.hom := by
      show (f'.app ⟨op (Spec (.of K))⟩).toFunctor.map (σ ≫ φ.hom) = Aiso.hom
      rw [Functor.map_comp, hσ]
      show defect.hom ≫ (f'.app ⟨op (Spec (.of K))⟩).toFunctor.map φ.hom = Aiso.hom
      simp [defect, Iso.trans_hom, Functor.mapIso_inv]
    rw [hφnew]
    simp [Aiso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc]
  exact ⟨Limits.CategoricalPullback.mkIso φnew ψ hcompat⟩

end HodgeAtoms.Stack
