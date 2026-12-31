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
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import StacksFrontier.AlgebraicGeometry.Spaces.IntegralUniversallyInjectiveEssentialImage

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The comparison map `d : U ⟶ M` is injective on geometric points: a geometric point of `U`
lifts, after an algebraically closed extension, through the well-nigh affine atlas of `O` to
an object of `O`; geometric injectivity of `c` through the open immersion `o` (which is
fully faithful on fibres) and geometric injectivity of the coarse map `w` then identify the
two points of `U`. Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion_geom_inj"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion_geomInj
    {F O : StackInGroupoids.{u}} {M U : Scheme.{u}}
    (hO : IsAlgebraicStack O)
    (c : Pseudofunctor.StrongTrans F.toSchPseudofunctor
      (schemeStack M).toSchPseudofunctor)
    (o : StackInGroupoids.Hom O F)
    (w : StackInGroupoids.Hom O (schemeStack U))
    (hw_init : ∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace B)),
      ∃! δ : AlgSpace.ofScheme.obj U ⟶ B,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (d : U ⟶ M)
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp c) ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))))
    (ho : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) F),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (AO : Scheme.{u}) (hAO : IsAffine AO)
    (aO : StackInGroupoids.Hom (schemeStack AO) O)
    (haO : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep aO t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hU : IsAffine U)
    (hc_inj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x x' : F.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
        pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x')) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (g₁ g₂ : Spec (.of K) ⟶ U),
      g₁ ≫ d = g₂ ≫ d → g₁ = g₂ := by
  intro K _ _ g₁ g₂ hgd
  obtain ⟨q, hqint, hqsurj, -, hqmod⟩ :=
    wellNighAffine_coarse_mod_map (W := ⟨O, w⟩) hO AO hAO aO haO U w hw_init
  haveI : IsIntegralHom q := hqint
  haveI : Surjective q := hqsurj
  have lift_q : ∀ g : Spec (.of K) ⟶ U, ∃ h : Spec (.of K) ⟶ AO, h ≫ q = g := by
    intro g
    haveI : Surjective (Limits.pullback.snd q g) := inferInstance
    haveI : Nonempty ↥(Limits.pullback q g) := by
      obtain ⟨y⟩ : Nonempty ↥(Spec (.of K)) := inferInstance
      obtain ⟨x, -⟩ := Surjective.surj (f := Limits.pullback.snd q g) y
      exact ⟨x⟩
    haveI : IsIntegralHom (Limits.pullback.snd q g) := inferInstance
    obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.exists_section_of_isIntegralHom_spec K (Limits.pullback.snd q g)
    exact ⟨s ≫ Limits.pullback.fst q g, by
      calc (s ≫ Limits.pullback.fst q g) ≫ q
          = s ≫ (Limits.pullback.fst q g ≫ q) := by rw [Category.assoc]
        _ = s ≫ (Limits.pullback.snd q g ≫ g) := by rw [Limits.pullback.condition]
        _ = (s ≫ Limits.pullback.snd q g) ≫ g := by rw [Category.assoc]
        _ = g := by rw [hs, Category.id_comp]⟩
  obtain ⟨h₁, hh₁⟩ := lift_q g₁
  obtain ⟨h₂, hh₂⟩ := lift_q g₂
  let a₁ : (schemeStack AO).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := ⟨⟨h₁⟩⟩
  let a₂ : (schemeStack AO).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := ⟨⟨h₂⟩⟩
  let x₁ := (aO.app ⟨op (Spec (.of K))⟩).toFunctor.obj a₁
  let x₂ := (aO.app ⟨op (Spec (.of K))⟩).toFunctor.obj a₂
  have hmodpt := modification_pointwise_iff.mp hqmod
  have hx₁ : pt (yoneda.obj U)
      ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) = g₁ := by
    calc pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁)
        = pt (yoneda.obj U) (((aO.vcomp w).app ⟨op (Spec (.of K))⟩).toFunctor.obj a₁) := rfl
      _ = pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj a₁) := hmodpt _ a₁
      _ = pt (yoneda.obj AO) a₁ ≫ q := rfl
      _ = h₁ ≫ q := rfl
      _ = g₁ := hh₁
  have hx₂ : pt (yoneda.obj U)
      ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) = g₂ := by
    calc pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂)
        = pt (yoneda.obj U) (((aO.vcomp w).app ⟨op (Spec (.of K))⟩).toFunctor.obj a₂) := rfl
      _ = pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj a₂) := hmodpt _ a₂
      _ = pt (yoneda.obj AO) a₂ ≫ q := rfl
      _ = h₂ ≫ q := rfl
      _ = g₂ := hh₂
  have hcompatpt := modification_pointwise_iff.mp hcompat
  have hc₁ : pt (yoneda.obj M)
      ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((o.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁)) = g₁ ≫ d := by
    calc pt (yoneda.obj M)
          ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((o.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁))
        = pt (yoneda.obj M)
            (((o.vcomp c).app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) := rfl
      _ = pt (yoneda.obj M)
            (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) := hcompatpt _ x₁
      _ = pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) ≫ d := rfl
      _ = g₁ ≫ d := by rw [hx₁]
  have hc₂ : pt (yoneda.obj M)
      ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((o.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂)) = g₂ ≫ d := by
    calc pt (yoneda.obj M)
          ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((o.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂))
        = pt (yoneda.obj M)
            (((o.vcomp c).app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) := rfl
      _ = pt (yoneda.obj M)
            (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) := hcompatpt _ x₂
      _ = pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) ≫ d := rfl
      _ = g₂ ≫ d := by rw [hx₂]
  obtain ⟨eF⟩ := hc_inj K _ _ (hc₁.trans (hgd.trans hc₂.symm))
  have hrep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F),
      ∃ R : SpaceRep o t, Mono R.toBase := by
    intro T t
    obtain ⟨R, Z, e, p, heq, hp⟩ := ho T t
    refine ⟨R, ?_⟩
    haveI : IsOpenImmersion p := hp
    haveI : Mono p := inferInstance
    haveI : Mono (yoneda.map p) := inferInstance
    have hR : R.toBase = e.inv ≫ yoneda.map p := by
      calc R.toBase = e.inv ≫ (e.hom ≫ R.toBase) := by
            rw [Iso.inv_hom_id_assoc]
        _ = e.inv ≫ yoneda.map p := by rw [heq]
    rw [hR]
    infer_instance
  obtain ⟨hfaith, hfull⟩ :=
    representedMono_fibrewise_fullyFaithful o hrep (Spec (.of K))
  haveI : ((o.app ⟨op (Spec (.of K))⟩).toFunctor).Faithful := hfaith
  haveI : ((o.app ⟨op (Spec (.of K))⟩).toFunctor).Full := hfull
  let hFF := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((o.app ⟨op (Spec (.of K))⟩).toFunctor)
  let eO : x₁ ≅ x₂ := hFF.preimageIso eF
  have hwpt := hom_eq (yoneda.obj U)
    ((w.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso eO).hom
  rw [hx₁, hx₂] at hwpt
  exact hwpt

end HodgeAtoms.Stack
