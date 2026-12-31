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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The comparison map `d : U ⟶ M` is etale under the auxiliary-chart hypotheses: Tag 0DUQ
(`wellNighAffine_coarseInduced_etale`) gives an etale induced map `m : U ⟶ U0`; the
modifications identify `d ≫ e` with `m` by uniqueness in the initiality of `w`, and etale
cancellation along the etale map `e` gives that `d` is etale. Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion_etale"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion_etale
    {F O : StackInGroupoids.{u}} {M U : Scheme.{u}}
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
    (AO : Scheme.{u}) (hAO : IsAffine AO)
    (aO : StackInGroupoids.Hom (schemeStack AO) O)
    (haO : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep aO t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hU : IsAffine U)
    (W0 : StackInGroupoids.{u}) (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (v0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0),
      ∃ (R : SpaceRep v0 t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U0 : Scheme.{u}) (hU0 : IsAffine U0)
    (w0 : StackInGroupoids.Hom W0 (schemeStack U0))
    (hw0_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W0 (ofAlgSpace A)),
      ∃! δ : AlgSpace.ofScheme.obj U0 ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w0).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (p : StackInGroupoids.Hom F W0)
    (g : StackInGroupoids.Hom O W0)
    (e : M ⟶ U0) (he : Etale e)
    (htri_c : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom))
      ((p).vcomp w0)))
    (htri_g : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp p) g))
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_stab : IsStabilizerPreserving g) :
    Etale d := by
  obtain ⟨m, hm_et, hm_mod⟩ :=
    wellNighAffine_coarseInduced_etale O W0 AO V0 hAO hV0 aO v0 haO hv0
      U U0 hU hU0 w w0 hw_init hw0_init g hg_et hg_stab
  have hde : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (d ≫ e)).hom))
      ((g).vcomp w0)) := by
    refine modification_pointwise_iff.mpr ?_
    intro T x
    have h1 : pt (yoneda.obj M)
          (((c).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x)) =
        pt (yoneda.obj U) (((w).app ⟨op T⟩).toFunctor.obj x) ≫ d :=
      modification_pointwise_iff.mp hcompat T x
    have h2 : pt (yoneda.obj M)
          (((c).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x)) ≫ e =
        pt (yoneda.obj U0)
          (((w0).app ⟨op T⟩).toFunctor.obj
            (((p).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x))) :=
      modification_pointwise_iff.mp htri_c T (((o).app ⟨op T⟩).toFunctor.obj x)
    obtain ⟨μ⟩ := htri_g
    have h3 : pt (yoneda.obj U0)
          (((w0).app ⟨op T⟩).toFunctor.obj
            (((p).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x))) =
        pt (yoneda.obj U0) (((w0).app ⟨op T⟩).toFunctor.obj (((g).app ⟨op T⟩).toFunctor.obj x)) :=
      hom_eq (yoneda.obj U0)
        (((w0).app ⟨op T⟩).toFunctor.map ((μ.app ⟨op T⟩).toNatTrans.app x))
    show pt (yoneda.obj U0)
        ((((w).vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (d ≫ e)).hom)).app ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U0) ((((g).vcomp w0).app ⟨op T⟩).toFunctor.obj x)
    calc pt (yoneda.obj U0)
          ((((w).vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map (d ≫ e)).hom)).app ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj U) (((w).app ⟨op T⟩).toFunctor.obj x) ≫ (d ≫ e) := rfl
      _ = (pt (yoneda.obj U) (((w).app ⟨op T⟩).toFunctor.obj x) ≫ d) ≫ e := by
        rw [Category.assoc]
      _ = pt (yoneda.obj M)
            (((c).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x)) ≫ e := by
        rw [← h1]
      _ = pt (yoneda.obj U0)
            (((w0).app ⟨op T⟩).toFunctor.obj
              (((p).app ⟨op T⟩).toFunctor.obj (((o).app ⟨op T⟩).toFunctor.obj x))) := h2
      _ = pt (yoneda.obj U0)
            (((w0).app ⟨op T⟩).toFunctor.obj (((g).app ⟨op T⟩).toFunctor.obj x)) := h3
      _ = pt (yoneda.obj U0) ((((g).vcomp w0).app ⟨op T⟩).toFunctor.obj x) := rfl
  obtain ⟨δ, -, huniq⟩ := hw_init (AlgSpace.ofScheme.obj U0) ((g).vcomp w0)
  have hmap : AlgSpace.ofScheme.map m = AlgSpace.ofScheme.map (d ≫ e) :=
    (huniq _ hm_mod).trans (huniq _ hde).symm
  have hm_eq : m = d ≫ e :=
    (Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme).map_injective hmap
  haveI : Etale e := he
  haveI : Etale (d ≫ e) := by
    rw [← hm_eq]
    exact hm_et
  exact Stacks.AlgebraicGeometry.Etale.of_comp_right d e

end HodgeAtoms.Stack
