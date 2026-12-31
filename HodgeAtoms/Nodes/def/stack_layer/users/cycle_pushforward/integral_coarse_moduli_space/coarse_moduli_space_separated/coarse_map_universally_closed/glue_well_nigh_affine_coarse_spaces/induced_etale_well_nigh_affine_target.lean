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
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_pieces
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_piece_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_locality

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Tag 0DUS (Stacks Project, Lemma 106.13.7): for a representable étale separated
stabilizer-preserving morphism `h : Y' ⟶ Y` whose target `Y` is well-nigh affine, the
induced morphism `m : M ⟶ U` between the coarse scheme `M` of `Y'` and the affine coarse
scheme `U` of `Y` is étale and separated. Only the target is assumed well-nigh affine; the
source `Y'` carries no well-nigh affine presentation and its coarse scheme `M` is not
assumed affine. This is the form needed for the two projections of a double chart, whose
source need not be well-nigh affine. Proof route: cover `Y'` by well-nigh affine open
substacks obtained from invariant affine opens of the pullback presentation along `h`
(`coarseInduced_etale_of_wellNighAffineTarget_pieces`), apply Tag 0DUQ
(`wellNighAffine_coarseInduced_etale`) on each piece
(`coarseInduced_etale_of_wellNighAffineTarget_pieceEtale`), and glue by locality of
étaleness at the source; separatedness descends along the surjective universally closed
pullback cover (`coarseInduced_etale_of_wellNighAffineTarget_separatedCover`). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target"]
theorem coarseInduced_etale_of_wellNighAffineTarget (Y' Y : StackInGroupoids.{u})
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
    Etale m ∧ IsSeparated m := by
  classical
  obtain ⟨K, Uk, e, O, o, wk, Ak, hAk, a, hUk, _ho_open, ha_fin, hwinit, hcompat,
    he_open, hcover, hog⟩ :=
    coarseInduced_etale_of_wellNighAffineTarget_pieces Y' Y V hV v hv U hU w hw_init
      M c hc_init h hh_et hh_sep hh_stab m hm
  have het : Etale m :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_locality m Uk e
      he_open hcover (fun k =>
        coarseInduced_etale_of_wellNighAffineTarget_pieceEtale Y' Y V hV v hv U hU w
          hw_init M c h m hm (O k) (o k) (Ak k) (hAk k)
          (a k) (Uk k) (hUk k) (wk k) (e k) (ha_fin k) (hwinit k) (hcompat k)
          (hog k).1 (hog k).2)
  obtain ⟨P, pP, gP, q, hpP_surj, hpP_uc, hgP_sep, hq_sep, htri⟩ :=
    coarseInduced_etale_of_wellNighAffineTarget_separatedCover Y' Y V hV v hv U hU w
      hw_init M c hc_init h hh_et hh_sep hh_stab m hm
  haveI : Surjective pP := hpP_surj
  haveI : UniversallyClosed pP := hpP_uc
  haveI : IsSeparated gP := hgP_sep
  haveI : IsSeparated q := hq_sep
  haveI : IsSeparated (pP ≫ m) := by
    rw [htri]
    infer_instance
  exact ⟨het, IsSeparated.of_comp_surjective pP m⟩

end HodgeAtoms.Stack
