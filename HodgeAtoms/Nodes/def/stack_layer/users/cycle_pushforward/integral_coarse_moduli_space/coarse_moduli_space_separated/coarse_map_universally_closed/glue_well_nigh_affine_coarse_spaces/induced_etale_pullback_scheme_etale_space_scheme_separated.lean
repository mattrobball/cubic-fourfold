module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme_etale_space_scheme_separated_graph_closed
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- In the well-nigh affine situation of Tag 0DUQ, the projection from the pullback
algebraic space to the affine chart is separated: the graph is a closed immersion by
fppf descent along the finite chart cover from the chart-level graph step (Tags 0DUQ,
0DUN), and separatedness is the chart-descent criterion. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_scheme_etale_space_scheme_separated"]
theorem wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_separated
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u}) (hV' : IsAffine V') (hV : IsAffine V)
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (R : SpaceRep g v) (hR : HoldsViaSome @Etale R.toBase) :
    IsSeparatedHom R.toBase := by
  obtain ⟨π, -, RU, tU, sU, hfg, hpbRU, hrel, -, -, -, -, -, -, -, -, -, ZV, -, L,
    -, -, -, hLflat, hLlfp, hLsurj, WZ, fstW, jZ, hsq, hjZclosed⟩ :=
    wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_separated_graphClosed
      W' W V' V hV' hV v' v hv' hv g hg_et R hR
  set gU : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toBase) with hgUdef
  have hgUmap : yoneda.map gU = π.a ≫ R.toBase := yoneda.map_preimage _
  set j : RU ⟶ Limits.pullback gU gU := Limits.pullback.lift tU sU hfg with hjdef
  have hjclosed : IsClosedImmersion j :=
    Stacks.Descent.isClosedImmersion_descendsAlong_fppf.of_isPullback hsq
      ⟨⟨hLsurj, hLflat⟩, hLlfp⟩ hjZclosed
  let Falg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    ⟨R.space, R.isAlgebraicSpace⟩
  let qAlg : Falg ⟶ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V :=
    ⟨R.toBase⟩
  let Q : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V) :=
    Over.mk qAlg
  let Uover : Over V := Over.mk gU
  let Rover : Over V := Over.mk (tU ≫ gU)
  let sOver : Rover ⟶ Uover := Over.homMk sU hfg.symm
  let tOver : Rover ⟶ Uover := Over.homMk tU rfl
  let qU : (Over.post TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme).obj Uover ⟶ Q :=
    Over.homMk ⟨π.a⟩ (ObjectProperty.hom_ext _ hgUmap.symm)
  have hstack := chartDescent_etaleQuotientSeparated Uover Rover sOver tOver hrel
    hjclosed Q qU π.isEtaleAtlas hpbRU
  exact (algebraic_space_agreement_separated Q).mp hstack

end HodgeAtoms.Stack
