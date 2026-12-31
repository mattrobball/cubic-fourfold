module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped AlgebraicGeometry Bicategory MonoidalCategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
variable {Q : StackOver (Spec (CommRingCat.of k))}
variable (a c : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
  (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

set_option backward.isDefEq.respectTransparency false

/-- For two Edidin–Graham stable pairs `a` and `c`, the common comparison space `Z = a.common c q`
and the product `P = Z ×_{a.mixed q} a.principalCover q` fit in a two-Cartesian square over the
classifying stack `BT` of the split torus: the first projection `π : P → Z` with some morphism
`w : P → Spec k`, the map `z : Z → BT` factoring through `a.commonFst`, and a neutral-section map
`e : Spec k → BT` form a two-Cartesian square. -/
theorem goodPairCommonPrincipalCoverClassified :
    let S := Spec (CommRingCat.of k)
    let pt := Over.mk (𝟙 S)
    let BT := quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) pt
    let Z := a.common c q
    let P := StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)
    let π := StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)
    ∃ (z : StackOver.Hom Z BT) (e : StackOver.Hom (schemeOverStack pt) BT)
      (w : StackOver.Hom P (schemeOverStack pt)),
      IsTwoCartesian π.left w.left z.left e.left := by
  intro S pt BT Z P π
  let G := Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
  haveI hAff : IsAffineHom G.hom := splitTorus_isAffineHom (K := k) r
  haveI hFlat : Flat G.hom := splitTorus_flat (K := k) r
  haveI hLfp : LocallyOfFinitePresentation G.hom :=
    splitTorus_locallyOfFinitePresentation (K := k) r
  obtain ⟨neutral, sectionMap, hsec, e, he, w₀, hw₀⟩ :=
    goodPairPrincipalCoverClassified (G := G) (B := a.pair.quotient) (Q := Q)
      (actionQuotient := q) (P := a.pair.torsorObject)
      (classifying := a.classifying) (a.classifies)
  let classifier₀ : StackOver.Hom (a.mixed q) BT :=
    @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _
      (a.toQuotient q) q
  have h_old : IsTwoCartesian (a.principalProjection q).left w₀.left
      classifier₀.left e.left := hw₀
  let sndP : StackOver.Hom P (a.principalCover q) :=
    StackOver.twoFibreProductSnd (a.commonFst c q) (a.principalProjection q)
  let w : StackOver.Hom P (schemeOverStack pt) :=
    @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _
      sndP w₀
  let z : StackOver.Hom Z BT :=
    @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _
      (a.commonFst c q) classifier₀
  have h_canon : IsTwoCartesian π.left sndP.left (a.commonFst c q).left
      (a.principalProjection q).left :=
    (stackTwoFibreProductCartesianCell (a.commonFst c q).left
      (a.principalProjection q).left).1
  have h_apex : IsTwoCartesian sndP.left π.left (a.principalProjection q).left
      (a.commonFst c q).left :=
    isTwoCartesian_swap h_canon
  have h_swap : IsTwoCartesian w₀.left (a.principalProjection q).left e.left
      classifier₀.left :=
    isTwoCartesian_swap h_old
  have h_paste : IsTwoCartesian w.left π.left e.left z.left :=
    isTwoCartesian_paste_left h_swap h_apex rfl rfl
  refine ⟨z, e, w, ?_⟩
  exact isTwoCartesian_swap h_paste

end HodgeAtoms.Stack
