module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

set_option quotPrecheck false in
local notation "eval[" A "," M "," H "]" =>
  (β_ (M ⊗ H) A).hom ≫ (α_ A M H).inv ≫ ((ihom.ev A).app (𝟙_ _) ▷ H) ≫ (λ_ H).hom



/-- The derived trace pairing for the induced étale ringed-topos morphism `E[f,hS,hX]`.
This morphism includes the small étale sites of the stacks and their structure sheaves;
`R(E[f,hS,hX])` is its unbounded total right derived direct image on module sheaves. -/
def etaleNodalTraceDuality
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (A H : DerivedCategory.{u + 1} (Mod[X]))
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S]) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    (R(E[f,hS,hX])).obj ((ihom A).obj (𝟙_ _) ⊗ H) ⟶
      (ihom ((R(E[f,hS,hX])).obj A)).obj (Unit[S]) := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  letI : (L(E[f,hS,hX])).Braided := pullback_symmetric_monoidal _ _ E[f,hS,hX]
  exact traceDualityMorphism
    (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (eval[A,(ihom A).obj (𝟙_ _),H]) trace

/-- For the Cartesian square `Y ⟶ X` over `T ⟶ S`, this predicate says that the
coefficient map is invertible, that the derived base-change maps on `F A` and on
`Aᵛ ⊗ H` are invertible, that both induced comparisons of internal duals are
invertible, and that the square formed by the trace pairings commutes. Here the
trace pairing is obtained by applying the right-adjoint mate of evaluation and
then the specified trace. -/
def EtaleTraceDualityBaseChangeSquareWith
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{u + 1} (Mod[X])) (A' H' : DerivedCategory.{u + 1} (Mod[Y]))
    (bundle : (L(E[k,hX,hY])).obj A ≅ A')
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T]) : Prop :=
  let gE := E[g,hS,hT]
  let kE := E[k,hX,hY]
  let fE := E[f,hS,hX]
  let qE := E[q,hT,hY]
  let G := L(gE)
  let K := L(kE)
  let F := R(fE)
  let F' := R(qE)
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  letI := derivedSheafMonoidalClosedData (Ring[Y])
  letI := derivedSheafMonoidalClosedData (Ring[T])
  letI : G.Braided := pullback_symmetric_monoidal _ _ gE
  letI : K.Braided := pullback_symmetric_monoidal _ _ kE
  let Adual := (ihom A).obj (𝟙_ _)
  let Adual' := (ihom A').obj (𝟙_ _)
  let P := F.obj A
  let B := Adual ⊗ H
  let B' := Adual' ⊗ H'
  let coeff : K.obj B ⟶ B' := dualTensorTransport K bundle lineComparison
  let p : G.obj P ⟶ F'.obj A' :=
    nodalCartesianDerivedComparison sq hX hS hY hT A ≫ F'.map bundle.hom
  let b : G.obj (F.obj B) ⟶ F'.obj B' :=
    nodalCartesianDerivedComparison sq hX hS hY hT B ≫ F'.map coeff
  let internalDualComparison := (G.ihomComparison P).app (Unit[S]) ≫
    (ihom (G.obj P)).map (etaleStructureSheafPullback g hS hT)
  let directImageDualComparison :=
    (MonoidalClosed.internalHom.flip.obj (Unit[T])).map (Quiver.Hom.op p)
  let tracePairing := etaleNodalTraceDuality f hX hS A H trace
  let tracePairing' := etaleNodalTraceDuality q hY hT A' H' trace'
  IsIso lineComparison ∧ IsIso p ∧ IsIso b ∧ IsIso directImageDualComparison ∧
    IsIso internalDualComparison ∧
    G.map tracePairing ≫ internalDualComparison =
      b ≫ tracePairing' ≫ directImageDualComparison


end HodgeAtoms
