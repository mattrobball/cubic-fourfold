module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.prestable_models
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_realize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_family
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- On a chosen pullback of a prestable theory retain a presentation for
the test curve and both recovery equations for the prescribed section map. -/
theorem bigJFixed_piece_family {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (P : PrestableTheory Y n β) {Q D : StackOver base}
    (q : StackOver.Hom Q D) (g : StackOver.Hom Q M(Y,n,β)) (γ : StackOver.Hom D P.base)
    (d : Cell(Q.X,P.B;g.left.vcomp P.p,q.left.vcomp γ.left))
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsAlgebraicStack D.X)
    (R : RelativeDmCotangentPresentation q.left)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack) :
    let π : St (twoFibreProductStack P.p P.q) ⟶ St M(Y,n,β).X := fst(P.p,P.q)
    let W := (R*(π,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let H := dmStackDerivedPullback g.left P.theory.hM hQ.1
    let L := twoFibreProductStack γ.left P.q
    let t := pulledCurves γ.left P.q
    let V := twoFibreProductStack q.left t
    let r : St V ⟶ St Q.X := fst(q.left,t)
    let s : St V ⟶ St L := snd(q.left,t)
    let l := pulledFamilyMap P.p P.q q.left g.left γ.left d
    let G := l.vcomp P.theory.F
    ∀ (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅ complexDual W),
    bigJFixed_curve_recovery P.theory A φY Θ →
    ∀ (hV : IsDeligneMumford V) (sq : TwoCartesianSquareAt (Y := St V) π g.left l r),
    bigJFixed_coherent_square P.p P.q q.left g.left γ.left d sq →
    ∀ hχ : IsIso (dualPullback P.theory.hM hQ.1 g.left W),
    let J := dmStackDerivedPullback r hQ.1 hV
    let Z := dmStackDerivedPullback G (SDM Y.scheme) hV
    let m := mapBaseChange P.theory.hM P.theory.hU hV (SDM Y.scheme) π P.theory.F l hQ.1
      (cartesianSquareCell sq).symm (Iso.refl _) (complexDual K)
    ∃ (hL : IsAlgebraicStack L) (T : RelativeDmCotangentPresentation s)
      (e : Cell(V,schemeStack base;G.vcomp (schemeStackMap Y.structureMap),s.vcomp (t.vcomp D.toBase)))
      (k : Z.obj K ⟶ J.obj (complexDual (H.obj W))),
      k ≫ dualPullback hQ.1 hV r (H.obj W) = pullbackToDual hV (SDM Y.scheme) G K ≫ complexDualMap
        (J.map m ≫ (adj(r,hQ.1,hV)).counit.app (Z.obj (complexDual K))) ∧
      k ≫ J.map (@inv _ _ _ _ (dualPullback P.theory.hM hQ.1 g.left W) hχ ≫ H.map (Θ.inv ≫ P.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB hD P.p q.left g.left γ.left d P.theory.pot.presentation R).val) ≫
        (RelativeDmCotangentDescent hQ.1 hV hD hL q.left s r t (twoFibreProductComm q.left t) R T).val =
      Z.map φY.hom ≫ (RelativeDmCotangentDescent (SDM Y.scheme) hV (SDM base).isAlgebraicStack hL
        (schemeStackMap Y.structureMap) s G (t.vcomp D.toBase) e A T).val := by
  intro π W H L t V r s l G Θ recov hV sq hsq hχ J Z m
  have hL : IsAlgebraicStack L := twoFibreProduct_isAlgebraicStack γ.left P.q hD P.theory.hB P.theory.hC
  obtain ⟨a⟩ := hL.nonempty_smoothAtlas
  let T := RelativeDmCotangentPresentation.ofSmoothAtlas (f := s) hV hL a
  let j : St L ⟶ St P.C := snd(γ.left,P.q)
  let eC : Cell(L,P.B;j.vcomp P.q,t.vcomp γ.left) := (twoFibreProductComm γ.left P.q).symm
  obtain ⟨eh⟩ := P.theory.valid.2.1
  have he : Cell(D.X,schemeStack base;γ.left.vcomp P.theory.b,D.toBase) := eqToIso (Over.w γ)
  let hs : Cell(L,schemeStack base;j.vcomp P.theory.h,t.vcomp D.toBase) :=
    whiskerLeftIso (B := SchPseudofunctor.{0}) j eh.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) j P.q P.theory.b).symm ≪≫
    whiskerRightIso (B := SchPseudofunctor.{0}) eC P.theory.b ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) t γ.left P.theory.b ≪≫
    whiskerLeftIso (B := SchPseudofunctor.{0}) t he
  obtain ⟨eρ,hpt⟩ := (bigJFixed_coherent_square_iff ..).mp hsq
  exact ⟨hL,T,bigJFixed_kernel_family P.theory A φY Θ recov hQ.1 hD hL hV q.left t r s
    (twoFibreProductComm q.left t) g.left γ.left j l d eC (cartesianSquareCell sq) eρ hpt
    (t.vcomp D.toBase) hs R T hχ⟩

end HodgeAtoms.Stack
