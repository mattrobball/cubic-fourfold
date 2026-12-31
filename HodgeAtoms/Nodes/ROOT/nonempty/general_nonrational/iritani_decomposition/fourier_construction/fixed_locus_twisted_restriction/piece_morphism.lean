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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_paste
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

/-- Restricting sections to a component in the selected cartesian models
intertwines the two pulled obstruction arrows into the cotangent of the
test stack relative to the base of the cut. -/
theorem bigJFixed_piece_morphism {Y : SmoothProjectiveComplexVariety} {k n : ℕ} {β α : H₂(Y)}
    (P : PrestableTheory Y k β) (P₁ : PrestableTheory Y n α) {Q D : StackOver base}
    (q : StackOver.Hom Q D) (g : StackOver.Hom Q M(Y,k,β)) (x : StackOver.Hom Q M(Y,n,α))
    (γ : StackOver.Hom D P.base) (a : StackOver.Hom D P₁.base)
    (d : Cell(Q.X,P.B;g.left.vcomp P.p,q.left.vcomp γ.left))
    (e : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,q.left.vcomp a.left))
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsAlgebraicStack D.X)
    (R : RelativeDmCotangentPresentation q.left)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack) :
    let Z := complexDual K
    let proj : St (twoFibreProductStack P.p P.q) ⟶ St M(Y,k,β).X := fst(P.p,P.q)
    let proj₁ : St (twoFibreProductStack P₁.p P₁.q) ⟶ St M(Y,n,α).X := fst(P₁.p,P₁.q)
    let W := (R*(proj,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj Z)
    let W₁ := (R*(proj₁,P₁.theory.hM,P₁.theory.hU)).obj
      ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj Z)
    let H := dmStackDerivedPullback g.left P.theory.hM hQ.1
    let H₁ := dmStackDerivedPullback x.left P₁.theory.hM hQ.1
    let C := twoFibreProductStack γ.left P.q
    let C₁ := twoFibreProductStack a.left P₁.q
    let π := pulledCurves γ.left P.q
    let πL := pulledCurves a.left P₁.q
    let U := twoFibreProductStack q.left π
    let L := twoFibreProductStack q.left πL
    let π₀ : St U ⟶ St Q.X := fst(q.left,π)
    let π₁ : St L ⟶ St Q.X := fst(q.left,πL)
    let u := pulledFamilyMap P.p P.q q.left g.left γ.left d
    let u₁ := pulledFamilyMap P₁.p P₁.q q.left x.left a.left e
    let f := u.vcomp P.theory.F
    let f₁ := u₁.vcomp P₁.theory.F
    ∀ (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅ complexDual W)
      (Θ₁ : DerivedCategory.Q.obj P₁.theory.pot.resolution ≅ complexDual W₁),
    bigJFixed_curve_recovery P.theory A φY Θ →
    bigJFixed_curve_recovery P₁.theory A φY Θ₁ →
    ∀ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L)
      (sq : TwoCartesianSquareAt (Y := St U) proj g.left u π₀)
      (sq₁ : TwoCartesianSquareAt (Y := St L) proj₁ x.left u₁ π₁),
    bigJFixed_coherent_square P.p P.q q.left g.left γ.left d sq →
    bigJFixed_coherent_square P₁.p P₁.q q.left x.left a.left e sq₁ →
    ∀ (hχ : IsIso (dualPullback P.theory.hM hQ.1 g.left W))
      (hχ₁ : IsIso (dualPullback P₁.theory.hM hQ.1 x.left W₁))
      (i : St C₁ ⟶ St C) (c : Cell(C₁,D.X;πL,i.vcomp π))
      (ε : Cell(L,schemeStack Y.scheme;(pulledCurvePiece q.left i c).vcomp f,f₁))
      (l : H.obj W ⟶ H₁.obj W₁),
    let m := (Iso.refl (H.obj W)).hom ≫ mapBaseChange P.theory.hM P.theory.hU hU (SDM Y.scheme)
      proj P.theory.F u hQ.1 (cartesianSquareCell sq).symm (Iso.refl _) Z
    let m₁ := (Iso.refl (H₁.obj W₁)).hom ≫ mapBaseChange P₁.theory.hM P₁.theory.hU hL (SDM Y.scheme)
      proj₁ P₁.theory.F u₁ hQ.1 (cartesianSquareCell sq₁).symm (Iso.refl _) Z
    l ≫ m₁ = m ≫ mapRestriction hQ.1 hU hL (SDM Y.scheme) π₀ f (pulledCurvePiece q.left i c)
      (pulledCurvePiece_over q.left i c) ε Z →
    complexDualMap l ≫ @inv _ _ _ _ (dualPullback P.theory.hM hQ.1 g.left W) hχ ≫
      H.map (Θ.inv ≫ P.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB hD P.p q.left g.left γ.left d P.theory.pot.presentation R).val =
    @inv _ _ _ _ (dualPullback P₁.theory.hM hQ.1 x.left W₁) hχ₁ ≫
      H₁.map (Θ₁.inv ≫ P₁.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P₁.theory.hM hQ.1 P₁.theory.hB hD P₁.p q.left x.left a.left e P₁.theory.pot.presentation R).val := by
  intro Z proj proj₁ W W₁ H H₁ C C₁ π πL U L π₀ π₁ u u₁ f f₁ Θ Θ₁ hΘ hΘ₁ hU hL sq sq₁
    hs hs₁ hχ hχ₁ i c ε l m m₁ hl
  obtain ⟨hC,T,η,k₀,hk,hf⟩ := bigJFixed_piece_family P q g γ d hQ hD R A φY Θ hΘ hU sq hs hχ
  obtain ⟨hC₁,T₁,η₁,k₁,hj,hg⟩ := bigJFixed_piece_family P₁ q x a e hQ hD R A φY Θ₁ hΘ₁ hL sq₁ hs₁ hχ₁
  obtain ⟨_,hπ⟩ := P.pulled_isProperNodalFamily hQ q g γ d
  obtain ⟨_,hπ₁⟩ := P₁.pulled_isProperNodalFamily hQ q x a e
  have hc := bigJFixed_kernel_charts P₁ q x a e
  have hZ := complexDual_isBundleComplex hK
  have hm := (mapBaseChange_isIso P.theory.hM P.theory.hU hQ.1 hU (bigJFixed_universal_nodal P)
    P.theory.F sq (Iso.refl _) hZ).1
  have hm₁ := (mapBaseChange_isIso P₁.theory.hM P₁.theory.hU hQ.1 hL (bigJFixed_universal_nodal P₁)
    P₁.theory.F sq₁ (Iso.refl _) hZ).1
  obtain ⟨b,hb⟩ := bigJFixed_kernel_piece q.left i c
  have hp := bigJFixed_piece_paste hQ.1 hU hL hD hC hC₁ (twoFibreProductComm q.left π) b
    (twoFibreProductComm q.left πL) (pulledCurvePiece_over q.left i c) c.symm hb R T T₁
  let t : Cell(C₁,schemeStack base;i.vcomp (π.vcomp D.toBase),πL.vcomp D.toBase) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) i π D.toBase).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{0}) c.symm D.toBase
  have ht := bigJFixed_kernel_target hU hL hC hC₁ η b η₁ ε t A T T₁ φY
  have flat : IsRepresentableWith (HoldsViaSome @Flat) πL :=
    isRepresentableWith_fst_of_isTwoCartesian (stackTwoFibreProductCartesianCell_isTwoCartesian a.left P₁.q) P₁.flat
  have hi := bigJFixed_kernel_flat q.left πL hQ.1 hD hC₁ hL flat R T₁
  simp only [m₁,m,Iso.refl_hom] at hl
  erw [Category.id_comp, Category.id_comp] at hl
  exact bigJFixed_kernel_component hQ.1 hU hL π₀ f (pulledCurvePiece q.left i c)
    (pulledCurvePiece_over q.left i c) ε hπ hπ₁ hc R hD hK l
    (@asIso _ _ _ _ _ hm) (@asIso _ _ _ _ _ hm₁) _ _ _ _ _ _ _ k₀ k₁ hl hk hj hf hg hp ht hi

end HodgeAtoms.Stack
