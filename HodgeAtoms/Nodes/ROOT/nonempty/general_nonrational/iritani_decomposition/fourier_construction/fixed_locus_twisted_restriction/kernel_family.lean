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

/-- Express the recovered arrow before cancelling the base comparison. -/
theorem bigJFixed_kernel_unwind {C : Type*} [Category C] {A B D E F G H : C}
    (a : A ⟶ B) (b : B ⟶ D) (i : D ⟶ E) (f : E ⟶ F) (g : A ⟶ G)
    (h : G ⟶ H) (m : F ⟶ H) (hm : IsIso m)
    (w : a ≫ b ≫ i ≫ f = g ≫ h ≫ inv m) : (a ≫ b ≫ i) ≫ f ≫ m = g ≫ h := by
  simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using congrArg (· ≫ m) w

/-- A single recovered universal morphism on a cartesian family gives a
kernel for the actual base change and the differential on the test curve. -/
theorem bigJFixed_kernel_family
    {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]}
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    (Θ : DerivedCategory.Q.obj D.pot.resolution ≅ complexDual ((R*(π,D.hM,D.hU)).obj
      ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)))) 
    (recov : bigJFixed_curve_recovery D A φY Θ)
    {N E L V : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hE : IsAlgebraicStack E)
    (hL : IsAlgebraicStack L) (hV : IsDeligneMumford V)
    (p' : St N ⟶ St E) (q' : St L ⟶ St E) (π' : St V ⟶ St N) (ρ' : St V ⟶ St L)
    (e' : π' ≫ p' ≅ ρ' ≫ q')
    (g : St N ⟶ St M.X) (i : St E ⟶ St B) (j : St L ⟶ St C) (l : St V ⟶ St U)
    (c : g ≫ p ≅ p' ≫ i) (eC : j ≫ q ≅ q' ≫ i)
    (cell : l ≫ π ≅ π' ≫ g) (eρ : l ≫ ρ ≅ ρ' ≫ j)
    (hpt : ∀ T x,
      (p.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π'.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e'.hom.as.app T).toNatTrans.app x) =
        (eComm.hom.as.app T).toNatTrans.app ((l.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ'.app T).toFunctor.obj x))
    (s : St L ⟶ St (schemeStack S)) (hs : j ≫ D.h ≅ s)
    (R : RelativeDmCotangentPresentation p') (T : RelativeDmCotangentPresentation ρ') :
    let W := (R*(π,D.hM,D.hU)).obj ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K))
    let H := dmStackDerivedPullback g D.hM hN
    let J := dmStackDerivedPullback π' hN hV
    let G := l ≫ D.F
    let Z := dmStackDerivedPullback G (SDM Y) hV
    let m := mapBaseChange D.hM D.hU hV (SDM Y) π D.F l hN cell.symm (Iso.refl _) (complexDual K)
    ∀ hχ : IsIso (dualPullback D.hM hN g W),
    ∃ (e : G ≫ schemeStackMap y ≅ ρ' ≫ s) (k : Z.obj K ⟶ J.obj (complexDual (H.obj W))),
      k ≫ dualPullback hN hV π' (H.obj W) = pullbackToDual hV (SDM Y) G K ≫ complexDualMap
        (J.map m ≫ (adj(π',hN,hV)).counit.app (Z.obj (complexDual K))) ∧
      k ≫ J.map (@inv _ _ _ _ (dualPullback D.hM hN g W) hχ ≫ H.map (Θ.inv ≫ D.pot.morphism) ≫
        (RelativeDmCotangentDescent D.hM hN D.hB hE p p' g i c D.pot.presentation R).val) ≫
        (RelativeDmCotangentDescent hN hV hE hL p' ρ' π' q' e' R T).val =
      Z.map φY.hom ≫ (RelativeDmCotangentDescent (SDM Y) hV (SDM S).isAlgebraicStack hL
        (schemeStackMap y) ρ' G s e A T).val := by
  intro W H J G Z m hχ
  let e : G ≫ schemeStackMap y ≅ ρ' ≫ s :=
    (α_ l D.F (schemeStackMap y)) ≪≫ whiskerLeftIso l D.eF ≪≫ (α_ l ρ D.h).symm ≪≫
      whiskerRightIso eρ D.h ≪≫ α_ ρ' j D.h ≪≫ whiskerLeftIso ρ' hs
  refine ⟨e,?_⟩
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
  let C₀ := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm D.pot.presentation Q).val
  have hcube := relativeDmCotangentDescent_cube D.hM hN D.hU hV D.hB hE D.hC hL
    p p' q q' π ρ π' ρ' eComm e' g i j l c eC cell eρ hpt D.pot.presentation R Q T
  have htarget := bigJFixed_kernel_target D.hU hV D.hC hL D.eF eρ e (Iso.refl _) hs A Q T φY
  obtain ⟨hbc,hi,hrec⟩ := (bigJFixed_curve_recovery_iff ..).mp recov
  let v := (adj(π,D.hM,D.hU)).counit.app ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K))
  let k := pullbackToDual D.hU (SDM Y) D.F K ≫ complexDualMap v ≫
    @inv _ _ _ _ (dualPullback D.hM D.hU π W) hi
  refine bigJFixed_kernel_realize D.hM D.hU hV (SDM Y) π D.F l hN cell (Iso.refl _) K
    (Θ.inv ≫ D.pot.morphism) _ _ C₀ _ _ _ k hχ ?_ ?_ ?_ htarget
  · unfold k
    erw [Category.assoc, Category.assoc, @IsIso.inv_hom_id _ _ _ _ _ hi, Category.comp_id]
    rfl
  · exact bigJFixed_kernel_unwind _ _ _ _ _ _ C₀ hbc hrec
  · simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    apply (cancel_epi ((dmDerivedPullbackCompIso π l D.hM D.hU hV).hom.app
      (D.pot.presentation.cotangentObject D.hM D.hB))).mp
    simp only [Iso.hom_inv_id_app_assoc]
    exact hcube

end HodgeAtoms.Stack
