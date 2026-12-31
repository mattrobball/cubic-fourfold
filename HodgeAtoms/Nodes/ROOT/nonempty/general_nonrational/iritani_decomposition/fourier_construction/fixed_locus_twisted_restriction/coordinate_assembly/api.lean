module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_composite
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_coordinates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
theorem bigJFixed_coordinate_assembly
    (ρ : T ⟶ T) (X₀ : AffineEquivariantDMStack ℂ 1)
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (inc : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action inc))
    (k0 s : ℕ) (hc : X₀.toStackOver.chowDimension - (k0 : ℤ) < ((s+1 : ℕ) : ℤ))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (dCov : ℕ) (ev : Fin n → C(complexAlgebraicSpaceRealization.obj U,Y))
    (hbase : bigJFixed_projection_tests X₀ k0 s hc D)
    (hmarks : bigJFixed_marked_points ρ X₀ F hF hdesc X inc hi k0 s hc π D ev) :
    bigJFixed_mapped_cover ρ X₀ F hF hdesc X inc hi k0 s hc π D dCov ev := by
  unfold bigJFixed_mapped_cover
  intro FF a₀ heq A W hW a hs hr aF H M f g q hq dim e hgf hgl pos hg hsq hcell MF ρF bF fP
  unfold bigJFixed_projection_tests at hbase
  obtain ⟨ψ, hψ⟩ := hbase heq
  obtain ⟨hb, _⟩ := stackActionMixedQuotientMapAlong_snd T F FF.action a.classifying X.stack X.action inc
  let bM := StackOver.twoFibreProductSnd (qMap X) a.classifying
  let bW := StackOver.twoFibreProductSnd (qMap X₀) a₀.classifying
  obtain ⟨gP, pF, hfin, hflat, hdeg, hleft, htest⟩ :=
    bigJFixed_projective_composite (B := a.pair.quotient) (C := a₀.pair.quotient)
      (L := MF) (M := M) (W := W) bF bM bW f q hb g hgf hgl dCov hg hsq s ψ
  refine ⟨gP, pF, hfin, hflat, hdeg, hleft, ?_⟩
  intro Z _ _ _ _ _ _ u
  let uf : Rep(Z).toOver ⟶ Rep(D.P).toOver := u ≫ fP
  let ua : Rep(Z).toOver ⟶ (StackOver.ofAlgSpace U).toOver := (u ≫ ρF) ≫ π
  obtain ⟨c, aZ, hcZ, haZ⟩ := bigJFixed_test_maps Z D.P (A := U) uf ua
  obtain ⟨l, hl, hl'⟩ := htest Z u
  refine ⟨c, aZ, l, hcZ, haZ, hl, ?_, ?_⟩
  · unfold bigJFixed_marked_points at hmarks
    exact hmarks heq a hs hr q hcell Z u c aZ hcZ haZ
  · let uq : Rep(Z).toOver ⟶ W.toOver := (u ≫ f) ≫ q
    have hcc : schemeStackMap c.left = uq.left.vcomp
        ((show W.toOver ⟶ Rep(D.P).toOver from eqToHom (congrArg StackOver.toOver heq) ≫ D.ev PUnit.unit).left) := by
      rw [hcZ]
      change uf.left = (show Rep(Z).toOver ⟶ Rep(D.P).toOver from
        uq ≫ eqToHom (congrArg StackOver.toOver heq) ≫ D.ev PUnit.unit).left
      dsimp only [uf, uq, fP]
      simp only [Category.assoc]
    exact hψ Z uq c l hcc hl'

end HodgeAtoms
