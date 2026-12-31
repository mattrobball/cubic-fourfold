module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_arrow

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q

/-- **The obstruction arrow of a pulled-back family.** Let the representable map `M' ⟶ B'` lie over the map from the stable maps
to the stack of prestable curves. The arrow of the obstruction theory of the stable maps, pulled back to
`M'` and followed by the map of cotangent complexes, is the obstruction arrow of the pulled-back family
of maps to `Y`. -/
theorem PrestableTheory.pulled_isFamilyObstructionArrow {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) {M' B' : StackOver (Spec (.of ℂ))} (hM' : IsSeparatedDMFiniteType M')
    (p' : StackOver.Hom M' B') (hp' : IsRepresentableWith (fun _ _ _ => True) p'.left)
    (g : StackOver.Hom M' (stableMapDMRealization Y n β))
    (b : StackOver.Hom B' T.base)
    (c : Cell(M'.X, T.B; g.left.vcomp T.p, p'.left.vcomp b.left))
    (hB' : IsAlgebraicStack B'.X) {R : RelativeDmCotangentPresentation p'.left}
    (hR : ∃ a, R = .ofSmoothAtlas hM'.1 hB' a)
    (F : StackInGroupoids.Hom (twoFibreProductStack p'.left (pulledCurves b.left T.q)) (schemeStack Y.scheme))
    (hF : Nonempty (Cell(twoFibreProductStack p'.left (pulledCurves b.left T.q), schemeStack Y.scheme;
      (pulledFamilyMap T.p T.q p'.left g.left b.left c).vcomp T.theory.F, F))) :
    IsFamilyObstructionArrow Y.structureMap p'.left (pulledCurves b.left T.q) hM'.1 hB'
      (Pseudofunctor.StrongTrans.vcomp (pulledCurves b.left T.q) B'.toBase) F R
      ((dmStackDerivedPullback g.left T.theory.hM hM'.1).map T.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T.theory.hM hM'.1 T.theory.hB hB' T.p p'.left g.left b.left c
          T.theory.pot.presentation R).val) := by
  obtain ⟨aB', rfl⟩ := hR
  obtain ⟨eTarget⟩ := hF
  let q' := pulledCurves b.left T.q
  let π' := fst(p'.left,q')
  let ρ' := snd(p'.left,q')
  let iC := snd(b.left,T.q)
  let θ := pulledFamilyMap T.p T.q p'.left g.left b.left c
  have hq' := twoFiberProductFst_isRepresentableWith_gen b.left T.q B'.X.isGroupoid
    T.C.isGroupoid T.flat
  have hC' : IsAlgebraicStack (twoFibreProductStack b.left T.q) :=
    twoFibreProduct_isAlgebraicStack b.left T.q hB' T.theory.hB T.theory.hC
  obtain ⟨aC'⟩ := hC'.nonempty_smoothAtlas
  obtain ⟨hU', -⟩ := T.pulled_isProperNodalFamily hM' p' g b c
  have hρ' := twoFibreProductSnd_isRepresentableWith p'.left q' hp'
  obtain ⟨sq, eρ, hpt⟩ := pulledFamilyMap_cartesian T.p T.q p'.left g.left b.left c
  obtain ⟨eh⟩ := T.theory.valid.2.1
  have hb : b.left ≫ T.theory.b = B'.toBase := Over.w b
  have hh : Cell(twoFibreProductStack b.left T.q, schemeStack (Spec (.of ℂ));
      iC ≫ T.theory.h, q' ≫ B'.toBase) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) iC eh.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) iC T.q T.theory.b).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm b.left T.q).symm T.theory.b ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) q' b.left T.theory.b ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q' (eqToIso hb)
  have eF' : Cell(twoFibreProductStack p'.left q', schemeStack (Spec (.of ℂ));
      F.vcomp (schemeStackMap Y.structureMap), ρ'.vcomp (Pseudofunctor.StrongTrans.vcomp q' B'.toBase)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eTarget.symm _ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) θ T.theory.F _ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) θ T.theory.eF ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) θ _ T.theory.h).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eρ T.theory.h ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) ρ' iC T.theory.h ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ρ' hh
  refine isMapObstructionArrow_pullback Y.structureMap
    T.theory.hM hM'.1 T.theory.hU hU' T.theory.hB hB' T.theory.hC hC' T.p T.q
    (fst(T.p,T.q)) (snd(T.p,T.q)) (twoFibreProductComm T.p T.q)
    p'.left q' π' ρ' (twoFibreProductComm p'.left q') g.left θ b.left iC sq c
    (twoFibreProductComm b.left T.q).symm eρ hpt T.theory.hρ hρ'
    T.theory.h T.theory.F T.theory.eF (Pseudofunctor.StrongTrans.vcomp q' B'.toBase) F eF' T.theory.system
    hh eTarget T.theory.hc T.theory.valid.2.2.2.1 T.theory.a T.theory.a' T.theory.aS aB' aC'
    T.theory.pot.presentation T.theory.pot.morphism T.theory.valid.2.2.2.2.2 ?_
  intro hc'
  have hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.scheme)
  have hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec (.of ℂ)))
  exact cotangentMorphismDescentOnSquare_of_cartesian Y.structureMap hM'.1 hU' hB' hC'
    p'.left q' π' ρ' (twoFibreProductComm p'.left q') hq'
    (twoFibreProduct_squareComparison_isEquivalence p'.left q') hY hS hρ' (Pseudofunctor.StrongTrans.vcomp q' B'.toBase)
    F eF' T.theory.system hc' T.theory.valid.2.2.2.1 M'.toBase

end HodgeAtoms.Stack
