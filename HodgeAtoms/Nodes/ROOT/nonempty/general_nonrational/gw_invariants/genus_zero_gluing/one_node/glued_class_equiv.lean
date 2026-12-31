module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cone_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.quotient_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- The virtual class of the maps from the glued curves is preserved by an equivalence `q : Q' ⟶ Q` that is
compatible with the three families of stable maps. -/
theorem IsGluedVirtualClass.of_equiv {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {Q Q' : StackOver (Spec (.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)
    (hQ' : IsSeparatedDMFiniteType Q') {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
    {g : StackOver.Hom Q M(Y,k,β)} {x' : StackOver.Hom Q' M(Y,n₁,β₁)}
    {y' : StackOver.Hom Q' M(Y,n₂,β₂)} {g' : StackOver.Hom Q' M(Y,k,β)} (q : StackOver.Hom Q' Q)
    (hq : q.left.IsFiberwiseEquiv) (flat : IsFlatMorphismDMStacks q.left)
    (pure : IsPureRelativeDimensionDMStacks q.left 0)
    (hx : Nonempty (Cell(Q'.X, M(Y,n₁,β₁).X; q.left.vcomp x.left, x'.left)))
    (hy : Nonempty (Cell(Q'.X, M(Y,n₂,β₂).X; q.left.vcomp y.left, y'.left)))
    (hg : Nonempty (Cell(Q'.X, M(Y,k,β).X; q.left.vcomp g.left, g'.left))) {m : ℤ}
    {c : rationalChowGroup Q.X m} (hc : IsGluedVirtualClass x y g c) :
    IsGluedVirtualClass x' y' g' (rationalChowReindex (Int.add_zero m)
      (rationalChowFlatPullback hQ' hQ q flat 0 pure m c)) := by
  obtain ⟨T₁, T₂, T, D, b, hD, a₁, a₂, hcart, hwQ, qD, hcell₁, hcell₂, E, hEiso, r₁, r₀, W, hd, hceq⟩ :=
    hc.exists_theory
  obtain ⟨cx⟩ := hx
  obtain ⟨cy⟩ := hy
  obtain ⟨cg⟩ := hg
  obtain ⟨eiso⟩ := hEiso
  obtain ⟨hc₁⟩ := hcell₁
  obtain ⟨hc₂⟩ := hcell₂
  obtain ⟨p', hp'⟩ := StackOver.exists_comp_hom q qD
  have e : (q.left ≫ qD.left : Q'.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅
      p'.left ≫ (𝟙 D.X : StackInGroupoids.Hom D.X D.X) :=
    eqToIso hp'.symm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      (p'.left : Q'.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)).symm
  obtain ⟨F, w', compatF, hclass⟩ :=
    behrendFantechiVirtualClass_equiv hwQ hQ' hD qD p' q hq flat pure e E W
  obtain ⟨cF, -⟩ := compatF
  have cell₁' : Cell(Q'.X, T₁.B; p'.left.vcomp a₁.left, x'.left.vcomp T₁.p) := by
    rw [hp']
    exact Bicategory.associator (B := SchPseudofunctor.{0}) q.left qD.left a₁.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left hc₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q.left x.left T₁.p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cx T₁.p
  have cell₂' : Cell(Q'.X, T₂.B; p'.left.vcomp a₂.left, y'.left.vcomp T₂.p) := by
    rw [hp']
    exact Bicategory.associator (B := SchPseudofunctor.{0}) q.left qD.left a₂.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left hc₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q.left y.left T₂.p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cy T₂.p
  obtain ⟨hcomp⟩ := nonempty_dmStackDerivedPullback_comp_iso (f := g.left) (g := q.left)
    (k := q.left.vcomp g.left) rfl T.theory.hM hwQ.1 hQ'.1
  have hres : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q'.X)) inferInstance
      (DerivedCategory.Q.obj F.resolution)
      ((dmStackDerivedPullback g'.left T.theory.hM hQ'.1).obj
        (DerivedCategory.Q.obj T.theory.pot.resolution))) :=
    ⟨cF.symm ≪≫ (dmStackDerivedPullback q.left hwQ.1 hQ'.1).mapIso eiso ≪≫
      hcomp.app _ ≪≫ (dmEtaleDerivedTwoMorphism T.theory.hM hQ'.1 cg).app _⟩
  have step1 : rationalChowReindex (Int.add_zero m)
        (rationalChowFlatPullback hQ' hQ q flat 0 pure m c) =
      rationalChowReindex ((congrArg (· + ((0 : ℕ) : ℤ)) hd).trans (Int.add_zero m))
        (rationalChowFlatPullback hQ' hQ q flat 0 pure _
          (behrendFantechiVirtualClass hwQ hD qD E W)) := by
    rw [hceq, rationalChowFlatPullback_reindex hQ' hQ q flat 0 pure hd
      (behrendFantechiVirtualClass hwQ hD qD E W)]
    exact rationalChowReindex_trans _ _ _
  have step2 : rationalChowReindex hd (behrendFantechiVirtualClass hQ' hD p' F w') =
      rationalChowReindex ((Int.add_zero _).trans hd)
        (rationalChowFlatPullback hQ' hwQ q flat 0 pure _
          (behrendFantechiVirtualClass hwQ hD qD E W)) := by
    rw [← hclass]
    exact rationalChowReindex_trans _ _ _
  have hfinal : rationalChowReindex (Int.add_zero m)
        (rationalChowFlatPullback hQ' hQ q flat 0 pure m c) =
      rationalChowReindex hd (behrendFantechiVirtualClass hQ' hD p' F w') :=
    Eq.trans step1 (Eq.trans (rationalChowReindex_eq_proof _ _ _) step2.symm)
  exact ⟨⟨T₁, T₂, T, D, b, hD, a₁, a₂, hcart, hQ', p', ⟨cell₁'⟩, ⟨cell₂'⟩, F, hres, r₁, r₀,
    w', hd, hfinal⟩⟩

end HodgeAtoms
