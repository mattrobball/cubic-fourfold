module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_dimension
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.Topology.JacobsonSpace

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
local instance universalCurveChartStrongTransCategory {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false

/-- Every object of a stack `𝒞` over a scheme `S` at an algebraically closed field is
isomorphic to the value of some chart `Q m = (E m).hom.vcomp (fst q0 (q m))` at a point
of its total space `N m`, where `q0 : 𝒞 ⟶ B`, the charts `q m` from schemes `M m` to `B`,
and the equivalences `E m` between `schemeStack (N m)` and the 2-fibre product of `q0`
with `q m` are given, and the charts `q m` jointly cover `B` in the smooth topology
(the cover fact `hc` of `diagonalAndMarkedAtlas`): first lift `q0 x` through the smooth
cover, take a field point of the cover scheme (possible since the field is algebraically
closed), and then use essential surjectivity of `E m` at the pair `(x, a, iso)`. -/
theorem universalCurveChart_surjective {S : Scheme.{0}} {ι : Type} {B 𝒞 : StackOver S}
    {M N : ι → Over S} {q0 : StackInGroupoids.Hom 𝒞.X B.X}
    {q : ∀ m, StackInGroupoids.Hom (schemeStack (M m).left) B.X}
    {E : ∀ m, Bicategory.Equivalence (schemeStack (N m).left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} q0 (q m))}
    (hc : ∀ (T : Scheme.{0}) (x : B.X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ 𝒰 : Scheme.Cover.{0} (Scheme.precoverage @Smooth) T, ∀ i : 𝒰.I₀,
        ∃ (m : ι) (a : 𝒰.X i ⟶ (M m).left),
          Nonempty (((q m).app ⟨op (𝒰.X i)⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
            (B.X.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj x))
    (K : Type 0) [Field K] [IsAlgClosed K]
    (x' : 𝒞.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    ∃ (m : ι) (a : Spec (CommRingCat.of K) ⟶ (N m).left),
      Nonempty ((((E m).hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q0 (q m))).app
          ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅ x') := by
  -- Step 1: the charts `q m` jointly cover `B` on algebraically closed field points.
  have hBsurj : ∀ (K : Type 0) [Field K] [IsAlgClosed K]
      (x : B.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (m : ι) (a : Spec (CommRingCat.of K) ⟶ (M m).left),
        Nonempty (((q m).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ⟨⟨a⟩⟩ ≅ x) := by
    intro K _ _ x
    obtain ⟨𝒰, h𝒰⟩ := hc (Spec (CommRingCat.of K)) x
    have : Scheme.JointlySurjective (Scheme.precoverage @Smooth) :=
      Scheme.instJointlySurjectivePrecoverage (P := @Smooth)
    obtain ⟨idx, y0, -⟩ := Scheme.Cover.exists_eq 𝒰 (default : Spec (CommRingCat.of K))
    have hsm : Smooth (𝒰.f idx) := 𝒰.map_prop idx
    have : JacobsonSpace (Spec (CommRingCat.of K)) := inferInstance
    have : JacobsonSpace (𝒰.X idx) := LocallyOfFiniteType.jacobsonSpace (𝒰.f idx)
    obtain ⟨w, -, hw⟩ :=
      nonempty_inter_closedPoints (X := 𝒰.X idx) (Z := Set.univ) ⟨y0, trivial⟩
        isClosed_univ.isLocallyClosed
    let si : Spec (CommRingCat.of K) ⟶ 𝒰.X idx := pointOfClosedPoint (𝒰.f idx) w hw
    have hsi : si ≫ 𝒰.f idx = 𝟙 (Spec (CommRingCat.of K)) :=
      pointOfClosedPoint_comp (𝒰.f idx) w hw
    obtain ⟨m, aidx, ⟨iso_a⟩⟩ := h𝒰 idx
    refine ⟨m, si ≫ aidx, ⟨?_⟩⟩
    have hcomp : (𝒰.f idx).op.toLoc ≫ si.op.toLoc =
        (𝟙 (Spec (CommRingCat.of K))).op.toLoc :=
      congrArg Quiver.Hom.toLoc (show (𝒰.f idx).op ≫ si.op =
        (𝟙 (Spec (CommRingCat.of K))).op by rw [← op_comp, hsi])
    exact (Cat.Hom.toNatIso ((q m).naturality si.op.toLoc)).app ⟨⟨aidx⟩⟩ ≪≫
      (B.X.toSchPseudofunctor.map si.op.toLoc).toFunctor.mapIso iso_a ≪≫
      ((Cat.Hom.toNatIso (B.X.toSchPseudofunctor.mapComp (𝒰.f idx).op.toLoc
        si.op.toLoc)).app x).symm ≪≫
      eqToIso (congrArg (fun g => (B.X.toSchPseudofunctor.map g).toFunctor.obj x)
        hcomp) ≪≫
      (Cat.Hom.toNatIso (B.X.toSchPseudofunctor.mapId'
        (𝟙 (Spec (CommRingCat.of K))).op.toLoc)).app x
  -- Step 2: lift `q0 x'` to a chart value, via the pair `(x', a, iso)` in the
  -- 2-fibre product and essential surjectivity of `E m`.
  obtain ⟨m, a', ⟨iso_s⟩⟩ := hBsurj K ((q0.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x')
  let pairObj : (TauCeti.Stack.twoFiberProduct.{1, 0} q0 (q m)).obj
      ⟨op (Spec (CommRingCat.of K))⟩ :=
    ⟨x', ⟨⟨a'⟩⟩, iso_s.symm⟩
  haveI : ((E m).hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.IsEquivalence :=
    isEquivalence_app_of_bicategoricalEquivalence (E m) _
  obtain ⟨src, ⟨isoSrc⟩⟩ := Functor.EssSurj.mem_essImage
    ((E m).hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor pairObj
  refine ⟨m, src.down.as, ⟨?_⟩⟩
  exact (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q0 (q m)).app
    ⟨op (Spec (CommRingCat.of K))⟩ |>.toFunctor.mapIso isoSrc

end HodgeAtoms.Stack