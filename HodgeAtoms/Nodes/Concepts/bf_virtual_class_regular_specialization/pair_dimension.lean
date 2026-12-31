module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_pair
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.compatible_centres
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.relative_dimension
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.AffineFamilies
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_pairDimension {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {c : ℕ} {b : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b)
    (i : StackOver.Hom Y' Y) (hi : IsClosedImmersion i.left)
    (t : StackOver.Hom B Y)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - c))
    (hj : IsClosedImmersion (StackOver.twoFibreProductFst t i).left)
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    (W : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion W.i]
    [IsAffine W.P] [IsIntegral W.P]
    {C : Scheme.{0}} [IsIntegral C] (k : C ⟶ W.P) [AlgebraicGeometry.IsClosedImmersion k]
    (m : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct t i).X)
    (hs : IsTwoCartesian m (schemeStackMap k) (StackOver.twoFibreProductFst t i).left W.toTarget)
    {T U : Scheme.{0}} [IsAffine T] (k₀ : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion k₀]
    {q : StackInGroupoids.Hom (schemeStack U) Y'.X} {v : StackInGroupoids.Hom (schemeStack T) Y.X}
    (ht : IsTwoCartesian q (schemeStackMap k₀) i.left v)
    (r : W.P ⟶ T) (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp v) (W.toTarget.vcomp t.left))
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (V : FiniteLocallyFreeSheaf W.U) (d : W.i.conormal.obj ⟶ V.obj)
    (hd : IsChartCotangentDifferential hB.1 a W V.obj d) :
    k.ker.ideal ⟨⊤, isAffineOpen_top W.P⟩ =
      (k₀.ker.ideal ⟨⊤, isAffineOpen_top T⟩).map r.appTop.hom ∧
    ∃ (f : W.P ⟶ Spec (.of K)) (x : C) (n : ℕ), Smooth f ∧ Smooth (k ≫ f) ∧
      TauCeti.topologicalKrullDimAt C x = ↑(n : ℕ∞) ∧
      TauCeti.topologicalKrullDimAt W.P (k x) = ↑((n+c : ℕ) : ℕ∞) ∧
      ∀ y : W.U, (n : ℤ) + c - V.rank y = b := by
  have pb := isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian t.left i.left)
  obtain ⟨_,sq,_⟩ := exists_closedChart_centreComparison hi pb ht hs r e.symm
  constructor
  · rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback k₀ sq, Stacks.Hilbert.comap_ideal_top]
  obtain ⟨f,hf,hk⟩ := regularSpecialization_smoothPair hB hB' _ k m W.toTarget W.smooth hs
  obtain ⟨x⟩ := (inferInstance : Nonempty C)
  obtain ⟨L,_,_,u,hu⟩ := exists_geometricPoint_of_point x
  obtain ⟨n,hn,hc⟩ := regularSpecialization_centreDimension hB hB' _ hj k m W.toTarget
    (isRepresentableWith_fst_of_isTwoCartesian hs W.smooth) W.smooth hs u
  rw [hu] at hn hc
  refine ⟨f,x,n,hf,hk,hn,hc,?_⟩
  intro y
  obtain ⟨F,_,_,w,hw⟩ := exists_geometricPoint_of_point y
  obtain ⟨l,hl,hr⟩ := regularSpecialization_frameDimension hB W a V d hd w
  rw [hw] at hr
  have eq : l = n + c := by
    rw [tauCeti_topologicalKrullDimAt_eq_stacks,
      ← Stacks.AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K W.P f] at hl hc
    exact_mod_cast hl.symm.trans hc
  rw [eq, Nat.cast_add] at hr
  exact hr
end HodgeAtoms.Stack
