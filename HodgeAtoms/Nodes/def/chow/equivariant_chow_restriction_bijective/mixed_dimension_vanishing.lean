module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import StacksFrontier.Topology.Dimension.NowhereDense
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Above the dimension bound a good pair may have empty free locus. -/
theorem exists_empty_stablePair (k : Type u) [Field k] (r : ℕ) (v d : ℤ) (h : d < v) :
    ∃ a : EdidinGrahamStablePair (K := k) r v d, IsEmpty a.pair.quotient.left := by
  let a : EdidinGrahamStablePair (K := k) r v d := mkStandardStablePair v d 0 (by omega)
  let inst := a.pair.action
  let B := Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k)))
  let t : B ⟶ a.pair.quotient := Over.homMk (Scheme.emptyTo _) (Scheme.empty_ext _ _)
  let P := QuotientStack.pullbackObj t a.pair.openTorsor
  have hB : IsEmpty B.left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  have hE : IsEmpty P.E.left := ⟨fun x => hB.false (P.π.left x)⟩
  have ho : IsOpenImmersion B.hom := isOpenImmersion_of_isEmpty _
  have hc : QuasiCompact B.hom := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  let b : EdidinGrahamGoodPair (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) 0 :=
    { dimension := a.pair.dimension
      action := a.pair.action
      linear := a.pair.linear
      quotient := B
      separated := inferInstanceAs (IsSeparated B.hom)
      finiteType := inferInstanceAs (LocallyOfFiniteType B.hom)
      quasiCompact := hc
      openTorsor := P
      isOpen := isOpenImmersion_of_isEmpty P.eps.left
      codimension := by
        rw [Set.range_eq_empty, Set.compl_empty, Stacks.topologicalKrullDim_univ,
          Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin]
        simp }
  obtain ⟨c, hc'⟩ := torsor_classifyingMap_exists _ b.quotient b.torsorObject
  exact ⟨⟨0, by omega, b, c, hc'⟩, hB⟩

/-- Evaluate above the dimension at the empty approximation. -/
theorem equivariantChowGroup_subsingleton_of_gt (X : AffineEquivariantDMStack k r)
    (i : ℤ) (hi : X.toStackOver.chowDimension < i) :
    Subsingleton (EquivariantChowGroup X i) := by
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · obtain ⟨a, ha⟩ := exists_empty_stablePair k r i _ hi
    let q := stackActionQuotientForget T X.stack X.action
    have hn : ¬ Nonempty (GeometricPoint (a.mixed q).X) := by
      rintro ⟨p⟩
      let U := Spec (CommRingCat.of p.K)
      let x := (p.point.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩
      let π := StackOver.twoFibreProductSnd q a.classifying
      let f : U ⟶ a.pair.quotient.left := ((π.left.app ⟨op U⟩).toFunctor.obj x).down.as
      exact ha.false (f (Classical.ofNonempty : Spec (CommRingCat.of p.K)))
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    have := rationalChowGroup_subsingleton_of_isEmpty (a.mixed q).X (i + a.pair.dimension - r)
    exact ⟨fun x y => (equivariantChowEval_bijective X i hX a).1 (Subsingleton.elim _ _)⟩
  · exact equivariantChowGroup_subsingleton X i hX

/-- The shifted upper bound holds at every mixed stage by changing the stable degree. -/
theorem mixedSpace_rationalChowGroup_subsingleton_of_gt
    (X : AffineEquivariantDMStack k r) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    {j : ℤ} (b : EdidinGrahamStablePair (K := k) r j X.toStackOver.chowDimension)
    (d : ℤ) (hd : X.toStackOver.chowDimension + (b.pair.dimension : ℤ) - (r : ℤ) < d) :
    Subsingleton (rationalChowGroup (b.mixed (stackActionQuotientForget T X.stack X.action)).X d) := by
  let i : ℤ := d - b.pair.dimension + r
  have hi : X.toStackOver.chowDimension < i := by unfold i; omega
  let a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension :=
    ⟨b.codim, by omega, b.pair, b.classifying, b.classifies⟩
  have := equivariantChowGroup_subsingleton_of_gt X i hi
  have he : d = i + b.pair.dimension - r := by unfold i; omega
  rw [he]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', hx⟩ := (equivariantChowEval_bijective X i hX a).2 x
  obtain ⟨y', hy⟩ := (equivariantChowEval_bijective X i hX a).2 y
  exact hx.symm.trans ((congrArg (fun z : EquivariantChowGroup X i => z.val a)
    (Subsingleton.elim x' y')).trans hy)

end HodgeAtoms.Stack
