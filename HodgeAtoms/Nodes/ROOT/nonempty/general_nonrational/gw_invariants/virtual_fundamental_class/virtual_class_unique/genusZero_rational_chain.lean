module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_projectiveLine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
import TauCeti.Topology.Connected.IrreducibleComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected

public section
open CategoryTheory.Limits

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem genusZero_rational_chain
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} (d : D ⟶ Spec (.of K))
    [PrestableFamily d] (hg : GenusZero d) {A : Type} (F : (Spec (.of K) ⟶ D) → A)
    (h : ∀ (j : projectiveLine K ⟶ D) (r : Spec (.of K) ⟶ Spec (.of K))
      (hj : j ≫ d = (projectiveLine K ↘ Spec (.of K)) ≫ r)
      (u v : Spec (.of K) ⟶ projectiveLine K)
      (hu : u ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hv : v ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _), F (u ≫ j) = F (v ≫ j))
    (x y : Spec (.of K) ⟶ D) (hxy : x ≫ d = y ≫ d) : F x = F y := by
  let S := Spec (.of K)
  let r := x ≫ d
  let X := pullback d r
  let p : X ⟶ S := pullback.snd d r
  let q : X ⟶ D := pullback.fst d r
  have hqd : q ≫ d = p ≫ r := pullback.condition
  have hp : GenusZero p := GenusZero.of_isPullback (IsPullback.of_hasPullback d r) hg
  have : PrestableFamily p := inferInstanceAs (PrestableFamily (pullback.snd d r))
  have : IsNoetherian X := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K p
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have hcoh := subsingleton_cohomology_one_of_genusZero p hp
  let o : S := IsLocalRing.closedPoint K
  let a : S ⟶ X := pullback.lift x (𝟙 S) (Category.id_comp r).symm
  let b : S ⟶ X := pullback.lift y (𝟙 S) (hxy.symm.trans (Category.id_comp r).symm)
  have hap : a ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have haq : a ≫ q = x := pullback.lift_fst _ _ _
  have hbp : b ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hbq : b ≫ q = y := pullback.lift_fst _ _ _
  let Good : Set X := {z | ∀ u : S ⟶ X, u ≫ p = 𝟙 _ → u o = z → F x = F (u ≫ q)}
  have spread (E : Set X) (hE : E ∈ irreducibleComponents X)
      (u : S ⟶ X) (hu : u ≫ p = 𝟙 _) (hmem : u o ∈ E) (hu' : F x = F (u ≫ q)) :
      E ⊆ Good := by
    intro z hz v hv hvz
    obtain ⟨e, u', huf, he, _⟩ :=
      HodgeAtoms.exists_iso_projectiveLine_of_irreducibleComponent p hcoh hE u hu hmem
    obtain ⟨v', hvf⟩ :=
      HodgeAtoms.exists_factor_irreducibleComponent_of_mem hE v (hvz.symm ▸ hz)
    let l := X.irreducibleComponentι E hE
    let j := e.inv ≫ l ≫ q
    have ej : e.hom ≫ j = l ≫ q := e.hom_inv_id_assoc _
    have hj : j ≫ d = (projectiveLine K ↘ Spec (.of K)) ≫ r := by
      apply (cancel_epi e.hom).mp
      rw [← Category.assoc, ej, Category.assoc, hqd, ← Category.assoc e.hom, he, Category.assoc]
    have h1 := h j r hj (u' ≫ e.hom) (v' ≫ e.hom)
      (by rw [Category.assoc, he, ← Category.assoc, huf, hu])
      (by rw [Category.assoc, he, ← Category.assoc, hvf, hv])
    dsimp only [l] at ej
    rw [Category.assoc, Category.assoc v', ej, ← Category.assoc u', ← Category.assoc v',
      huf, hvf] at h1
    exact hu'.trans h1
  have all : (Set.univ : Set X) ⊆ Good := by
    refine IsPreconnected.subset_of_irreducibleComponents
      (Cl := closedPoints X) (EE := ∅) isPreconnected_univ
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_ ?_
      (fun _ _ h => h) ?_ ?_ ?_
    · intro Z hZ hn
      exact nonempty_inter_closedPoints (hn.mono Set.inter_subset_left) hZ.isLocallyClosed
    · rw [Set.sdiff_empty, closure_closedPoints]
    · intro z _
      exact ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z,
        mem_irreducibleComponent, z, mem_irreducibleComponent, trivial⟩
    · intro z hz E _ E' hE' h1 h2 _ _ hG
      let u := pointOfClosedPoint p z (mem_closedPoints_iff.mp hz)
      have hu : u ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
      have hv : u o = z := pointOfClosedPoint_apply _ _ _ _
      exact spread E' hE' u hu (hv.symm ▸ h2) (hG h1 u hu hv)
    · exact ⟨irreducibleComponent (a o), irreducibleComponent_mem_irreducibleComponents _,
        ⟨a o, mem_irreducibleComponent, trivial⟩, spread _ (irreducibleComponent_mem_irreducibleComponents _)
          a hap mem_irreducibleComponent (by rw [haq])⟩
  exact (all (Set.mem_univ (b o)) b hbp rfl).trans (congrArg F hbq)

end HodgeAtoms.Stack
