module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.near_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack
open scoped Bicategory Pseudofunctor.StrongTrans
/-- An isolated fixed marking admits a branch whose normalized map is not fixed. -/
theorem bigJFixed_isolated_branch :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ {n : ℕ} (j : Fin n) (ξ : MarkedMapObject Y.over.hom (𝟙 S) n),
    let C := ξ.of.obj.curve
    let Z := (ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left
    let x := C.marking j (IsLocalRing.closedPoint ℂ)
    connectedComponentIn Z x = {x} →
    ¬ (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
      (k : Q'.left ⟶ ξ.of.obj.curve.total) (_ : k ≫ ξ.of.obj.curve.toBase = Q'.hom)
      (_ : ξ.of.obj.curve.marking j (IsLocalRing.closedPoint ℂ) ∈ Set.range k)
      (f : Q' ⟶ Y.over), k ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := fun {n : ℕ} => bigJFixed_branch_test Y F₀ i₀ hfix b (n := n)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro n j ξ C Z x one stat
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : IsNoetherian C.total := isNoetherian_of_finiteType (show C.total ⟶ S from C.toBase)
  have hit : x ∈ Z := connectedComponentIn_subset Z x (by rw [one]; exact Set.mem_singleton _)
  let E := irreducibleComponent x
  have hE : E ∈ irreducibleComponents C.total := irreducibleComponent_mem_irreducibleComponents x
  let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
  let Q := Over.mk (ν ≫ C.toBase)
  have ha : Set.range (C.marking j) ⊆ E ∩ Z := by
    rintro _ ⟨y,rfl⟩
    rw [show y = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact ⟨mem_irreducibleComponent,hit⟩
  obtain ⟨u,m,_,mark,hm,st⟩ := test ξ hE (C.marking j) (C.marking_comp_toBase j)
    (ha.trans Set.inter_subset_left) (ha.trans Set.inter_subset_right)
  obtain ⟨iq,nt,_,sq,_⟩ := bigJFixed_normalized_branch Y.over.hom (𝟙 S) n ξ hE
  have : IsIntegral Q.left := iq
  have : Smooth Q.hom := sq
  have sub : E ⊆ Z := by
    apply st.mp
    apply stat Q ν rfl _ m hm
    exact ⟨u (IsLocalRing.closedPoint ℂ), congrArg (fun f : S ⟶ C.total =>
      f (IsLocalRing.closedPoint ℂ)) mark⟩
  have single := hE.1.isConnected.isPreconnected.subset_connectedComponentIn
    (show x ∈ E from mem_irreducibleComponent) sub
  rw [one] at single
  have ⟨inj,ran⟩ := component_fromNormalization_injective_range ℂ C.toBase (A0 C.toBase ξ.of.property) hE
  obtain ⟨z,t,ne⟩ := nt.exists_pair_ne
  apply ne
  apply inj
  rw [← ran] at single
  exact (show ν z = x from single ⟨z,rfl⟩).trans (show ν t = x from single ⟨t,rfl⟩).symm
end HodgeAtoms
