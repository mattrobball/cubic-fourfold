module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_branch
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

/-- A normalized component through a node mapping to the chosen fixed
component is stationary exactly when the entire component maps there. -/
theorem bigJFixed_branch_test :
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
    ∀ {n : ℕ} (ξ : MarkedMapObject Y.over.hom (𝟙 S) n),
    let C := ξ.of.obj.curve
    let f := ξ.of.obj.map ≫ pullback.fst _ _
    ∀ {E : Set C.total} (hE : E ∈ irreducibleComponents C.total)
      (σ : S ⟶ C.total), σ ≫ C.toBase = 𝟙 _ →
      Set.range σ ⊆ E → Set.range σ ⊆ f ⁻¹' Set.range i₀.left →
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    let Q := Over.mk (ν ≫ C.toBase)
    ∃ (s : S ⟶ Q.left) (g : Q ⟶ Y.over), s ≫ Q.hom = 𝟙 _ ∧ s ≫ ν = σ ∧
      ν ≫ f = g.left ∧
      (g ∈ (fixedPointFunctor (T').X Y.over).obj (op Q) ↔ E ⊆ f ⁻¹' Set.range i₀.left) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := bigJFixed_fixed_range Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro n ξ C f E hE σ hs sub hit ν Q
  have : IsNoetherian C.total := isNoetherian_of_finiteType C.toBase
  obtain ⟨iq,_,mono,sq,_⟩ := bigJFixed_normalized_branch Y.over.hom (𝟙 S) n ξ hE
  have : IsIntegral Q.left := iq
  have : Smooth Q.hom := sq
  have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField ℂ C.toBase hE.1.genericPoint
  have : IsClosedImmersion ν := (IsClosedImmersion.iff_isProper_and_mono ν).mpr ⟨inferInstance,mono⟩
  have : IsProper Q.hom := inferInstanceAs (IsProper (ν ≫ C.toBase))
  have : IsNoetherian Q.left := isNoetherian_of_finiteType Q.hom
  have : ConnectedSpace (ComplexPoint Q) := ComplexPoint.connectedSpace Q
  have ran : Set.range ν = E :=
    (component_fromNormalization_injective_range ℂ C.toBase (A0 C.toBase ξ.of.property) hE).2
  have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset ν σ
    (sub.trans (Set.Subset.refl E |>.trans (le_of_eq ran.symm)))
  let s := IsClosedImmersion.lift ν σ hk
  have es : s ≫ ν = σ := IsClosedImmersion.lift_fac _ _ hk
  have bs : s ≫ Q.hom = 𝟙 S := by
    change s ≫ ν ≫ C.toBase = _
    rw [← Category.assoc,es,hs]
  let g : Q ⟶ Y.over := Over.homMk (ν ≫ f) (by
    change _ = ν ≫ C.toBase
    simp only [f,Category.assoc,pullback.condition,Category.comp_id,ξ.of.obj.w]
    rfl)
  let v : ComplexPoint Q := Over.homMk s bs
  have meet : Set.range (v.left ≫ g.left) ⊆ Set.range i₀.left := by
    change Set.range (s ≫ ν ≫ f) ⊆ _
    rw [← Category.assoc,es]
    rintro _ ⟨z,rfl⟩
    exact hit (Set.mem_range_self z)
  refine ⟨s,g,bs,es,rfl,(test Q g v meet).trans ?_⟩
  change Set.range (f ∘ ν) ⊆ _ ↔ _
  rw [Set.range_comp,ran,Set.image_subset_iff]
end HodgeAtoms
