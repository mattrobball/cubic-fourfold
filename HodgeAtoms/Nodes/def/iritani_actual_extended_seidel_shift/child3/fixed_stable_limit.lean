module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.one_parameter_limit
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_finite_type
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite AlgebraicTopology.Singular
open scoped MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂

local notation "U₀" => Over.mk (𝟙 S)

/-- Successive coordinate specializations produce a torus-fixed isomorphism class. -/
theorem seidelFixedStableLimit (Y : SmoothProjectiveComplexVariety)
    (A : TargetPresheafAction Y.structureMap G₂) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ _ : GenusZeroStableMap Y.over n β U₀,
    ∃ F : GenusZeroStableMap Y.over n β U₀, ∀ g : U₀ ⟶ (T₂).X,
      Nonempty ((markedMapPostcompAct A n U₀ g).obj F.toStableMap.obj ⟶ F.toStableMap.obj) := by
  letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI : QuasiCompact (U₀).hom := inferInstanceAs (QuasiCompact (𝟙 S))
  intro F
  have degree (ξ : MarkedMapObject Y.structureMap (𝟙 S) n) :
      (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U₀⟩ ξ ↔
      markedMapDegreeLocus Y.scheme Y.structureMap n U₀ inferInstance ξ β = Set.univ := by
    rw [homdeg_base_finite_type Y n U₀ β, ← coe_finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n U₀ ξ β]
    exact ⟨fun h => congrArg (fun u : (U₀).left.Opens => (u : Set (U₀).left)) h,
      fun h => SetLike.coe_injective h⟩
  obtain ⟨ξ, hs, hd, hx⟩ := seidelOneParameterLimit Y A n β F.toStableMap.obj
    F.toStableMap.property ((degree _).2 F.fiber_class) ⟨false⟩
  obtain ⟨ζ, ht, he, hy⟩ := seidelOneParameterLimit Y A n β ξ hs hd ⟨true⟩
  refine ⟨⟨⟨ζ, ht⟩, (degree _).1 he⟩, ?_⟩
  intro g
  let C := seidelTorusCoordinates (𝟙 S)
  let x := C.symm (fun l => if l.down then 1 else C g l)
  let y := C.symm (fun l => if l.down then C g l else 1)
  have hxy : (g : (G₂).obj (op U₀)) = x * y := by
    apply C.injective
    unfold x y
    rw [map_mul, C.apply_symm_apply, C.apply_symm_apply]
    funext l
    cases l with
    | up l => cases l <;> simp
  obtain ⟨ex⟩ := hy x (.inr (hx x (.inl (by
    intro l h
    change C x l = 1
    unfold x
    rw [C.apply_symm_apply]
    obtain ⟨l⟩ := l
    cases l <;> first | rfl | exact (h rfl).elim))))
  obtain ⟨ey⟩ := hy y (.inl (by
    intro l h
    change C y l = 1
    unfold y
    rw [C.apply_symm_apply]
    obtain ⟨l⟩ := l
    cases l <;> first | rfl | exact (h rfl).elim))
  change Nonempty ((markedMapPostcompAct A n U₀ g).obj ζ ⟶ ζ)
  rw [hxy, markedMapPostcompAct_mul]
  exact ⟨(markedMapPostcompAct A n U₀ x).map ey.hom ≫ ex.hom⟩
end HodgeAtoms
