module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.marked_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.component_images
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.normalized_range

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped MonObj Pointwise
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "U₀" => Over.mk (𝟙 S)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- A stable object preserved up to isomorphism by every complex torus
element has degree a sum of invariant parametrized rational images. -/
theorem seidelInvariantNormalizedSum {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint E.variety.over)} :
    letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    letI := E.action
    letI := E.pointsAction
    ∀ F : Stack.GenusZeroStableMap E.variety.over n β U₀,
    (∀ g : U₀ ⟶ (T₂).X,
      Nonempty ((markedMapPostcompAct (TargetPresheafAction.ofModObj T₂ E.variety.over)
        n U₀ g).obj F.toStableMap.obj ⟶ F.toStableMap.obj)) →
    β ∈ AddSubmonoid.closure {a | ∃ f : Pline ⟶ E.variety.over,
      (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
        ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x) ∧
      a = stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)} := by
  classical
  letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI := E.action
  letI := E.pointsAction
  intro F hF
  let ξ : Stack.MarkedMapObject E.variety.over.hom (𝟙 S) n := F.toStableMap.obj
  let C : Over S := Over.mk ξ.of.obj.curve.toBase
  let p : C ⟶ E.variety.over := Over.homMk
    (ξ.of.obj.map ≫ pullback.fst E.variety.over.hom (𝟙 S))
    (by rw [Category.assoc, pullback.condition, Category.comp_id, ξ.of.obj.w]; rfl)
  let pt := fun x : ComplexPoint C => x.left (IsLocalRing.closedPoint ℂ)
  haveI : IsNoetherian C.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace ξ.of.obj.curve.toBase }
  have hlift : ∀ t : Bool → ℂˣ, ∃ (e : C.left ≃ₜ C.left) (q : ComplexPoint C ≃ ComplexPoint C),
      (∀ x, pt (q x) = e (pt x)) ∧ ∀ x, Point.map p (q x) = t • Point.map p x := by
    intro t
    let Φ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} Bool)
    let g : 𝟙_ (Over S) ⟶ (T₂).X := ClosedPointAction.baseIso.inv ≫ Φ.symm (fun j => t j.down)
    obtain ⟨e,_,hz⟩ := markedMapSourceLift T₂ E.variety.over n ξ g (hF g).some
    let q : ComplexPoint C ≃ ComplexPoint C :=
      { toFun := fun x => x ≫ e.hom
        invFun := fun x => x ≫ e.inv
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    refine ⟨Scheme.homeoOfIso (asIso e.hom.left),q,fun _ => rfl,fun z => (hz z).trans ?_⟩
    have hg : (fun i : Bool => Φ (ClosedPointAction.baseIso.hom ≫ g) ⟨i⟩) = t := by
      dsimp only [g]
      rw [Iso.hom_inv_id_assoc, MulEquiv.apply_symm_apply]
    have h := E.action_points g (E.points.symm (Point.map p z))
    rw [hg, Homeomorph.apply_symm_apply] at h
    exact h.symm
  obtain ⟨V,hV,u,hfac⟩ := stableMapPoint_normalizedConstruction ℂ E.variety.over ξ
  letI := hV
  have hu := (stableMapPoint_normalizedCompute E.variety.over F V hV u hfac).2
  rw [← hu,stableMapHomologyClass_eq_sum_units]
  refine AddSubmonoid.sum_mem _ fun v _ => AddSubmonoid.subset_closure ⟨u v,?_,rfl⟩
  intro t x
  obtain ⟨Z,hZ,hr⟩ := seidelNormalizedComponentRange E.variety.over ξ u hfac v
  have he : t • Set.range (Point.map (u v)) = Set.range (Point.map (u v)) := by
    rw [hr]
    exact complexTorus_component_image_invariant pt (Point.map p) hlift hZ t
  have hm : t • Point.map (u v) x ∈ t • Set.range (Point.map (u v)) :=
    Set.smul_mem_smul_set ⟨x,rfl⟩
  rw [he] at hm
  exact hm

end HodgeAtoms
