module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.connected_degree
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.semigroup_of_point

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite AlgebraicTopology.Singular
open scoped MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂
local notation "U₀" => Over.mk (𝟙 S)

/-- Determine the degree of the entire torus orbit at its identity section. -/
theorem seidelConnectedOrbitDegree (Y : SmoothProjectiveComplexVariety)
    (A : TargetPresheafAction Y.structureMap G₂) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ξ : MarkedMapObject Y.structureMap (𝟙 S) n)
    (hξ : (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U₀⟩ ξ)
    {D : Over S} (q : D ⟶ U₀) (g : (G₂).obj (op D)) :
    (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op D⟩
      ((markedMapPostcompAct A n D g).obj ((markedMapPull Y.structureMap n q).obj ξ)) := by
  let T := (T₂).X
  letI : PreconnectedSpace T.left := by
    have h : T.left = Spec (.of (MonoidAlgebra ℂ (Multiplicative (ULift.{0} Bool →₀ ℤ)))) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ _
    rw [h]
    letI := isDomain_monoidAlgebra_of_free (ULift.{0} Bool →₀ ℤ)
    infer_instance
  letI : Nonempty (U₀).left := inferInstanceAs (Nonempty S)
  let p : T ⟶ U₀ := Over.homMk T.hom (Category.comp_id _)
  let M := markedMapPostcompAct A n T (𝟙 T)
  let ζ := M.obj ((markedMapPull Y.structureMap n p).obj ξ)
  have cmp {V : Over S} (f : V ⟶ T) (a : V ⟶ U₀) :
      (markedMapPull Y.structureMap n f).obj ζ ≅
        (markedMapPostcompAct A n V f).obj ((markedMapPull Y.structureMap n a).obj ξ) := by
    have hf : f ≫ p = a := by
      apply Over.OverMorphism.ext
      have w : (f ≫ p).left ≫ 𝟙 S = a.left ≫ 𝟙 S :=
        (Over.w (f ≫ p)).trans (Over.w a).symm
      simpa using w
    have hm : (G₂).map f.op (𝟙 T) = f := Category.comp_id f
    refine (eqToIso (markedMapPostcompAct_pullback A n f (𝟙 T))).app
      ((markedMapPull Y.structureMap n p).obj ξ) ≪≫ ?_
    change (markedMapPostcompAct A n V ((G₂).map f.op (𝟙 T))).obj _ ≅ _
    rw [hm]
    exact (markedMapPostcompAct A n V f).mapIso
      (((markedMapPullComp Y.structureMap n p f).app ξ).symm ≪≫ eqToIso (by rw [hf]))
  have hζ : markedMapDescendedDegreeOpen Y.structureMap n T ζ β = ⊤ := by
    refine seidelDegreeConnectedPullback Y n β (1 : U₀ ⟶ T) (𝟙 U₀) ζ ξ hξ ?_
    exact ⟨cmp 1 (𝟙 U₀) ≪≫ (eqToIso (markedMapPostcompAct_one A n U₀)).app _⟩
  exact (homdeg_base_loci_iso Y.structureMap n D _ _ ⟨cmp g q⟩ β).symm.trans
    (((homdeg_base_loci_base_change Y n T ζ D g).1 β).1.trans (by rw [hζ]; rfl))
end HodgeAtoms
