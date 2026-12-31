module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.cocharacter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (e : G₂ ≅ T₂)
    (he : ∀ (p : (S).asOver S ⟶ (G₂).X) (i : Bool),
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (p ≫ e.hom.hom.hom) ⟨i⟩ =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p ⟨finTwoEquiv.symm i⟩)
    (φ : T₂ ⟶ T₂) (ψ : (Bool → ℂˣ) →* (Bool → ℂˣ))
    (hφ : ∀ (p : (S).asOver S ⟶ (T₂).X) (i : Bool),
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (p ≫ φ.hom.hom) ⟨i⟩ =
        ψ (fun j => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p ⟨j⟩) i)

include he hφ

/-- The standard two-block coordinates carry the restricted matrix action. -/
theorem rankTwoCoordinateAction
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] (h : IsLoopTorusAction V) :
    letI := Mod.scalarRestriction (e.hom ≫ φ).hom.hom V.over
    letI := MulAction.compHom (ComplexPoint V.over) ψ
    ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (x : ComplexPoint V.over),
      (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
        ⟨finTwoEquiv.symm i⟩) • x = lift g x ≫ γ[(G₂).X, V.over] := by
  intro g x
  have hp : (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (ClosedPointAction.baseIso.hom ≫ g ≫ (e.hom ≫ φ).hom.hom) ⟨i⟩) =
      ψ (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g ⟨finTwoEquiv.symm i⟩) := by
    funext i
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hφ]
    simp only [he, SeidelVarietyHelpers.torusPt_apply]
  change ψ _ • x = lift g x ≫ ((e.hom ≫ φ).hom.hom ▷ V.over ≫ γ[(T₂).X, V.over])
  rw [← Category.assoc, lift_whiskerRight, ← hp]
  exact h (g ≫ (e.hom ≫ φ).hom.hom) x

/-- A matrix identity on complex cocharacters also holds as an equality of
the algebraic homomorphisms used for the two standard torsors. -/
theorem loopCocharacter_comp_scheme
    (i j u t : ℤ) (hc : ψ.comp (loopCocharacter i j) = loopCocharacter u t) :
    (loopTorusCocharacter i j ≫ e.inv) ≫ (e.hom ≫ φ) = loopTorusCocharacter u t := by
  have : Smooth (G₁).X.hom := Stack.splitTorus_smooth 1
  have : AlgebraicGeometry.IsReduced (G₁).X.left := isReduced_of_smooth (G₁).X.hom
  apply Grp.hom_ext
  apply Stacks.Varieties.overHom_ext_of_points
  intro g
  have ha (a b : ℤ) (k : Bool) :
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b).hom.hom) ⟨k⟩ =
      loopCocharacter a b (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) k := by
    have h := standardPairCocharacter_points e he a b g k
    rw [← he, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      Category.assoc, e.inv_hom_id, Category.comp_id] at h
    exact h
  apply (cancel_epi ClosedPointAction.baseIso.hom).mp
  apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)).injective
  funext k
  obtain ⟨k⟩ := k
  rw [Category.assoc, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp,
    Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hφ, ha]
  simp only [Category.assoc, ha]
  exact congrFun (DFunLike.congr_fun hc _) k

end HodgeAtoms
