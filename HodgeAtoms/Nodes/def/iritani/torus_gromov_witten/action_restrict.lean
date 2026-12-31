module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- Restricting a compatible algebraic and analytic rank-two torus action along the one-parameter
subgroup `s ↦ (s^a, s^b)` gives a compatible rank-one torus action. -/
theorem isLoopTorusAction_restrict (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] (action : IsLoopTorusAction V) (a b : ℤ) :
    letI : ModObj (T).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
    letI := loopCocharacterAction a b (ComplexPoint V.over)
    IsRankOneTorusAction V := by
  let _ : ModObj (T).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
  let _ := loopCocharacterAction a b (ComplexPoint V.over)
  intro g x
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint V.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint V.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let ψ : (T).X ⟶ (T₂).X := (loopTorusCocharacter a b).hom.hom
  let c : ℂˣ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := ULift.{0} (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩
  have hscalar : (letI := Mod.scalarRestriction ψ V.over; g • x) = (g ≫ ψ) • x := by
    change lift g x ≫ (ψ ▷ V.over ≫ ModObj.smul (M := (T₂).X) (X := V.over)) =
      lift (g ≫ ψ) x ≫ ModObj.smul (M := (T₂).X) (X := V.over)
    rw [← Category.assoc, lift_whiskerRight]
  have hpoint : (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ (g ≫ ψ)) ⟨i⟩) =
      loopCocharacter a b c := by
    funext i
    let m : ULift.{0} (Fin 1) →₀ ℤ := Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)
    let χ : Multiplicative (ULift.{0} Bool →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative
        (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))
    let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T).X :=
      ClosedPointAction.baseIso.hom ≫ g
    have hψ : ψ = (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool) χ).hom.hom := by
      dsimp [ψ]
      rw [loopTorusCocharacter_eq]
      rfl
    have hcomp : ClosedPointAction.baseIso.hom ≫ (g ≫ ψ) =
        (p ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m).hom.hom) ≫
          (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
            χ).hom.hom := by
      rw [hψ]; rfl
    rw [hcomp, TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap,
      TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
      TauCeti.SplitTorus.cocharEquiv_apply]
    have hbase : m.prod (fun j n =>
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p j ^ n) = c := by
      dsimp [m]
      rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
    rw [hbase]
    cases i
    · change c ^ ((a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)
          (Finsupp.single (⟨false⟩ : ULift.{0} Bool) 1)) = c ^ b
      simp
    · change c ^ ((a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)
          (Finsupp.single (⟨true⟩ : ULift.{0} Bool) 1)) = c ^ a
      simp
  rw [hscalar]
  change (loopCocharacter a b c) • x = (g ≫ ψ) • x
  rw [← hpoint]
  exact action (g ≫ ψ) x

end HodgeAtoms
