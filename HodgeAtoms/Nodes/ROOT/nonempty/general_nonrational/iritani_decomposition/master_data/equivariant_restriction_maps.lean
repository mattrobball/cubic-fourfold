module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The two all-degree Kirwan maps and the degree-two center specialization associated to
one degeneration geometry and its hyperplane-class data. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps"]
def equivariantRestrictionMaps {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ρ_normal : Hℂ (TopCat.of (ComplexPoint (Z[X,I]))) 2)
    (r_centerCodim : ℕ) (hr : r_centerCodim ≥ 2) :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  have hfix (t : ℂˣ) (z : ComplexPoint (Z[X,I])) :
      t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
    let incl : Z[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr
    let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
    have : IsClosedImmersion components.left := g.fixed_closed
    have : Mono components := Over.mono_of_mono_left components
    have hincl : incl ≫ components = g.centerComponent := by
      simp [incl, components]
    have hfixed := (g.fixed_universal (Z[X,I]) g.centerComponent).mpr
      ⟨incl, hincl, fun f hf =>
        (cancel_mono components).mp (hf.trans hincl.symm)⟩
    change (Grp.X T ◁ g.centerComponent) ≫
        ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) (Z[X,I]) ≫ g.centerComponent at hfixed
    change lift (ClosedPointAction.pointsEquiv.symm t)
        (z ≫ g.centerComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      z ≫ g.centerComponent
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixed
  letI : MulAction ℂˣ (ComplexPoint (Z[X,I])) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  haveI : ContinuousSMul ℂˣ (ComplexPoint (Z[X,I])) := ⟨continuous_snd⟩
  ((fun k => kirwanMapX g k), (fun k => kirwanMapXTilde h k),
    kappaZ (Z[X,I]) (W[X,I]) g.centerComponent hfix ρ_normal r_centerCodim hr)

end HodgeAtoms
