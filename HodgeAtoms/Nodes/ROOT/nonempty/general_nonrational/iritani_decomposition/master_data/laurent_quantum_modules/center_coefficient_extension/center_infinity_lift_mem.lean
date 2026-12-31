module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.«def».proper_numerical_curve_pushforward
open SourceMapInjective

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

set_option cleanup.letToHave false in
/-- For an effective numerical class `c` on the center `Z`, the lattice point
`(ι_*c, 0, 0, 0)` lies in the effective curve monoid `Q_W` of the deformation. -/
@[blueprint "center_infinity_lift_mem"]
theorem centerInfinityLiftMem
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model) :
    let i : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MZ := effectiveNumericalCurveClasses Z.over.hom
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim model g
    let QW := lat.2.1.1
    ∀ c : MZ, ((numericalInclusionPushforward i hi c).1, 0) ∈ QW := by
  intro i hi MZ lat QW c_eff
  let XP1 : Over S := X.over ⊗ Pline
  let hpr1 : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  letI hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  letI hphiHat : IsProper C[X.over,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let W : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  letI hW : IsProper W.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ W :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ XP1.hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  letI hiX : IsProper infW.left := by
    let : IsProper (infW.left ≫ W.hom) := by
      rw [show infW.left ≫ W.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left W.hom
  let δ := properNumericalCurvePushforward infW.left
    (Over.w infW) (numericalInclusionPushforward i hi c_eff).1
  have hδ : δ ∈ effectiveNumericalCurveClasses W.hom :=
    properPushforward_mem_effective infW.left
      (Over.w infW) (by
        change (numericalInclusionPushforward i hi c_eff).1 ∈
          effectiveNumericalCurveClasses X.over.hom
        exact (numericalInclusionPushforward i hi c_eff).2)
  have hcoord : lat.1.2.1 δ = ((numericalInclusionPushforward i hi c_eff).1, 0) :=
    (kirwanFixedComponentCoordinates X.over I r hr hcodim model g).1
      (numericalInclusionPushforward i hi c_eff).1
  rw [← hcoord]
  change lat.1.2.1 δ ∈ QW
  simp only [QW, lat, equivariantCurveLattice, actualEffectiveMonoidAndCones]
  exact AddSubmonoid.mem_map.mpr ⟨δ, hδ, rfl⟩

end HodgeAtoms
