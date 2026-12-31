module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod
import TauCeti.AlgebraicGeometry.Stack.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedCP4Chart

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Bl[" Y "," C "]" => Over.mk ((C).blowUpπ ≫ (Y).hom)
local notation "φ[" Y "," C "]" => (Over.homMk (C).blowUpπ rfl : Bl[Y,C] ⟶ Y)

/-- For any group scheme acting on a scheme over a base scheme, any invariant closed
subscheme, and any action on its blowup making the blowdown equivariant, the exceptional
divisor is invariant and inherits an action making its inclusion equivariant. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.exceptional_invariance"]
theorem degenerationExceptionalInvariance
    {B : Scheme} (Y : Over B) (C : Y.left.IdealSheafData)
    (G : Grp (Over B)) (yAct : ModObj G.X Y)
    (hC : letI := yAct
      C.comap (ModObj.smul (M := G.X) (X := Y)).left =
        C.comap (snd G.X Y).left) :
    ∀ (act : ModObj G.X (Bl[Y,C])),
      (letI := act
       letI := yAct
       IsModHom G.X (φ[Y,C])) →
      (letI := act
       C.exceptionalDivisor.comap (ModObj.smul (M := G.X) (X := Bl[Y,C])).left =
        C.exceptionalDivisor.comap (snd G.X (Bl[Y,C])).left) ∧
      ∃ exAct : ModObj G.X (Over.mk (C.exceptionalDivisor.subschemeι ≫ (Bl[Y,C]).hom)),
        letI := exAct
        letI := act
        IsModHom G.X (Over.homMk (U := Over.mk (C.exceptionalDivisor.subschemeι ≫
          (Bl[Y,C]).hom)) (V := Bl[Y,C]) C.exceptionalDivisor.subschemeι rfl) := by
  intro act hφ
  -- Equivariance: smul on the blowup, then φ, is (𝟙 ⊗ φ) then smul on Y.
  have hEqφ : ModObj.smul (M := G.X) (X := Bl[Y, C]) ≫ φ[Y, C] =
      (G.X ◁ φ[Y, C]) ≫ ModObj.smul (M := G.X) (X := Y) := by
    simpa only [CategoryTheory.MonoidalCategory.selfLeftAction_actionHomRight] using hφ.smul_hom
  -- Second projection is natural in the scheme being acted on.
  have hSnd : (G.X ◁ φ[Y, C]) ≫ snd G.X Y =
      snd G.X (Bl[Y, C]) ≫ φ[Y, C] :=
    whiskerLeft_snd G.X (φ[Y, C])
  have hπ : (φ[Y, C]).left = C.blowUpπ := Over.homMk_left _ _
  -- The exceptional ideal is C pulled back along φ. Invariance of C, pulled back
  -- along 𝟙 ⊗ φ, is invariance of that ideal.
  have hInv : C.exceptionalDivisor.comap (ModObj.smul (M := G.X) (X := Bl[Y, C])).left =
      C.exceptionalDivisor.comap (snd G.X (Bl[Y, C])).left := by
    calc
      C.exceptionalDivisor.comap (ModObj.smul (M := G.X) (X := Bl[Y, C])).left
          = (C.comap C.blowUpπ).comap (ModObj.smul (M := G.X) (X := Bl[Y, C])).left := by
            rw [show C.exceptionalDivisor = C.comap C.blowUpπ from
              Hironaka.Resolution.exceptionalDivisor_eq_comap (Z := C)]
      _ = C.comap ((ModObj.smul (M := G.X) (X := Bl[Y, C])).left ≫ C.blowUpπ) := by
            rw [← Scheme.IdealSheafData.comap_comp]
      _ = C.comap ((ModObj.smul (M := G.X) (X := Bl[Y, C])).left ≫ (φ[Y, C]).left) := by
            rw [hπ]
      _ = C.comap (ModObj.smul (M := G.X) (X := Bl[Y, C]) ≫ φ[Y, C]).left := by
            rw [Over.comp_left]
      _ = C.comap ((G.X ◁ φ[Y, C]) ≫ ModObj.smul (M := G.X) (X := Y)).left := by
            rw [hEqφ]
      _ = C.comap ((G.X ◁ φ[Y, C]).left ≫ (ModObj.smul (M := G.X) (X := Y)).left) := by
            rw [Over.comp_left]
      _ = (C.comap (ModObj.smul (M := G.X) (X := Y)).left).comap (G.X ◁ φ[Y, C]).left := by
            rw [Scheme.IdealSheafData.comap_comp]
      _ = (C.comap (snd G.X Y).left).comap (G.X ◁ φ[Y, C]).left := by
            rw [hC]
      _ = C.comap ((G.X ◁ φ[Y, C]).left ≫ (snd G.X Y).left) := by
            rw [← Scheme.IdealSheafData.comap_comp]
      _ = C.comap ((G.X ◁ φ[Y, C]) ≫ snd G.X Y).left := by
            rw [Over.comp_left]
      _ = C.comap (snd G.X (Bl[Y, C]) ≫ φ[Y, C]).left := by
            rw [hSnd]
      _ = C.comap ((snd G.X (Bl[Y, C])).left ≫ (φ[Y, C]).left) := by
            rw [Over.comp_left]
      _ = (C.comap (φ[Y, C]).left).comap (snd G.X (Bl[Y, C])).left := by
            rw [Scheme.IdealSheafData.comap_comp]
      _ = (C.comap C.blowUpπ).comap (snd G.X (Bl[Y, C])).left := by
            rw [hπ]
      _ = C.exceptionalDivisor.comap (snd G.X (Bl[Y, C])).left := by
            rw [show C.exceptionalDivisor = C.comap C.blowUpπ from
              Hironaka.Resolution.exceptionalDivisor_eq_comap (Z := C)]
  refine ⟨hInv, ?_⟩
  let Eover : Over B := Over.mk (C.exceptionalDivisor.subschemeι ≫ (Bl[Y, C]).hom)
  have wι : C.exceptionalDivisor.subschemeι ≫ (Bl[Y, C]).hom = Eover.hom :=
    (rfl : C.exceptionalDivisor.subschemeι ≫ (Bl[Y, C]).hom = Eover.hom)
  let incl := Over.homMk (U := Eover) (V := Bl[Y, C]) C.exceptionalDivisor.subschemeι wι
  let restr := (G.X ◁ incl) ≫ ModObj.smul (M := G.X) (X := Bl[Y, C])
  have hbot : C.exceptionalDivisor.comap restr.left = ⊥ := by
    rw [show restr.left = (G.X ◁ incl).left ≫ (ModObj.smul (M := G.X) (X := Bl[Y, C])).left from
      Over.comp_left _ _]
    rw [Scheme.IdealSheafData.comap_comp, hInv, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, whiskerLeft_snd G.X incl, Over.comp_left, Scheme.IdealSheafData.comap_comp]
    have hι : C.exceptionalDivisor.comap incl.left = ⊥ :=
      (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot _ _).mp <| by
        dsimp only [incl]
        have hleft : (Over.homMk (U := Eover) (V := Bl[Y, C])
            C.exceptionalDivisor.subschemeι wι).left = C.exceptionalDivisor.subschemeι :=
          Over.homMk_left (U := Eover) (V := Bl[Y, C]) C.exceptionalDivisor.subschemeι wι
        rw [hleft, Scheme.IdealSheafData.ker_subschemeι]
    rw [hι, Scheme.IdealSheafData.comap_bot]
  have hker : C.exceptionalDivisor.subschemeι.ker ≤ restr.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot _ restr.left).mpr hbot
  let liftS : (G.X ⊗ Eover).left ⟶ Eover.left :=
    IsClosedImmersion.lift C.exceptionalDivisor.subschemeι restr.left hker
  have hlift : liftS ≫ C.exceptionalDivisor.subschemeι = restr.left :=
    IsClosedImmersion.lift_fac _ _ hker
  have wv : liftS ≫ Eover.hom = (G.X ⊗ Eover).hom := by
    rw [← wι, ← Category.assoc, hlift]
    exact Over.w restr
  let v : G.X ⊗ Eover ⟶ Eover := Over.homMk liftS wv
  have hv : v ≫ incl =
      CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X incl ≫
        ModObj.smul (M := G.X) (X := Bl[Y, C]) := by
    rw [CategoryTheory.MonoidalCategory.selfLeftAction_actionHomRight]
    apply Over.OverMorphism.ext
    dsimp only [v, incl]
    rw [Over.comp_left, Over.comp_left, ← Over.comp_left]
    exact hlift
  haveI : Mono C.exceptionalDivisor.subschemeι :=
    AlgebraicGeometry.IsPreimmersion.instMonoScheme _
  haveI : Mono incl := by
    simpa [incl] using
      (Over.mono_homMk (U := Eover) (V := Bl[Y, C])
        (f := C.exceptionalDivisor.subschemeι) wι)
  let exAct : ModObj G.X Eover :=
    TauCeti.CategoryTheory.ModObj.ofMono (M := G.X) (X := Bl[Y, C]) (X' := Eover) incl v hv
  refine ⟨exAct, ?_⟩
  have hhom : letI := exAct
      IsModHom G.X incl := by
    letI := exAct
    exact TauCeti.CategoryTheory.ModObj.isModHom_ofMono (M := G.X) (X := Bl[Y, C])
      (X' := Eover) incl v hv
  simpa [incl] using hhom

end HodgeAtoms
