module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry Bundle
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The continuous lift of an algebraic linearization on the topological line bundle built from
the evaluated transition functions, with its fibrewise formula imposed by pullback evaluation. -/
@[blueprint "analytic_line_linearization"]
structure AnalyticLineLinearization
    {Y : Scheme} (f : Y ⟶ S) (algebraicAction : ModObj T (Over.mk f))
    (L : InvertibleSheaf Y)
    (linearization : @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj) where
  lift :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints (Over.mk f) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)), core.Fiber y →L[ℂ] core.Fiber (t • y)
  lift_one :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints (Over.mk f) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    ∀ y (v : core.Fiber y),
      (⟨(1 : ℂˣ) • y, lift 1 y v⟩ : TotalSpace ℂ core.Fiber) = ⟨y, v⟩
  lift_mul :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints (Over.mk f) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    ∀ (s t : ℂˣ) y (v : core.Fiber y),
      (⟨(s * t) • y, lift (s * t) y v⟩ : TotalSpace ℂ core.Fiber) =
        ⟨s • t • y, lift s (t • y) (lift t y v)⟩
  lift_continuous :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let core := topologicalLineBundleOnPoints (Over.mk f) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    Continuous (fun p : ℂˣ × TotalSpace ℂ core.Fiber =>
      (⟨p.1 • p.2.1, lift p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ core.Fiber))
  lift_eq :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let Yover := Over.mk f
    let a := (ModObj.smul (M := T) (X := Yover)).left
    let q := (snd T Yover).left
    let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let core := topologicalLineBundleOnPoints Yover L.obj frames
    ∀ (t : ℂˣ) (y : ComplexPoint Yover) (v : core.Fiber y),
      let y' := t • y
      let tPoint : ComplexPoint T :=
        toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
      let z : ComplexPoint (T ⊗ Yover) := CartesianMonoidalCategory.lift tPoint y
      let i := core.indexAt y
      let j := core.indexAt y'
      let U := q ⁻¹ᵁ frames.X i ⊓ a ⁻¹ᵁ frames.X j
      let source := q.pullbackSectionsLE L.obj (frames.X i) U inf_le_left
        (Scheme.Modules.trivializationGenerator L.obj (frames.iso i))
      let target := a.pullbackSectionsLE L.obj (frames.X j) U inf_le_right
        (Scheme.Modules.trivializationGenerator L.obj (frames.iso j))
      ∃ hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U,
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (lift t y v : ℂ)) •
          z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz
            (linearization.pullbackIso.hom.app U target) =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v : ℂ)) •
          z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz source

end HodgeAtoms
