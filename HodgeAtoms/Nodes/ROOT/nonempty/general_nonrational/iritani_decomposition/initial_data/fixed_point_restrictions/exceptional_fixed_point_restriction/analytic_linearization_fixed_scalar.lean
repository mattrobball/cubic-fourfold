module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry Bundle
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- At a fixed point, a scalar identity for the algebraic linearization, pulled
back along `(t, y)`, converts to the inverse scalar identity for the analytic
lift: `c` times the transported lift is the identity. -/
@[blueprint "analytic_linearization_fixed_scalar"]
theorem analyticLinearization_fixed_scalar
    {Y : Scheme} (f : Y ⟶ S) (algebraicAction : ModObj T (Over.mk f))
    (L : InvertibleSheaf Y)
    (linearization : @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (H : AnalyticLineLinearization f algebraicAction L linearization) :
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
    ∀ (t : ℂˣ) (y : ComplexPoint Yover) (hfix : t • y = y) (c : ℂ),
      (let y' := t • y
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
       ∀ hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ U,
         z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz
             (linearization.pullbackIso.hom.app U target) =
           ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) •
             z.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) U ⊤ hz source) →
      ∀ (w : core.Fiber y),
        c • (cast (congrArg core.Fiber hfix) (H.lift t y w)) = w := by
  intro Yover a q frames core t y hfix c hsec w
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  obtain ⟨hz, hlift⟩ := H.lift_eq t y w
  let tPoint : ComplexPoint T :=
    toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let zz : ComplexPoint (T ⊗ Yover) := CartesianMonoidalCategory.lift tPoint y
  let ii := core.indexAt y
  let jj := core.indexAt (t • y)
  let UU := q ⁻¹ᵁ frames.X ii ⊓ a ⁻¹ᵁ frames.X jj
  let src := q.pullbackSectionsLE L.obj (frames.X ii) UU inf_le_left
    (Scheme.Modules.trivializationGenerator L.obj (frames.iso ii))
  have hloc1 : ((Scheme.Modules.pullback q).obj L.obj).nonvanishingLocus src = UU := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact inf_eq_left.mpr inf_le_left
  have hloc2 : ((Scheme.Modules.pullback zz.left).obj
        ((Scheme.Modules.pullback q).obj L.obj)).nonvanishingLocus
        (zz.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) UU ⊤ hz src) = ⊤ := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hloc1]
    exact inf_eq_left.mpr hz
  have hinj := Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (M := (Scheme.Modules.pullback zz.left).obj ((Scheme.Modules.pullback q).obj L.obj))
    (U := (⊤ : (S).Opens))
    (s := zz.left.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L.obj) UU ⊤ hz src)
    (by rw [hloc2])
  rw [hsec hz] at hlift
  rw [smul_smul] at hlift
  have hscalar := hinj hlift
  have key : ∀ a b d : ℂ,
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a *
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) b =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) d → a * b = d := by
    intro a b d h
    have h2 := congrArg (fun r : Γ(S, ⊤) =>
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom) r) h
    simpa using h2
  have hcoeff : (show ℂ from H.lift t y w) * c = (show ℂ from w) :=
    key _ c _ hscalar
  have hcast : ∀ {a b : ComplexPoint Yover} (h : a = b) (x : core.Fiber a),
      ((cast (congrArg core.Fiber h) x : core.Fiber b) : ℂ) = (x : ℂ) := by
    intro a b h x
    cases h
    rfl
  show c • ((cast (congrArg core.Fiber hfix) (H.lift t y w) : core.Fiber y) : ℂ) = (w : ℂ)
  rw [hcast hfix]
  show c * (show ℂ from H.lift t y w) = (show ℂ from w)
  rw [mul_comm]
  exact hcoeff

end HodgeAtoms
