module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.exceptional_diagram

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (I).blowUpπ ≫ (X).hom)

/-- On complex points, the projection of the deformation exceptional divisor is
invariant. Its centre section and the ordinary exceptional divisor are fixed. -/
theorem masterExceptionalDiagram_equivariant (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let C := masterBlowupCentre X I
    let E := D[X ⊗ Pline,C]
    let W := masterBlowup X I
    let i := masterBlowupExceptionalι X I
    let k : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    letI := g.action
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint E) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint E) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    (∀ (t : ℂˣ) (y : ComplexPoint E), Point.continuousMap i (t • y) =
      t • Point.continuousMap i y) ∧
    ∃ (e : Z[X ⊗ Pline,C] ≅ Z[X,I]) (s : Z[X,I] ⟶ E) (j : D[X,I] ⟶ E),
      let f := masterExceptionalProj (X ⊗ Pline) C ≫ e.hom
      s ≫ i = g.centerComponent ∧ j ≫ i = k ≫ g.special ∧
      s ≫ f = 𝟙 _ ∧ j ≫ f = masterExceptionalProj X I ∧
      (∀ (t : ℂˣ) (x : ComplexPoint E),
        Point.continuousMap f (t • x) = Point.continuousMap f x) ∧
      (∀ (t : ℂˣ) (x : ComplexPoint Z[X,I]),
        Point.continuousMap s x = t • Point.continuousMap s x) ∧
      (∀ (t : ℂˣ) (x : ComplexPoint D[X,I]),
        Point.continuousMap j x = t • Point.continuousMap j x) := by
  intro C E W i k
  letI actW := g.action
  letI actE := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint E) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint E) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let π := masterBlowupBlowdown X I
  let b : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  haveI : Mono b.left := inferInstanceAs (Mono I.subschemeι)
  haveI : Mono b := Over.mono_of_mono_left b
  haveI : Mono i.left := by
    dsimp only [i]
    rw [masterBlowupExceptionalι_left]
    infer_instance
  haveI : Mono i := Over.mono_of_mono_left i
  have hi (t : ℂˣ) (x : ComplexPoint E) : (t • x) ≫ i = t • (x ≫ i : ComplexPoint W) := by
    have h : actE.smul ≫ i = (Grp.X T ◁ i) ≫ actW.smul :=
      g.exceptional_equivariant.smul_hom
    change (lift (ClosedPointAction.pointsEquiv.symm t) x ≫ actE.smul) ≫ i =
      lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ i) ≫ actW.smul
    rw [Category.assoc, h, lift_whiskerLeft_assoc]
  obtain ⟨e, s, j, hf, hs, hj, hsf, hjf⟩ := masterExceptionalDiagram X I g
  refine ⟨hi, e, s, j, hs, hj, hsf, hjf, ?_, ?_, ?_⟩
  · intro t x
    change (t • x) ≫ masterExceptionalProj (X ⊗ Pline) C ≫ e.hom
      = x ≫ masterExceptionalProj (X ⊗ Pline) C ≫ e.hom
    have hf' : (masterExceptionalProj (X ⊗ Pline) C ≫ e.hom) ≫ b
        = i ≫ π ≫ fst X Pline := hf
    apply (cancel_mono b).mp
    rw [Category.assoc (t • x) (masterExceptionalProj (X ⊗ Pline) C ≫ e.hom) b,
      Category.assoc x (masterExceptionalProj (X ⊗ Pline) C ≫ e.hom) b, hf',
      ← Category.assoc (t • x) i (π ≫ fst X Pline), hi,
      ← Category.assoc x i (π ≫ fst X Pline)]
    let y : ComplexPoint W := x ≫ i
    let a := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    have hπ : actW.smul ≫ π = (Grp.X T ◁ π) ≫
        (projectiveLineScalingProductAction X a).smul := g.blowdown_equivariant.smul_hom
    change (lift (ClosedPointAction.pointsEquiv.symm t) y ≫ actW.smul) ≫ π ≫ fst X Pline =
      y ≫ π ≫ fst X Pline
    rw [Category.assoc, ← Category.assoc actW.smul, hπ, Category.assoc,
      projectiveLineScalingProductAction_smul, projectiveLineScalingProductMorphism_def,
      lift_fst, lift_whiskerLeft_assoc, lift_snd_assoc, Category.assoc]
  · intro t x
    change x ≫ s = t • (x ≫ s : ComplexPoint E)
    apply (cancel_mono i).mp
    rw [hi, Category.assoc, hs]
    exact masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp) t x
  · intro t x
    change x ≫ j = t • (x ≫ j : ComplexPoint E)
    apply (cancel_mono i).mp
    rw [hi, Category.assoc, hj, ← Category.assoc]
    exact masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp) t (x ≫ k)

end HodgeAtoms
