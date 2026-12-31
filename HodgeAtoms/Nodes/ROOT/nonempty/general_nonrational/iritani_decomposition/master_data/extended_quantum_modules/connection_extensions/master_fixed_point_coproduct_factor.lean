module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Groupoids.More.OverCoproduct
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricPointEtaleLift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Every complex point of the master blowup that factors through the disjoint
union of the three fixed components (via `fac` with `fac ≫ desc = w`) is the image
of a complex point of one component. -/
@[blueprint "master_fixed_point_coproduct_factor"]
theorem masterFixedPointCoproductFactor
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (w : ComplexPoint W[X,I])
    (fac : 𝟙_ (Over Base) ⟶ ((X ⨿ Bl[X,I]) ⨿ Z[X,I]))
    (hfac : fac ≫ coprod.desc (coprod.desc g.infinityComponent g.special)
      g.centerComponent = w) :
    (∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x = w) ∨
    (∃ x : ComplexPoint Bl[X,I], Point.continuousMap g.special x = w) ∨
    (∃ z : ComplexPoint Z[X,I], Point.continuousMap g.centerComponent z = w) := by
  -- Transport `fac` along the Over-coproduct iso to `sigmaOver [X, Bl, Z]`.
  let U : Fin 3 → Over Base := ![X, Bl[X,I], Z[X,I]]
  let T : Over Base := (X ⨿ Bl[X,I]) ⨿ Z[X,I]
  -- Inclusions of the three summands into the nested binary coproduct, typed as `U i ⟶ T`.
  let ιs : (i : Fin 3) → U i ⟶ T :=
    Fin.cons (show U 0 ⟶ T from
        (coprod.inl ≫ coprod.inl : X ⟶ T))
      (Fin.cons (show U 1 ⟶ T from
          (coprod.inr ≫ coprod.inl : Bl[X,I] ⟶ T))
        (Fin.cons (show U 2 ⟶ T from
            (coprod.inr : Z[X,I] ⟶ T))
          (fun j => (Nat.not_lt_zero j.val j.isLt).elim)))
  let heinv : Stacks.AlgebraicGeometry.sigmaOver U ⟶ T := Stacks.AlgebraicGeometry.sigmaOverDesc ιs
  let hehom : T ⟶ Stacks.AlgebraicGeometry.sigmaOver U :=
    coprod.desc
      (coprod.desc
        (show X ⟶ Stacks.AlgebraicGeometry.sigmaOver U from Stacks.AlgebraicGeometry.sigmaOverι U 0)
        (show Bl[X,I] ⟶ Stacks.AlgebraicGeometry.sigmaOver U from Stacks.AlgebraicGeometry.sigmaOverι U 1))
      (show Z[X,I] ⟶ Stacks.AlgebraicGeometry.sigmaOver U from Stacks.AlgebraicGeometry.sigmaOverι U 2)
  have hι0 : Stacks.AlgebraicGeometry.sigmaOverι U 0 ≫ heinv = ιs 0 :=
    Stacks.AlgebraicGeometry.sigmaOverι_desc ιs 0
  have hι1 : Stacks.AlgebraicGeometry.sigmaOverι U 1 ≫ heinv = ιs 1 :=
    Stacks.AlgebraicGeometry.sigmaOverι_desc ιs 1
  have hι2 : Stacks.AlgebraicGeometry.sigmaOverι U 2 ≫ heinv = ιs 2 :=
    Stacks.AlgebraicGeometry.sigmaOverι_desc ιs 2
  have hinl_inl_hehom :
      (coprod.inl ≫ coprod.inl : X ⟶ T) ≫ hehom =
        show X ⟶ _ from Stacks.AlgebraicGeometry.sigmaOverι U 0 := by
    rw [Category.assoc, coprod.inl_desc, coprod.inl_desc]
  have hinr_inl_hehom :
      (coprod.inr ≫ coprod.inl : Bl[X,I] ⟶ T) ≫ hehom =
        show Bl[X,I] ⟶ _ from Stacks.AlgebraicGeometry.sigmaOverι U 1 := by
    rw [Category.assoc, coprod.inl_desc, coprod.inr_desc]
  have hinr_hehom :
      (coprod.inr : Z[X,I] ⟶ T) ≫ hehom =
        show Z[X,I] ⟶ _ from Stacks.AlgebraicGeometry.sigmaOverι U 2 := by
    rw [coprod.inr_desc]
  have h1 : hehom ≫ heinv = 𝟙 T := by
    apply coprod.hom_ext
    · apply coprod.hom_ext
      · -- X leg
        change ((coprod.inl ≫ coprod.inl : X ⟶ T) ≫ hehom) ≫ heinv =
          (coprod.inl ≫ coprod.inl : X ⟶ T)
        rw [hinl_inl_hehom]
        exact hι0
      · -- Bl leg
        change ((coprod.inr ≫ coprod.inl : Bl[X,I] ⟶ T) ≫ hehom) ≫ heinv =
          (coprod.inr ≫ coprod.inl : Bl[X,I] ⟶ T)
        rw [hinr_inl_hehom]
        exact hι1
    · -- Z leg
      change ((coprod.inr : Z[X,I] ⟶ T) ≫ hehom) ≫ heinv =
        (coprod.inr : Z[X,I] ⟶ T)
      rw [hinr_hehom]
      exact hι2
  set facS : 𝟙_ (Over Base) ⟶ Stacks.AlgebraicGeometry.sigmaOver U := fac ≫ hehom with hfacSdef
  have hfacSinv : facS ≫ heinv = fac := by
    rw [hfacSdef, Category.assoc, h1, Category.comp_id]
  -- Component morphisms after transport through `heinv`.
  have hkey0 : Stacks.AlgebraicGeometry.sigmaOverι U 0 ≫ heinv ≫
      coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.infinityComponent := by
    rw [← Category.assoc, hι0]
    change (coprod.inl ≫ coprod.inl : X ⟶ T) ≫
        coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.infinityComponent
    rw [Category.assoc, coprod.inl_desc, coprod.inl_desc]
  have hkey1 : Stacks.AlgebraicGeometry.sigmaOverι U 1 ≫ heinv ≫
      coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.special := by
    rw [← Category.assoc, hι1]
    change (coprod.inr ≫ coprod.inl : Bl[X,I] ⟶ T) ≫
        coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.special
    rw [Category.assoc, coprod.inl_desc, coprod.inr_desc]
  have hkey2 : Stacks.AlgebraicGeometry.sigmaOverι U 2 ≫ heinv ≫
      coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.centerComponent := by
    rw [← Category.assoc, hι2]
    change (coprod.inr : Z[X,I] ⟶ T) ≫
        coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      g.centerComponent
    rw [coprod.inr_desc]
  -- Factor Spec C through one Sigma summand.
  obtain ⟨i, t, ht⟩ := Stacks.AlgebraicGeometry.factor_through_coproduct_of_field
    (fun i => (U i).left) ℂ
    (show (𝟙_ (Over Base)).left ⟶ ∐ (fun i => (U i).left) from facS.left)
  obtain (rfl | rfl | rfl) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  · -- Index 0: infinity component X.
    have ht0 : t ≫ (U 0).hom = 𝟙 Base := by
      have e1 : (U 0).hom = Sigma.ι (fun i => (U i).left) 0 ≫
          Sigma.desc (fun i => (U i).hom) := by
        rw [Sigma.ι_comp_desc]
      rw [e1, ← Category.assoc, ht, ← Stacks.AlgebraicGeometry.sigmaOver_hom]
      exact Over.w facS
    set z : ComplexPoint (U 0) := Over.homMk t ht0 with hzdef
    have hzι : z ≫ Stacks.AlgebraicGeometry.sigmaOverι U 0 = facS := by
      apply Over.OverMorphism.ext
      simp only [hzdef, Over.homMk_left, Over.comp_left, Stacks.AlgebraicGeometry.sigmaOverι_left]
      exact ht
    refine Or.inl ⟨show ComplexPoint X from z, ?_⟩
    show z ≫ g.infinityComponent = w
    calc z ≫ g.infinityComponent
        = z ≫ (Stacks.AlgebraicGeometry.sigmaOverι U 0 ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent) := by
          rw [hkey0]
      _ = facS ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hzι]
      _ = fac ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hfacSinv]
      _ = w := hfac
  · -- Index 1: special component Bl.
    have ht0 : t ≫ (U 1).hom = 𝟙 Base := by
      have e1 : (U 1).hom = Sigma.ι (fun i => (U i).left) 1 ≫
          Sigma.desc (fun i => (U i).hom) := by
        rw [Sigma.ι_comp_desc]
      rw [e1, ← Category.assoc, ht, ← Stacks.AlgebraicGeometry.sigmaOver_hom]
      exact Over.w facS
    set z : ComplexPoint (U 1) := Over.homMk t ht0 with hzdef
    have hzι : z ≫ Stacks.AlgebraicGeometry.sigmaOverι U 1 = facS := by
      apply Over.OverMorphism.ext
      simp only [hzdef, Over.homMk_left, Over.comp_left, Stacks.AlgebraicGeometry.sigmaOverι_left]
      exact ht
    refine Or.inr (Or.inl ⟨show ComplexPoint Bl[X,I] from z, ?_⟩)
    show z ≫ g.special = w
    calc z ≫ g.special
        = z ≫ (Stacks.AlgebraicGeometry.sigmaOverι U 1 ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent) := by
          rw [hkey1]
      _ = facS ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hzι]
      _ = fac ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hfacSinv]
      _ = w := hfac
  · -- Index 2: centre component Z.
    have ht0 : t ≫ (U 2).hom = 𝟙 Base := by
      have e1 : (U 2).hom = Sigma.ι (fun i => (U i).left) 2 ≫
          Sigma.desc (fun i => (U i).hom) := by
        rw [Sigma.ι_comp_desc]
      rw [e1, ← Category.assoc, ht, ← Stacks.AlgebraicGeometry.sigmaOver_hom]
      exact Over.w facS
    set z : ComplexPoint (U 2) := Over.homMk t ht0 with hzdef
    have hzι : z ≫ Stacks.AlgebraicGeometry.sigmaOverι U 2 = facS := by
      apply Over.OverMorphism.ext
      simp only [hzdef, Over.homMk_left, Over.comp_left, Stacks.AlgebraicGeometry.sigmaOverι_left]
      exact ht
    refine Or.inr (Or.inr ⟨show ComplexPoint Z[X,I] from z, ?_⟩)
    show z ≫ g.centerComponent = w
    calc z ≫ g.centerComponent
        = z ≫ (Stacks.AlgebraicGeometry.sigmaOverι U 2 ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent) := by
          rw [hkey2]
      _ = facS ≫ heinv ≫
            coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hzι]
      _ = fac ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent := by
          rw [← Category.assoc, hfacSinv]
      _ = w := hfac

end HodgeAtoms
