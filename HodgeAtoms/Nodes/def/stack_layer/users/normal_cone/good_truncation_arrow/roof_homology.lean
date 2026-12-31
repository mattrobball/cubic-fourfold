module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Homology in degree one along a roof of two-term complexes

A roof of maps of arrows which represents a map to the truncation of an object of the derived
category in degrees zero and one computes the effect of the map on homology in degree one.
-/

public section

set_option autoImplicit false

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The class of the target of an arrow in the homology in degree one of its two-term complex is
natural in the arrow. -/
theorem doubleInclusion_class_map {d d' : Arrow A} (l : d ⟶ d') :
    derivedCycleClass ((cochainDoubleFunctor A 0).obj d) (doubleInclusion d)
        (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor A 1).map
          (DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map l)) =
      l.right ≫ derivedCycleClass ((cochainDoubleFunctor A 0).obj d') (doubleInclusion d')
        (doubleInclusion_d d') := by
  rw [comp_derivedCycleClass]
  exact derivedCycleClass_map _ _ _ _ (doubleInclusion_map l)

/-- Let `t` be an arrow identified with the good truncation of a complex `K` which represents `X`,
let `l : r ⟶ d` and `m : r ⟶ t` be maps of arrows, and let `θ` be a map from the two-term complex
of `d` to `X` in the derived category. If the truncation of `θ` composed with the map of `l` is the
map of `m` composed with the comparison of `t` with the truncation of `X`, then on homology in
degree one `θ` takes the image of the target of `r` under `l` to the class of its image in `K` under
`m`. -/
theorem roof_homology_class {K : CochainComplex A ℤ} {X : DerivedCategory.{w} A}
    {rep : DerivedCategory.Q.obj K ≅ X} {r d t : Arrow A} (l : r ⟶ d) (m : r ⟶ t)
    {e : t ≅ (goodTruncationArrow A).obj K}
    {iso : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj t) ≅
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj X}
    (h : isGoodTruncationComparison K X rep t e iso)
    (δ : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d) ⟶
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d)))
    (hδ : δ ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
        ((DerivedCategory.TStructure.t.truncGE 0).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d))) =
      (DerivedCategory.TStructure.t.truncGEπ 0).app
        (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d)))
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d) ⟶ X)
    (hθ : DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map l) ≫ δ ≫
        (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).map θ =
      DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map m) ≫ iso.hom) :
    l.right ≫ derivedCycleClass ((cochainDoubleFunctor A 0).obj d) (doubleInclusion d)
        (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor A 1).map θ =
      m.right ≫ derivedCycleClass K (e.hom.right ≫ kernel.ι (K.d 1 2))
        (truncation_inclusion_d K e) ≫ (DerivedCategory.homologyFunctor A 1).map rep.hom := by
  have hπ : IsIso ((DerivedCategory.homologyFunctor A 1).map
      ((DerivedCategory.TStructure.t.truncGEπ 0).app X)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app X (by decide)
  have h₁ : DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map l) ≫ θ ≫
        (DerivedCategory.TStructure.t.truncGEπ 0).app X =
      DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map m) ≫ iso.hom ≫
        (DerivedCategory.TStructure.t.truncLEι 1).app
          ((DerivedCategory.TStructure.t.truncGE 0).obj X) := by
    have n₁ : θ ≫ (DerivedCategory.TStructure.t.truncGEπ 0).app X =
        (DerivedCategory.TStructure.t.truncGEπ 0).app _ ≫
          (DerivedCategory.TStructure.t.truncGE 0).map θ :=
      (DerivedCategory.TStructure.t.truncGEπ 0).naturality θ
    have n₂ : (DerivedCategory.TStructure.t.truncLE 1).map
          ((DerivedCategory.TStructure.t.truncGE 0).map θ) ≫
        (DerivedCategory.TStructure.t.truncLEι 1).app
          ((DerivedCategory.TStructure.t.truncGE 0).obj X) =
        (DerivedCategory.TStructure.t.truncLEι 1).app _ ≫
          (DerivedCategory.TStructure.t.truncGE 0).map θ :=
      (DerivedCategory.TStructure.t.truncLEι 1).naturality _
    have hθ' := congrArg (· ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
      ((DerivedCategory.TStructure.t.truncGE 0).obj X)) hθ
    simp only [Category.assoc] at hθ'
    refine Eq.trans ?_ hθ'
    rw [n₁, ← hδ, Category.assoc]
    exact congrArg (fun q => DerivedCategory.Q.map ((cochainDoubleFunctor A 0).map l) ≫ δ ≫ q)
      n₂.symm
  apply (cancel_mono ((DerivedCategory.homologyFunctor A 1).map
    ((DerivedCategory.TStructure.t.truncGEπ 0).app X))).1
  have h₂ := isGoodTruncationComparison_class h
  have h₃ := congrArg (fun q => derivedCycleClass ((cochainDoubleFunctor A 0).obj r)
    (doubleInclusion r) (doubleInclusion_d r) ≫ (DerivedCategory.homologyFunctor A 1).map q) h₁
  simp only [Functor.map_comp, ← Category.assoc, doubleInclusion_class_map] at h₃
  simp only [Functor.map_comp, ← Category.assoc] at h₂ ⊢
  rw [h₃]
  simp only [Category.assoc] at h₂ ⊢
  rw [h₂]

end HodgeAtoms.Stack
