module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_proj_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The pullback of `O(1)` from `P^5_ℂ` along a line map `lV ≫ iX` over `ℂ` has Euler degree one. -/
theorem line_pullback_standardO1_eulerDegree_eq_one
    {X : Scheme.{0}} (iX : X ⟶ (standardProjectiveO1 5).1.left)
    (a b : Fin 6 → ℂ) (k l : Fin 6)
    (hai : a k = 1) (haj : a l = 0) (hbi : b k = 0) (hbj : b l = 1)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ X)
    (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (v : Fin 2 → B)
      (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ lV ≫ iX ≫
          (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (lV ≫ iX)).obj
        (standardProjectiveO1 5).2) = 1 := by
  classical
  let P1 := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
  let R₀ := ULift.{0, 0} ℤ
  letI : Algebra R₀ ℂ :=
    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
  let 𝒜6 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let ℬ2 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
  let 𝒜2 := MvPolynomial.homogeneousSubmodule (Fin 2) R₀
  let Proj₁ := Proj 𝒜2
  let Proj₂ := Proj ℬ2
  let Proj₆ := Proj 𝒜6
  let inv2 := (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).inv
  let q : P1 ⟶ Proj₁ :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from Proj₁)
  let Lline : TauCeti.AlgebraicGeometry.InvertibleSheaf P1 :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (lV ≫ iX)).obj
      (standardProjectiveO1 5).2
  have hl_line : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫
          (lV ≫ iX ≫ (standardProjectiveComparison 5).hom) =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw := by
    intro B _ _ v hv hw
    simpa only [Category.assoc] using hl B v hv hw
  obtain ⟨ψ, hIrrel, hEq⟩ := line_over_C_eq_projMap a b k l hai haj hbi hbj
    (lV ≫ iX ≫ (standardProjectiveComparison 5).hom) hl_line
  have hbase : (lV ≫ iX ≫ (standardProjectiveComparison 5).hom) ≫
      (standardProjectiveComparison 5).inv = lV ≫ iX := by
    simp only [Category.assoc]
    rw [Iso.hom_inv_id, Category.comp_id]
  have hcomp : lV ≫ iX = inv2 ≫ Proj.map ψ hIrrel := by
    let hom2 := (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom
    have h1 : lV ≫ iX = inv2 ≫ (hom2 ≫ (lV ≫ iX)) := by
      calc
        lV ≫ iX = 𝟙 P1 ≫ (lV ≫ iX) := (Category.id_comp _).symm
        _ = (inv2 ≫ hom2) ≫ (lV ≫ iX) := by
            rw [Iso.inv_hom_id (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ)]
        _ = inv2 ≫ (hom2 ≫ (lV ≫ iX)) := by rw [Category.assoc]
    have h2 : inv2 ≫ (hom2 ≫ (lV ≫ iX)) =
        inv2 ≫ (hom2 ≫ ((lV ≫ iX ≫ (standardProjectiveComparison 5).hom) ≫
          (standardProjectiveComparison 5).inv)) :=
      congrArg (fun m => inv2 ≫ (hom2 ≫ m)) hbase.symm
    have hEq' : hom2 ≫ ((lV ≫ iX ≫ (standardProjectiveComparison 5).hom) ≫
        (standardProjectiveComparison 5).inv) = Proj.map ψ hIrrel := by
      simpa only [Category.assoc] using hEq
    have h3 : inv2 ≫ (hom2 ≫ ((lV ≫ iX ≫ (standardProjectiveComparison 5).hom) ≫
        (standardProjectiveComparison 5).inv)) = inv2 ≫ Proj.map ψ hIrrel :=
      congrArg (fun m => inv2 ≫ m) hEq'
    exact h1.trans (h2.trans h3)
  let g₀ : 𝒜2 →+*ᵍ ℬ2 := Proj.gradedMap (σ := Fin 2) R₀ ℂ
  have hIrrel₀ : HomogeneousIdeal.irrelevant ℬ2 ≤
      (HomogeneousIdeal.irrelevant 𝒜2).map g₀ :=
    Proj.irrelevant_le_map_gradedMap (Fin 2) R₀ ℂ
  have hq_eq : q = inv2 ≫ Proj.map g₀ hIrrel₀ := by
    calc
      q = 𝟙 P1 ≫ q := (Category.id_comp _).symm
      _ = (inv2 ≫ (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom) ≫ q := by
            rw [Iso.inv_hom_id (HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ)]
      _ = inv2 ≫ ((HodgeAtoms.projectiveSpaceProjIso (Fin 2) ℂ).hom ≫ q) := by
            rw [Category.assoc]
      _ = inv2 ≫ Proj.map g₀ hIrrel₀ := by
            rw [HodgeAtoms.projectiveSpaceProjIso_hom_snd (Fin 2) ℂ]
            rfl
  let tw₆ : Scheme.Modules Proj₆ :=
    Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1
  let tw₂ : Scheme.Modules Proj₂ :=
    Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1
  let tw₁ : Scheme.Modules Proj₁ :=
    Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) R₀) 1
  let e1 : Lline.obj ≅ (Scheme.Modules.pullback (lV ≫ iX)).obj tw₆ :=
    eqToIso (congrArg
      (fun M => (Scheme.Modules.pullback (lV ≫ iX)).obj M)
      (standardProjectiveO1_snd_obj 5))
  let e2 : (Scheme.Modules.pullback (lV ≫ iX)).obj tw₆ ≅
      (Scheme.Modules.pullback (inv2 ≫ Proj.map ψ hIrrel)).obj tw₆ :=
    (Scheme.Modules.pullbackCongr hcomp).app tw₆
  let e3 : (Scheme.Modules.pullback (inv2 ≫ Proj.map ψ hIrrel)).obj tw₆ ≅
      (Scheme.Modules.pullback inv2).obj
        ((Scheme.Modules.pullback (Proj.map ψ hIrrel)).obj tw₆) :=
    ((Scheme.Modules.pullbackComp inv2 (Proj.map ψ hIrrel)).app tw₆).symm
  let e4 : (Scheme.Modules.pullback inv2).obj
        ((Scheme.Modules.pullback (Proj.map ψ hIrrel)).obj tw₆) ≅
      (Scheme.Modules.pullback inv2).obj tw₂ :=
    (Scheme.Modules.pullback inv2).mapIso
      (Proj.pullbackTwistingSheafIso ψ hIrrel
        (fun k : Fin 6 => MvPolynomial.X k)
        (fun k => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ k))
        (Proj.iSup_basicOpen_X_eq_top ℂ (Fin 6)) 1)
  let eL : Lline.obj ≅ (Scheme.Modules.pullback inv2).obj tw₂ :=
    e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  let eQ1 : (Scheme.Modules.pullback q).obj tw₁ ≅
      (Scheme.Modules.pullback (inv2 ≫ Proj.map g₀ hIrrel₀)).obj tw₁ :=
    (Scheme.Modules.pullbackCongr hq_eq).app tw₁
  let eQ2 : (Scheme.Modules.pullback (inv2 ≫ Proj.map g₀ hIrrel₀)).obj tw₁ ≅
      (Scheme.Modules.pullback inv2).obj
        ((Scheme.Modules.pullback (Proj.map g₀ hIrrel₀)).obj tw₁) :=
    ((Scheme.Modules.pullbackComp inv2 (Proj.map g₀ hIrrel₀)).app tw₁).symm
  let eQ3 : (Scheme.Modules.pullback inv2).obj
        ((Scheme.Modules.pullback (Proj.map g₀ hIrrel₀)).obj tw₁) ≅
      (Scheme.Modules.pullback inv2).obj tw₂ :=
    (Scheme.Modules.pullback inv2).mapIso
      (Proj.pullbackTwistingSheafIso g₀ hIrrel₀
        (fun k : Fin 2 => MvPolynomial.X k)
        (fun k => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X R₀ k))
        (Proj.iSup_basicOpen_X_eq_top R₀ (Fin 2)) 1)
  let eQ : (Scheme.Modules.pullback q).obj tw₁ ≅
      (Scheme.Modules.pullback inv2).obj tw₂ :=
    eQ1 ≪≫ eQ2 ≪≫ eQ3
  have hL : Nonempty (Lline.obj ≅
      (Scheme.Modules.pullback q).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) R₀) 1)) :=
    ⟨eL ≪≫ eQ.symm⟩
  exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projectiveLineCanonicalO1EulerDegree Lline hL

end HodgeAtoms
