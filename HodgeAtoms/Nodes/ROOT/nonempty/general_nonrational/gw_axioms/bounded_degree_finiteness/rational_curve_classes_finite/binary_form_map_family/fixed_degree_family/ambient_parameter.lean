module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.ambient_parameter.projective_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.ambient_parameter.degree_linear_system
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.ambient_parameter.coefficient_sections
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine coefficients of a basepoint-free tuple of binary forms give a family of
maps to projective space covering all maps of the specified pullback degree. -/
@[blueprint "binary_form_ambient_parameter"]
theorem binaryFormAmbientParameter (n d : ℕ) :
    let S := Spec (.of ℂ)
    let P := standardProjectiveO1 n
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : (ℙ(Fin 2; S)).Over S := ⟨p⟩
    let R := MvPolynomial (Fin (n + 1) × Fin (d + 1)) ℂ
    let a : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    ∃ (U : (Spec (.of R)).Opens) (_ : LocallyOfFiniteType (U.ι ≫ a))
      (_ : QuasiCompact (U.ι ≫ a)) (G : ℙ(Fin 2; U.toScheme) ⟶ P.1.left),
      G ≫ P.1.hom = ProjectiveSpace.toBase (Fin 2) U.toScheme ≫ U.ι ≫ a ∧
      ∀ g : ℙ(Fin 2; S) ⟶ P.1.left, g ≫ P.1.hom = p →
        ((InvertibleSheaf.pullback g).obj P.2).eulerDegree ℂ = (d : ℤ) →
        ∃ t : S ⟶ U.toScheme, t ≫ U.ι ≫ a = 𝟙 S ∧
          g = pullback.map (terminal.from S) (terminal.from _)
              (terminal.from U.toScheme) (terminal.from _) t (𝟙 _) (𝟙 _)
              (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ G := by
  classical
  dsimp only
  let S := Spec (.of ℂ)
  let P := standardProjectiveO1 n
  let X := ℙ(Fin 2; S)
  let p := ProjectiveSpace.toBase (Fin 2) S
  let : X.Over S := ⟨p⟩
  let R := MvPolynomial (Fin (n + 1) × Fin (d + 1)) ℂ
  let a : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  obtain ⟨L₀, b, hDegree, hSpan⟩ := binaryFormDegreeLinearSystem ℂ d
  obtain ⟨U, M, s, hs, hSpecialize⟩ := binaryFormCoefficientSections ℂ n d L₀ b
  let Y := ℙ(Fin 2; U.toScheme)
  let q := ProjectiveSpace.toBase (Fin 2) U.toScheme
  obtain ⟨G, ⟨hG, eG, hGcoords⟩, _⟩ :=
    (standardProjectiveGeneratingCoordinates n Y).2 (q ≫ U.ι ≫ a) M s hs
  have : LocallyOfFiniteType a :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  refine ⟨U, inferInstance, inferInstance, G, hG, ?_⟩
  intro g hg hd
  let L := (InvertibleSheaf.pullback g).obj P.2
  obtain ⟨eg⟩ := hDegree L hd
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let x := fun i : Fin (n + 1) ↦ Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
  choose coeff hCoeff using fun i : Fin (n + 1) ↦
    hSpan (eg.hom.app ⊤ (g.pullbackSections P.2.obj ⊤ (x i)))
  let c : Fin (n + 1) × Fin (d + 1) → ℂ := fun ij ↦ coeff ij.1 ij.2
  let v : Fin (n + 1) → Γ(L₀.obj, ⊤) := fun i ↦
    ∑ j, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop) (c (i, j)) • b j
  have hCoords (i : Fin (n + 1)) :
      eg.hom.app ⊤ (g.pullbackSections P.2.obj ⊤ (x i)) = v i :=
    (hCoeff i).trans (by simp only [Scheme.Modules.baseRingToGlobalSections_apply]; rfl)
  have hv : (⨆ i, L₀.obj.nonvanishingLocus (v i)) = ⊤ := by
    have hLocus (i : Fin (n + 1)) :
        L₀.obj.nonvanishingLocus (v i) =
          L.obj.nonvanishingLocus (g.pullbackSections P.2.obj ⊤ (x i)) := by
      rw [← hCoords i]
      exact Scheme.Modules.nonvanishingLocus_hom_app eg _
    simpa only [hLocus] using (standardProjectiveGeneratingCoordinates n X).1 g
  obtain ⟨t, _, ht, eS, hScoords⟩ := hSpecialize c hv
  let k : X ⟶ Y := pullback.map (terminal.from S) (terminal.from _)
    (terminal.from U.toScheme) (terminal.from _) t (𝟙 _) (𝟙 _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hk : k ≫ q = p ≫ t := by
    dsimp only [k, q, p, ProjectiveSpace.toBase, pullback.map]
    exact pullback.lift_fst _ _ _
  have hFiberBase : (k ≫ G) ≫ P.1.hom = p := by
    rw [Category.assoc, hG, ← Category.assoc k q, hk, Category.assoc, ht, Category.comp_id]
  let eFiber : (Scheme.Modules.pullback (k ≫ G)).obj P.2.obj ≅ L₀.obj :=
    (Scheme.Modules.pullbackComp k G).symm.app P.2.obj ≪≫
      (Scheme.Modules.pullback k).mapIso eG ≪≫ eS
  have hFiberCoords (i : Fin (n + 1)) :
      eFiber.hom.app ⊤ ((k ≫ G).pullbackSections P.2.obj ⊤ (x i)) = v i := by
    change eS.hom.app ⊤ (((Scheme.Modules.pullback k).map eG.hom).app ⊤
      (((Scheme.Modules.pullbackComp k G).inv.app P.2.obj).app ⊤
        ((k ≫ G).pullbackSections P.2.obj ⊤ (x i)))) = v i
    have hComp := Scheme.Hom.pullbackSections_comp G P.2.obj ⊤ k (x i)
    have hNatural := Scheme.Hom.pullbackSections_naturality k
      ((Scheme.Modules.pullback G).obj P.2.obj) ⊤ eG.hom
      (G.pullbackSections P.2.obj ⊤ (x i))
    refine (congrArg (fun z ↦ eS.hom.app ⊤ z) ?_).trans (hScoords i)
    exact (congrArg (fun z ↦ ((Scheme.Modules.pullback k).map eG.hom).app ⊤ z) hComp).trans
      (hNatural.trans (congrArg (fun z ↦ k.pullbackSections M.obj ⊤ z) (hGcoords i)))
  obtain ⟨_, _, hUnique⟩ := (standardProjectiveGeneratingCoordinates n X).2 p L₀ v hv
  exact ⟨t, ht, (hUnique g ⟨hg, eg, hCoords⟩).trans
    (hUnique (k ≫ G) ⟨hFiberBase, eFiber, hFiberCoords⟩).symm⟩

end HodgeAtoms
