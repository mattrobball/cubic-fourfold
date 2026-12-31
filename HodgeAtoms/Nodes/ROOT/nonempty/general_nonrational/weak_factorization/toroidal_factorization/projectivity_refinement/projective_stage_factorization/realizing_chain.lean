module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.trivial_subdivision_realization_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.snc_boundary_of_toroidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.projective_space_example.identity_toroidal_morphism
import Hironaka.Scheme.BlowUp.Glue.Trivial
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {W₁ W₂ : Over 𝐒}
  [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
  [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]

private theorem preferredAux
    (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (hns2 : IsNonsingularToroidalEmbedding W₂ U₂)
    (hsnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ)
    (hchartH : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X),
        topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
          (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
            ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
            (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left (η.chart.eta x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r} ↔
            η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1))
    (Δ' : (ConeComplex.mk _ hK).Subdivision) (hΔ' : ∀ c, (Δ'.fan c).IsRegular) :
    ∃ (M : Over 𝐒) (hInt : IsIntegral M.left) (hProp : IsProper M.hom) (hSm : Smooth M.hom)
        (rM : M ⟶ W₂),
        letI := hInt
        letI := hProp
        letI := hSm
        IsToroidalMorphism (rM.left ⁻¹ᵁ U₂) U₂ rM ∧
          RealizesSubdivision W₂ M U₂ hK Δ' rM := by
  obtain ⟨M, hInt, hProp, rM, hnsM, htorM, hrealM, -⟩ :=
    realizationExists U₂ hns2 hsnc hK Δ' hΔ' hchartH
  haveI := hInt
  haveI := hProp
  have hSmM : Smooth M.hom := hnsM.2
  haveI := hSmM
  exact ⟨M, hInt, hProp, hSmM, rM, htorM, hrealM⟩


private theorem stepUpAux
    (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (hns2 : IsNonsingularToroidalEmbedding W₂ U₂)
    (hsnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ)
    (hchartH : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X),
        topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
          (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
            ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
            (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left (η.chart.eta x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r} ↔
            η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1))
    (Δ Δ' : (ConeComplex.mk _ hK).Subdivision)
      (hΔ : ∀ c, (Δ.fan c).IsRegular) (hΔ' : ∀ c, (Δ'.fan c).IsRegular)
      (hstar : Δ'.IsSmoothStarSubdivision Δ hΔ)
      {Vcur : Over 𝐒} [IsIntegral Vcur.left] [IsProper Vcur.hom] [Smooth Vcur.hom]
      (rcur : Vcur ⟶ W₂) (hreal : RealizesSubdivision W₂ Vcur U₂ hK Δ rcur) :
    ∃ (M : Over 𝐒) (hIntM : IsIntegral M.left) (hPropM : IsProper M.hom) (hSmM : Smooth M.hom)
        (rM : M ⟶ W₂) (φ : Vcur.left.PartialIso M.left),
        letI := hIntM
        letI := hPropM
        letI := hSmM
        φ.IsOver Vcur.hom M.hom ∧ φ.source = rcur.left ⁻¹ᵁ U₂ ∧ φ.target = rM.left ⁻¹ᵁ U₂ ∧
        IsToroidalBirationalMap (rcur.left ⁻¹ᵁ U₂) (rM.left ⁻¹ᵁ U₂) φ.toRationalMap ∧
        ((∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
            Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
            Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) ∧
        RealizesSubdivision W₂ M U₂ hK Δ' rM ∧
        IsToroidalEmbedding M (rM.left ⁻¹ᵁ U₂) ∧
        φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap := by
  -- A partial isomorphism composed with a morphism, computed on its source open.
  have ratCompHomEq : ∀ {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
      (ψ : X.PartialIso Y) (f : Y ⟶ Z) (g : X ⟶ Z),
      ψ.iso.hom ≫ ψ.target.ι ≫ f = ψ.source.ι ≫ g →
      ψ.toRationalMap.comp f.toRationalMap = g.toRationalMap := by
    intro X Y Z _ _ ψ f g h
    haveI : ψ.toRationalMap.IsDominant :=
      (ψ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    rw [Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.Hom.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨(ψ.toPartialMap.compHom f).domain, (ψ.toPartialMap.compHom f).dense_domain,
      le_rfl, by simp, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
      Scheme.PartialIso.toPartialMap_hom, Scheme.Hom.toPartialMap_hom, Scheme.homOfLE_rfl,
      Category.id_comp, Scheme.topIso_hom, Category.assoc]
    rw [← Scheme.homOfLE_ι X (le_top : ψ.source ≤ ⊤)] at h
    simp only [Category.assoc] at h
    exact h
  -- Restricting an isomorphism-on-an-open morphism to a smaller open stays an isomorphism.
  have restrictIso : ∀ {X Y : Scheme.{0}} (g : X ⟶ Y) {U W : Y.Opens}, U ≤ W →
      IsIso (g ∣_ W) → IsIso (g ∣_ U) := by
    intro X Y g U W hUW hIsoW
    haveI := hIsoW
    have himg : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
      apply le_antisymm
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hx
      · intro y hy
        exact ⟨⟨y, hUW hy⟩, hy, rfl⟩
    have e := morphismRestrictRestrict g W (W.ι ⁻¹ᵁ U)
    rw [himg] at e
    haveI : IsIso (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) := inferInstance
    have hcomp : (g ∣_ U) = e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) ≫ e.hom.right := by
      have hw : e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) = (g ∣_ U) ≫ e.inv.right := e.inv.w
      have hrr : e.inv.right ≫ e.hom.right = 𝟙 _ := by
        have h := congrArg Arrow.Hom.right (Iso.inv_hom_id e)
        rwa [Arrow.comp_right, Arrow.id_right] at h
      calc (g ∣_ U) = (g ∣_ U) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = (g ∣_ U) ≫ (e.inv.right ≫ e.hom.right) := by simp only [hrr, Arrow.mk_right]
        _ = ((g ∣_ U) ≫ e.inv.right) ≫ e.hom.right := (Category.assoc _ _ _).symm
        _ = (e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U))) ≫ e.hom.right := by rw [← hw]
        _ = e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) ≫ e.hom.right := Category.assoc _ _ _
    rw [hcomp]
    infer_instance
  -- Preimage under a composition, for schemes.
  have hprecomp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens),
      (f ≫ g) ⁻¹ᵁ U = f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    intro X Y Z f g U
    ext y
    show (f ≫ g) y ∈ U ↔ g (f y) ∈ U
    rw [Scheme.Hom.comp_apply]

  haveI : IsSeparated Vcur.hom := inferInstance
  haveI : LocallyOfFiniteType Vcur.hom := inferInstance
  haveI : QuasiCompact Vcur.hom := inferInstance
  have hstar' : ∃ (c₀ : (ConeComplex.mk _ hK).Cell)
      (τ : PointedCone ℝ ((ConeComplex.mk _ hK).rays c₀ → ℝ))
      (hτ : τ ∈ (Δ.fan c₀).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hne hpos :=
    ConeComplex.Subdivision.isSmoothStarSubdivision_exists_at hstar
  obtain ⟨c₀, τ, hτ, hne, hpos, hstarAt⟩ := hstar'
  have hbl := RealizesSubdivision.star_blowup hreal (show Smooth Vcur.hom from inferInstance)
    hΔ c₀ ⟨τ, hτ⟩ hne hpos hstarAt
  obtain ⟨hSmZ, -, hDisj, hIBl, hSBl, hLBl, hQBl, htorB, hrealB⟩ := hbl
  set S := hreal.stratum c₀ ⟨τ, hτ⟩ hpos with hSdef
  set Z : TopologicalSpace.Closeds Vcur.left := ⟨closure S, isClosed_closure⟩ with hZdef
  set I : Vcur.left.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z with hIdef
  set Bl : Over 𝐒 := Over.mk (I.blowUpπ ≫ Vcur.hom) with hBldef
  set b : Bl ⟶ Vcur := Over.homMk I.blowUpπ with hbdef
  have hSmZ' : Smooth (reducedClosedSubschemeι Z ≫ Vcur.hom) := hSmZ
  have hDisj' : Disjoint (Z : Set Vcur.left)
      ((rcur.left ⁻¹ᵁ U₂ : Vcur.left.Opens) : Set Vcur.left) := hDisj
  haveI : IsIntegral Bl.left := hIBl
  haveI : IsSeparated Bl.hom := hSBl
  haveI : LocallyOfFiniteType Bl.hom := hLBl
  haveI : QuasiCompact Bl.hom := hQBl
  have htorB' : IsToroidalMorphism (b.left ⁻¹ᵁ (rcur.left ⁻¹ᵁ U₂)) (rcur.left ⁻¹ᵁ U₂) b :=
    htorB
  have hrealB' : RealizesSubdivision W₂ Bl U₂ hK Δ' (b ≫ rcur) := hrealB
  obtain ⟨M, hIntM, hPropM, hSmM, rM, htorM, hrealM⟩ := preferredAux U₂ hK hns2 hsnc hchartH Δ' hΔ'
  haveI := hIntM
  haveI := hPropM
  haveI := hSmM
  obtain ⟨g, ⟨hgcomp, hgtor, hgiso⟩, -⟩ :=
    realizationUnique U₂ hK Δ' Δ' (b ≫ rcur) rM hrealB' hrealM
      (fun c => TauCeti.Toric.Fan.IsSubdivision.refl _)
  haveI : IsIso g := hgiso rfl
  haveI : IsIso g.left := Functor.map_isIso (Over.forget 𝐒) g
  have hinv' : (asIso g.left).inv = (asIso g).inv.left := by
    have hiso : asIso g.left = (Over.forget 𝐒).mapIso (asIso g) := by
      ext
      simp
    rw [hiso]
    simp
  set Ucur : Vcur.left.Opens := rcur.left ⁻¹ᵁ U₂ with hUcurdef
  set UM : M.left.Opens := rM.left ⁻¹ᵁ U₂ with hUMdef
  have hgl : g.left ≫ rM.left = b.left ≫ rcur.left := by
    simp only [← Over.comp_left, hgcomp]
  have hpre : b.left ⁻¹ᵁ Ucur = g.left ⁻¹ᵁ UM := by
    rw [hUcurdef, hUMdef, ← hprecomp, ← hprecomp, hgl]
  have hUcurDense : Dense (Ucur : Set Vcur.left) :=
    realizationUnique_dense_preimage U₂ hK Δ rcur hreal
  have hUMDense : Dense (UM : Set M.left) :=
    realizationUnique_dense_preimage U₂ hK Δ' rM hrealM
  have hsupp : I.support = Z := Scheme.IdealSheafData.support_vanishingIdeal Z
  haveI : IsIso (b.left ∣_ Ucur) := by
    apply restrictIso b.left _ (Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I)
    rw [hsupp]
    intro y hy
    exact Set.disjoint_left.mp hDisj'.symm hy
  haveI : IsIso (g.left ∣_ UM) := inferInstance
  set φiso : Ucur.toScheme ≅ UM.toScheme :=
    (asIso (b.left ∣_ Ucur)).symm ≪≫ Bl.left.isoOfEq hpre ≪≫ asIso (g.left ∣_ UM) with hφisodef
  set φ : Vcur.left.PartialIso M.left := ⟨Ucur, hUcurDense, UM, hUMDense, φiso⟩ with hφdef
  haveI : φ.toRationalMap.IsDominant :=
    (φ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : φ.symm.toRationalMap.IsDominant :=
    (φ.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  -- The two key morphism identities for `φiso`.
  have step1 : φiso.hom ≫ UM.ι = inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left := by
    calc φiso.hom ≫ UM.ι
        = (inv (b.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre).hom ≫ (g.left ∣_ UM)) ≫ UM.ι := rfl
      _ = inv (b.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre).hom ≫ (g.left ∣_ UM) ≫ UM.ι := by
          simp only [Category.assoc]
      _ = inv (b.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre).hom ≫
            ((g.left ⁻¹ᵁ UM).ι ≫ g.left) := by rw [morphismRestrict_ι]
      _ = inv (b.left ∣_ Ucur) ≫ ((Bl.left.isoOfEq hpre).hom ≫ (g.left ⁻¹ᵁ UM).ι) ≫
            g.left := by simp only [Category.assoc]
      _ = inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left := by
          rw [Scheme.isoOfEq_hom_ι]
  have step1' : φ.iso.hom ≫ UM.ι = inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left :=
    step1
  have hφhom : φ.iso.hom ≫ UM.ι ≫ rM.left = Ucur.ι ≫ rcur.left := by
    calc φ.iso.hom ≫ UM.ι ≫ rM.left
        = (φ.iso.hom ≫ UM.ι) ≫ rM.left := (Category.assoc _ _ _).symm
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left) ≫ rM.left := by
          rw [step1']
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ (g.left ≫ rM.left) := by
          simp only [Category.assoc]
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ (b.left ≫ rcur.left) := by
          rw [hgl]
      _ = inv (b.left ∣_ Ucur) ≫ ((b.left ⁻¹ᵁ Ucur).ι ≫ b.left) ≫ rcur.left := by
          simp only [Category.assoc]
      _ = inv (b.left ∣_ Ucur) ≫ ((b.left ∣_ Ucur) ≫ Ucur.ι) ≫ rcur.left := by
          rw [← morphismRestrict_ι]
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ∣_ Ucur)) ≫ Ucur.ι ≫ rcur.left := by
          simp only [Category.assoc]
      _ = Ucur.ι ≫ rcur.left := by rw [IsIso.inv_hom_id, Category.id_comp]
  have hφover : φ.IsOver Vcur.hom M.hom := by
    show φ.iso.hom ≫ UM.ι ≫ M.hom = Ucur.ι ≫ Vcur.hom
    calc φ.iso.hom ≫ UM.ι ≫ M.hom
        = (φ.iso.hom ≫ UM.ι) ≫ M.hom := (Category.assoc _ _ _).symm
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left) ≫ M.hom := by
          rw [step1']
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ (g.left ≫ M.hom) := by
          simp only [Category.assoc]
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ Bl.hom := by rw [Over.w g]
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ (b.left ≫ Vcur.hom) := by
          rw [← Over.w b]
      _ = inv (b.left ∣_ Ucur) ≫ ((b.left ⁻¹ᵁ Ucur).ι ≫ b.left) ≫ Vcur.hom := by
          simp only [Category.assoc]
      _ = inv (b.left ∣_ Ucur) ≫ ((b.left ∣_ Ucur) ≫ Ucur.ι) ≫ Vcur.hom := by
          rw [← morphismRestrict_ι]
      _ = (inv (b.left ∣_ Ucur) ≫ (b.left ∣_ Ucur)) ≫ Ucur.ι ≫ Vcur.hom := by
          simp only [Category.assoc]
      _ = Ucur.ι ≫ Vcur.hom := by rw [IsIso.inv_hom_id, Category.id_comp]
  have hinvStep : φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap :=
    ratCompHomEq φ rM.left rcur.left hφhom
  have hπdense : Dense ((b.left ⁻¹ᵁ Ucur : Bl.left.Opens) : Set Bl.left) := by
    have h := realizationUnique_dense_preimage U₂ hK Δ' (b ≫ rcur) hrealB'
    rwa [Over.comp_left, hprecomp] at h
  set ψBl : Bl.left.PartialIso Vcur.left :=
    ⟨b.left ⁻¹ᵁ Ucur, hπdense, Ucur, hUcurDense, asIso (b.left ∣_ Ucur)⟩ with hψBldef
  haveI : ψBl.toRationalMap.IsDominant :=
    (ψBl.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : ψBl.symm.toRationalMap.IsDominant :=
    (ψBl.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  have hb : b.left.toRationalMap = ψBl.toRationalMap := by
    have h := ratCompHomEq ψBl (𝟙 Vcur.left) b.left (by
      simp only [Category.comp_id]
      exact morphismRestrict_ι b.left Ucur)
    rw [show Scheme.Hom.toRationalMap (𝟙 Vcur.left) = Scheme.RationalMap.id Vcur.left from rfl,
      Scheme.RationalMap.comp_id] at h
    exact h.symm
  haveI : b.left.toRationalMap.IsDominant := by
    rw [hb]
    infer_instance
  have hid : ψBl.toRationalMap.comp ψBl.symm.toRationalMap =
      Scheme.RationalMap.id Bl.left := by
    rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialIso.toPartialMap_comp_symm]
    exact Scheme.PartialMap.restrict_toRationalMap _ _ _ _
  have hpm : φ.toPartialMap = ψBl.symm.toPartialMap.compHom g.left := by
    refine Scheme.PartialMap.ext _ _ rfl ?_
    exact step1.trans ((by simp only [Category.assoc] :
      inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι ≫ g.left =
        (inv (b.left ∣_ Ucur) ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫ g.left).symm.trans
      (rfl.trans (by
        simp only [Scheme.isoOfEq_hom, Scheme.homOfLE_rfl]
        exact (Category.id_comp _).symm :
        (ψBl.symm.toPartialMap.compHom g.left).hom =
          (Vcur.left.isoOfEq (rfl : φ.toPartialMap.domain = (ψBl.symm.toPartialMap.compHom g.left).domain)).hom ≫ (ψBl.symm.toPartialMap.compHom g.left).hom)))
  have hφrat : φ.toRationalMap = ψBl.symm.toRationalMap.comp g.left.toRationalMap := by
    show φ.toPartialMap.toRationalMap = ψBl.symm.toRationalMap.comp g.left.toRationalMap
    rw [hpm, Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.comp_toRationalMap]
  have hbcomp : b.left.toRationalMap.comp ψBl.symm.toRationalMap =
      Scheme.RationalMap.id Bl.left := by
    have hequiv : Scheme.PartialMap.equiv b.left.toPartialMap ψBl.toPartialMap :=
      Scheme.PartialMap.toRationalMap_eq_iff.mp hb
    haveI : IsDominant b.left.toPartialMap.hom := by
      have h1 : b.left.toPartialMap.toRationalMap.IsDominant := by
        show b.left.toRationalMap.IsDominant
        infer_instance
      exact (b.left.toPartialMap.isDominant_toRationalMap_iff).mp h1
    rw [← hid]
    simp only [Scheme.RationalMap.toRationalMap_comp]
    exact Scheme.PartialMap.toRationalMap_eq_iff.mpr
      (Scheme.PartialMap.comp_equiv_of_equiv_left hequiv _)
  have hcomp12 : b.left.toRationalMap.comp φ.toRationalMap = g.left.toRationalMap := by
    calc b.left.toRationalMap.comp φ.toRationalMap
        = b.left.toRationalMap.comp (ψBl.symm.toRationalMap.comp g.left.toRationalMap) := by
          rw [hφrat]
      _ = (b.left.toRationalMap.comp ψBl.symm.toRationalMap).comp g.left.toRationalMap :=
          (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = g.left.toRationalMap := by simp only [hbcomp, Scheme.RationalMap.id_comp]
  have htor2 : IsToroidalMorphism (b.left ⁻¹ᵁ Ucur) UM g := by
    rw [hUcurdef, hUMdef, ← hprecomp, ← Over.comp_left]
    exact hgtor
  have hφtor : IsToroidalBirationalMap Ucur UM φ.toRationalMap := by
    have hPropBl : IsProper Bl.hom := by
      rw [← Over.w g]
      infer_instance
    refine ⟨inferInstance, inferInstance, ⟨φ, hφover, rfl⟩, Bl, hIBl, hSBl, hLBl, hQBl,
      hPropBl, b.left ⁻¹ᵁ Ucur, b, g, htorB', ?_, ?_⟩
    · exact htor2
    · exact hcomp12
  have step2 : φiso.inv ≫ Ucur.ι = UM.ι ≫ inv g.left ≫ b.left := by
    have key : inv (g.left ∣_ UM) ≫ (g.left ⁻¹ᵁ UM).ι = UM.ι ≫ inv g.left := by
      apply (cancel_mono g.left).mp
      calc (inv (g.left ∣_ UM) ≫ (g.left ⁻¹ᵁ UM).ι) ≫ g.left
          = inv (g.left ∣_ UM) ≫ ((g.left ⁻¹ᵁ UM).ι ≫ g.left) := Category.assoc _ _ _
        _ = inv (g.left ∣_ UM) ≫ ((g.left ∣_ UM) ≫ UM.ι) := by
            rw [← morphismRestrict_ι]
        _ = (inv (g.left ∣_ UM) ≫ (g.left ∣_ UM)) ≫ UM.ι := (Category.assoc _ _ _).symm
        _ = UM.ι := by rw [IsIso.inv_hom_id, Category.id_comp]
        _ = (UM.ι ≫ inv g.left) ≫ g.left := by
            rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    calc φiso.inv ≫ Ucur.ι
        = (inv (g.left ∣_ UM) ≫ (Bl.left.isoOfEq hpre).inv ≫ (b.left ∣_ Ucur)) ≫ Ucur.ι :=
          rfl
      _ = inv (g.left ∣_ UM) ≫ (Bl.left.isoOfEq hpre).inv ≫
            ((b.left ⁻¹ᵁ Ucur).ι ≫ b.left) := by
          simp only [Category.assoc, morphismRestrict_ι]
      _ = inv (g.left ∣_ UM) ≫ ((Bl.left.isoOfEq hpre).inv ≫ (b.left ⁻¹ᵁ Ucur).ι) ≫
            b.left := by
          simp only [Category.assoc]
      _ = inv (g.left ∣_ UM) ≫ (g.left ⁻¹ᵁ UM).ι ≫ b.left := by
          rw [Scheme.isoOfEq_inv_ι]
      _ = (inv (g.left ∣_ UM) ≫ (g.left ⁻¹ᵁ UM).ι) ≫ b.left := by
          simp only [Category.assoc]
      _ = (UM.ι ≫ inv g.left) ≫ b.left := by rw [key]
      _ = UM.ι ≫ inv g.left ≫ b.left := Category.assoc _ _ _
  have hsymm : φ.symm.iso.hom ≫ φ.symm.target.ι ≫ 𝟙 Vcur.left =
      φ.symm.source.ι ≫ ((asIso g).inv ≫ b).left := by
    have e1 : φ.symm.iso.hom ≫ φ.symm.target.ι ≫ 𝟙 Vcur.left = φiso.inv ≫ Ucur.ι := by
      show φiso.inv ≫ Ucur.ι ≫ 𝟙 Vcur.left = φiso.inv ≫ Ucur.ι
      rw [Category.comp_id]
    rw [e1, step2, Over.comp_left, show φ.symm.source.ι = UM.ι from rfl,
      show inv g.left = (asIso g).inv.left from hinv']
    exact Eq.refl _
  have hclass : (∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
      (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
        Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
        φ.toRationalMap = b.left.toRationalMap ∧
        ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
      (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
        Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
        φ.symm.toRationalMap = b.left.toRationalMap ∧
        ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) := by
    refine Or.inr (Or.inr ⟨I, (asIso g).inv ≫ b, ?_, ?_, ?_, ?_, ?_⟩)
    · intro htop
      rw [hsupp] at htop
      obtain ⟨y, hy⟩ := hUcurDense.nonempty
      have hyZ : y ∈ (Z : Set Vcur.left) := by
        have h2 : (Z : Set Vcur.left) = Set.univ := by
          simp [htop]
        rw [h2]
        exact Set.mem_univ y
      exact Set.disjoint_left.mp hDisj' hyZ hy
    · exact hSmZ'
    · rw [hsupp]
      exact hDisj'
    · have h := ratCompHomEq φ.symm (𝟙 Vcur.left) ((asIso g).inv ≫ b).left hsymm
      rwa [show Scheme.Hom.toRationalMap (𝟙 Vcur.left) = Scheme.RationalMap.id Vcur.left from rfl,
        Scheme.RationalMap.comp_id] at h
    · refine ⟨(asIso g.left).symm ≪≫ Iso.refl _, ?_⟩
      calc ((asIso g.left).symm ≪≫ Iso.refl _).hom ≫ I.blowUpπ
          = (asIso g.left).inv ≫ I.blowUpπ := by
            simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id]
        _ = ((asIso g).inv ≫ b).left := by
            rw [hinv', show I.blowUpπ = b.left from rfl, ← Over.comp_left]
  exact ⟨M, hIntM, hPropM, hSmM, rM, φ, hφover, rfl, rfl, hφtor, hclass, hrealM,
    htorM.1, hinvStep⟩


private theorem stepDownAux
    (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (hns2 : IsNonsingularToroidalEmbedding W₂ U₂)
    (hsnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ)
    (hchartH : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X),
        topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
          (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
            ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
            (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left (η.chart.eta x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r} ↔
            η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1))
    (Δ Δ' : (ConeComplex.mk _ hK).Subdivision)
      (hΔ : ∀ c, (Δ.fan c).IsRegular) (hΔ' : ∀ c, (Δ'.fan c).IsRegular)
      (hstar : Δ.IsSmoothStarSubdivision Δ' hΔ')
      {Vcur : Over 𝐒} [IsIntegral Vcur.left] [IsProper Vcur.hom] [Smooth Vcur.hom]
      (rcur : Vcur ⟶ W₂) (hreal : RealizesSubdivision W₂ Vcur U₂ hK Δ rcur) :
    ∃ (M : Over 𝐒) (hIntM : IsIntegral M.left) (hPropM : IsProper M.hom) (hSmM : Smooth M.hom)
        (rM : M ⟶ W₂) (φ : Vcur.left.PartialIso M.left),
        letI := hIntM
        letI := hPropM
        letI := hSmM
        φ.IsOver Vcur.hom M.hom ∧ φ.source = rcur.left ⁻¹ᵁ U₂ ∧ φ.target = rM.left ⁻¹ᵁ U₂ ∧
        IsToroidalBirationalMap (rcur.left ⁻¹ᵁ U₂) (rM.left ⁻¹ᵁ U₂) φ.toRationalMap ∧
        ((∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
            Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
            Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) ∧
        RealizesSubdivision W₂ M U₂ hK Δ' rM ∧
        IsToroidalEmbedding M (rM.left ⁻¹ᵁ U₂) ∧
        φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap := by
  -- A partial isomorphism composed with a morphism, computed on its source open.
  have ratCompHomEq : ∀ {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
      (ψ : X.PartialIso Y) (f : Y ⟶ Z) (g : X ⟶ Z),
      ψ.iso.hom ≫ ψ.target.ι ≫ f = ψ.source.ι ≫ g →
      ψ.toRationalMap.comp f.toRationalMap = g.toRationalMap := by
    intro X Y Z _ _ ψ f g h
    haveI : ψ.toRationalMap.IsDominant :=
      (ψ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    rw [Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.Hom.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨(ψ.toPartialMap.compHom f).domain, (ψ.toPartialMap.compHom f).dense_domain,
      le_rfl, by simp, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
      Scheme.PartialIso.toPartialMap_hom, Scheme.Hom.toPartialMap_hom, Scheme.homOfLE_rfl,
      Category.id_comp, Scheme.topIso_hom, Category.assoc]
    rw [← Scheme.homOfLE_ι X (le_top : ψ.source ≤ ⊤)] at h
    simp only [Category.assoc] at h
    exact h
  -- Restricting an isomorphism-on-an-open morphism to a smaller open stays an isomorphism.
  have restrictIso : ∀ {X Y : Scheme.{0}} (g : X ⟶ Y) {U W : Y.Opens}, U ≤ W →
      IsIso (g ∣_ W) → IsIso (g ∣_ U) := by
    intro X Y g U W hUW hIsoW
    haveI := hIsoW
    have himg : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
      apply le_antisymm
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hx
      · intro y hy
        exact ⟨⟨y, hUW hy⟩, hy, rfl⟩
    have e := morphismRestrictRestrict g W (W.ι ⁻¹ᵁ U)
    rw [himg] at e
    haveI : IsIso (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) := inferInstance
    have hcomp : (g ∣_ U) = e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) ≫ e.hom.right := by
      have hw : e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) = (g ∣_ U) ≫ e.inv.right := e.inv.w
      have hrr : e.inv.right ≫ e.hom.right = 𝟙 _ := by
        have h := congrArg Arrow.Hom.right (Iso.inv_hom_id e)
        rwa [Arrow.comp_right, Arrow.id_right] at h
      calc (g ∣_ U) = (g ∣_ U) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = (g ∣_ U) ≫ (e.inv.right ≫ e.hom.right) := by simp only [hrr, Arrow.mk_right]
        _ = ((g ∣_ U) ≫ e.inv.right) ≫ e.hom.right := (Category.assoc _ _ _).symm
        _ = (e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U))) ≫ e.hom.right := by rw [← hw]
        _ = e.inv.left ≫ (g ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) ≫ e.hom.right := Category.assoc _ _ _
    rw [hcomp]
    infer_instance
  -- Preimage under a composition, for schemes.
  have hprecomp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens),
      (f ≫ g) ⁻¹ᵁ U = f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    intro X Y Z f g U
    ext y
    show (f ≫ g) y ∈ U ↔ g (f y) ∈ U
    rw [Scheme.Hom.comp_apply]

  haveI : IsSeparated Vcur.hom := inferInstance
  haveI : LocallyOfFiniteType Vcur.hom := inferInstance
  haveI : QuasiCompact Vcur.hom := inferInstance
  obtain ⟨c₀, τ, hτ, hne, hpos, hstarAt⟩ :=
    ConeComplex.Subdivision.isSmoothStarSubdivision_exists_at hstar
  obtain ⟨M, hIntM, hPropM, hSmM, rM, htorM, hrealM⟩ := preferredAux U₂ hK hns2 hsnc hchartH Δ' hΔ'
  haveI := hIntM
  haveI := hPropM
  haveI := hSmM
  haveI : IsSeparated M.hom := inferInstance
  haveI : LocallyOfFiniteType M.hom := inferInstance
  haveI : QuasiCompact M.hom := inferInstance
  have hbl := RealizesSubdivision.star_blowup hrealM (show Smooth M.hom from inferInstance)
    hΔ' c₀ ⟨τ, hτ⟩ hne hpos hstarAt
  obtain ⟨hSmZ, -, hDisj, hIBl, hSBl, hLBl, hQBl, htorB, hrealB⟩ := hbl
  set S := hrealM.stratum c₀ ⟨τ, hτ⟩ hpos with hSdef
  set Z : TopologicalSpace.Closeds M.left := ⟨closure S, isClosed_closure⟩ with hZdef
  set I : M.left.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z with hIdef
  set Bl : Over 𝐒 := Over.mk (I.blowUpπ ≫ M.hom) with hBldef
  set b' : Bl ⟶ M := Over.homMk I.blowUpπ with hb'def
  have hSmZ' : Smooth (reducedClosedSubschemeι Z ≫ M.hom) := hSmZ
  have hDisj' : Disjoint (Z : Set M.left)
      ((rM.left ⁻¹ᵁ U₂ : M.left.Opens) : Set M.left) := hDisj
  haveI : IsIntegral Bl.left := hIBl
  haveI : IsSeparated Bl.hom := hSBl
  haveI : LocallyOfFiniteType Bl.hom := hLBl
  haveI : QuasiCompact Bl.hom := hQBl
  have htorB' : IsToroidalMorphism (b'.left ⁻¹ᵁ (rM.left ⁻¹ᵁ U₂)) (rM.left ⁻¹ᵁ U₂) b' :=
    htorB
  have hrealB' : RealizesSubdivision W₂ Bl U₂ hK Δ (b' ≫ rM) := hrealB
  obtain ⟨g, ⟨hgcomp, hgtor, hgiso⟩, -⟩ :=
    realizationUnique U₂ hK Δ Δ (b' ≫ rM) rcur hrealB' hreal
      (fun c => TauCeti.Toric.Fan.IsSubdivision.refl _)
  haveI : IsIso g := hgiso rfl
  haveI : IsIso g.left := Functor.map_isIso (Over.forget 𝐒) g
  have hinv' : (asIso g.left).inv = (asIso g).inv.left := by
    have hiso : asIso g.left = (Over.forget 𝐒).mapIso (asIso g) := by
      ext
      simp
    rw [hiso]
    simp
  set Ucur : Vcur.left.Opens := rcur.left ⁻¹ᵁ U₂ with hUcurdef
  set UM : M.left.Opens := rM.left ⁻¹ᵁ U₂ with hUMdef
  have hgl : g.left ≫ rcur.left = b'.left ≫ rM.left := by
    simp only [← Over.comp_left, hgcomp]
  have hpre : b'.left ⁻¹ᵁ UM = g.left ⁻¹ᵁ Ucur := by
    rw [hUMdef, hUcurdef, ← hprecomp, ← hprecomp, ← hgl]
  have hUcurDense : Dense (Ucur : Set Vcur.left) :=
    realizationUnique_dense_preimage U₂ hK Δ rcur hreal
  have hUMDense : Dense (UM : Set M.left) :=
    realizationUnique_dense_preimage U₂ hK Δ' rM hrealM
  have hsupp : I.support = Z := Scheme.IdealSheafData.support_vanishingIdeal Z
  haveI : IsIso (b'.left ∣_ UM) := by
    apply restrictIso b'.left _ (Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I)
    rw [hsupp]
    intro y hy
    exact Set.disjoint_left.mp hDisj'.symm hy
  haveI : IsIso (g.left ∣_ Ucur) := inferInstance
  have hgdense : Dense ((g.left ⁻¹ᵁ Ucur : Bl.left.Opens) : Set Bl.left) := by
    have h := realizationUnique_dense_preimage U₂ hK Δ (b' ≫ rM) hrealB'
    rwa [Over.comp_left, hprecomp, hpre] at h
  have hbdense : Dense ((b'.left ⁻¹ᵁ UM : Bl.left.Opens) : Set Bl.left) := by
    have h := realizationUnique_dense_preimage U₂ hK Δ (b' ≫ rM) hrealB'
    rwa [Over.comp_left, hprecomp] at h
  set ψg : Bl.left.PartialIso Vcur.left :=
    ⟨g.left ⁻¹ᵁ Ucur, hgdense, Ucur, hUcurDense, asIso (g.left ∣_ Ucur)⟩ with hψgdef
  set ψb : Bl.left.PartialIso M.left :=
    ⟨b'.left ⁻¹ᵁ UM, hbdense, UM, hUMDense, asIso (b'.left ∣_ UM)⟩ with hψbdef
  set φiso : Ucur.toScheme ≅ UM.toScheme :=
    (asIso (g.left ∣_ Ucur)).symm ≪≫ Bl.left.isoOfEq hpre.symm ≪≫
      asIso (b'.left ∣_ UM) with hφisodef
  set φ : Vcur.left.PartialIso M.left := ⟨Ucur, hUcurDense, UM, hUMDense, φiso⟩ with hφdef
  haveI : φ.toRationalMap.IsDominant :=
    (φ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : φ.symm.toRationalMap.IsDominant :=
    (φ.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : ψg.toRationalMap.IsDominant :=
    (ψg.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : ψg.symm.toRationalMap.IsDominant :=
    (ψg.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  haveI : ψb.toRationalMap.IsDominant :=
    (ψb.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
  have step1 : φ.iso.hom ≫ UM.ι =
      inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left := by
    calc φ.iso.hom ≫ UM.ι
        = (inv (g.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre.symm).hom ≫ (b'.left ∣_ UM)) ≫
            UM.ι := rfl
      _ = inv (g.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre.symm).hom ≫ (b'.left ∣_ UM) ≫
            UM.ι := by
          simp only [Category.assoc]
      _ = inv (g.left ∣_ Ucur) ≫ (Bl.left.isoOfEq hpre.symm).hom ≫
            ((b'.left ⁻¹ᵁ UM).ι ≫ b'.left) := by rw [morphismRestrict_ι]
      _ = inv (g.left ∣_ Ucur) ≫ ((Bl.left.isoOfEq hpre.symm).hom ≫
            (b'.left ⁻¹ᵁ UM).ι) ≫ b'.left := by
          simp only [Category.assoc]
      _ = inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left := by
          rw [Scheme.isoOfEq_hom_ι]
  have hφhom : φ.iso.hom ≫ UM.ι ≫ rM.left = Ucur.ι ≫ rcur.left := by
    calc φ.iso.hom ≫ UM.ι ≫ rM.left
        = (φ.iso.hom ≫ UM.ι) ≫ rM.left := (Category.assoc _ _ _).symm
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left) ≫ rM.left := by
          rw [step1]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ (b'.left ≫ rM.left) := by
          simp only [Category.assoc]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ (g.left ≫ rcur.left) := by
          rw [← hgl]
      _ = inv (g.left ∣_ Ucur) ≫ ((g.left ⁻¹ᵁ Ucur).ι ≫ g.left) ≫ rcur.left := by
          simp only [Category.assoc]
      _ = inv (g.left ∣_ Ucur) ≫ ((g.left ∣_ Ucur) ≫ Ucur.ι) ≫ rcur.left := by
          rw [← morphismRestrict_ι]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ∣_ Ucur)) ≫ Ucur.ι ≫ rcur.left := by
          simp only [Category.assoc]
      _ = Ucur.ι ≫ rcur.left := by rw [IsIso.inv_hom_id, Category.id_comp]
  have hφover : φ.IsOver Vcur.hom M.hom := by
    show φ.iso.hom ≫ UM.ι ≫ M.hom = Ucur.ι ≫ Vcur.hom
    calc φ.iso.hom ≫ UM.ι ≫ M.hom
        = (φ.iso.hom ≫ UM.ι) ≫ M.hom := (Category.assoc _ _ _).symm
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left) ≫ M.hom := by
          rw [step1]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ (b'.left ≫ M.hom) := by
          simp only [Category.assoc]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ Bl.hom := by rw [Over.w b']
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ (g.left ≫ Vcur.hom) := by
          rw [← Over.w g]
      _ = inv (g.left ∣_ Ucur) ≫ ((g.left ⁻¹ᵁ Ucur).ι ≫ g.left) ≫ Vcur.hom := by
          simp only [Category.assoc]
      _ = inv (g.left ∣_ Ucur) ≫ ((g.left ∣_ Ucur) ≫ Ucur.ι) ≫ Vcur.hom := by
          rw [← morphismRestrict_ι]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ∣_ Ucur)) ≫ Ucur.ι ≫ Vcur.hom := by
          simp only [Category.assoc]
      _ = Ucur.ι ≫ Vcur.hom := by rw [IsIso.inv_hom_id, Category.id_comp]
  have hinvStep : φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap :=
    ratCompHomEq φ rM.left rcur.left hφhom
  have hψg : g.left.toRationalMap = ψg.toRationalMap := by
    have h := ratCompHomEq ψg (𝟙 Vcur.left) g.left (by
      simp only [Category.comp_id]
      exact morphismRestrict_ι g.left Ucur)
    rw [show Scheme.Hom.toRationalMap (𝟙 Vcur.left) = Scheme.RationalMap.id Vcur.left from rfl,
      Scheme.RationalMap.comp_id] at h
    exact h.symm
  haveI : g.left.toRationalMap.IsDominant := by
    rw [hψg]
    infer_instance
  have hidψ : ψg.toRationalMap.comp ψg.symm.toRationalMap =
      Scheme.RationalMap.id Bl.left := by
    rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialIso.toPartialMap_comp_symm]
    exact Scheme.PartialMap.restrict_toRationalMap _ _ _ _
  have hpm : φ.toPartialMap = ψg.symm.toPartialMap.compHom b'.left := by
    refine Scheme.PartialMap.ext _ _ rfl ?_
    exact step1.trans ((by simp only [Category.assoc] :
      inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left =
        (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ b'.left).symm.trans
      (rfl.trans (by
        simp only [Scheme.isoOfEq_hom, Scheme.homOfLE_rfl]
        exact (Category.id_comp _).symm :
        (ψg.symm.toPartialMap.compHom b'.left).hom =
          (Vcur.left.isoOfEq
            (rfl : φ.toPartialMap.domain =
              (ψg.symm.toPartialMap.compHom b'.left).domain)).hom ≫
            (ψg.symm.toPartialMap.compHom b'.left).hom)))
  have hφrat : φ.toRationalMap = ψg.symm.toRationalMap.comp b'.left.toRationalMap := by
    show φ.toPartialMap.toRationalMap = ψg.symm.toRationalMap.comp b'.left.toRationalMap
    rw [hpm, Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.comp_toRationalMap]
  have hbcomp : g.left.toRationalMap.comp ψg.symm.toRationalMap =
      Scheme.RationalMap.id Bl.left := by
    have hequiv : Scheme.PartialMap.equiv g.left.toPartialMap ψg.toPartialMap :=
      Scheme.PartialMap.toRationalMap_eq_iff.mp hψg
    haveI : IsDominant g.left.toPartialMap.hom := by
      have h1 : g.left.toPartialMap.toRationalMap.IsDominant := by
        show g.left.toRationalMap.IsDominant
        infer_instance
      exact (g.left.toPartialMap.isDominant_toRationalMap_iff).mp h1
    rw [← hidψ]
    simp only [Scheme.RationalMap.toRationalMap_comp]
    exact Scheme.PartialMap.toRationalMap_eq_iff.mpr
      (Scheme.PartialMap.comp_equiv_of_equiv_left hequiv _)
  have hcomp12 : g.left.toRationalMap.comp φ.toRationalMap = b'.left.toRationalMap := by
    calc g.left.toRationalMap.comp φ.toRationalMap
        = g.left.toRationalMap.comp (ψg.symm.toRationalMap.comp b'.left.toRationalMap) := by
          rw [hφrat]
      _ = (g.left.toRationalMap.comp ψg.symm.toRationalMap).comp b'.left.toRationalMap :=
          (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = b'.left.toRationalMap := by simp only [hbcomp, Scheme.RationalMap.id_comp]
  have htorG : IsToroidalMorphism (b'.left ⁻¹ᵁ UM) Ucur g := by
    rw [hUMdef, hUcurdef, ← hprecomp, ← Over.comp_left]
    exact hgtor
  have hφtor : IsToroidalBirationalMap Ucur UM φ.toRationalMap := by
    have hPropBl : IsProper Bl.hom := by
      rw [← Over.w g]
      infer_instance
    refine ⟨inferInstance, inferInstance, ⟨φ, hφover, rfl⟩, Bl, hIBl, hSBl, hLBl, hQBl,
      hPropBl, b'.left ⁻¹ᵁ UM, g, b', htorG, ?_, ?_⟩
    · exact htorB'
    · exact hcomp12
  have key : inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι = Ucur.ι ≫ inv g.left := by
    apply (cancel_mono g.left).mp
    calc (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ g.left
        = inv (g.left ∣_ Ucur) ≫ ((g.left ⁻¹ᵁ Ucur).ι ≫ g.left) := Category.assoc _ _ _
      _ = inv (g.left ∣_ Ucur) ≫ ((g.left ∣_ Ucur) ≫ Ucur.ι) := by
          rw [← morphismRestrict_ι]
      _ = (inv (g.left ∣_ Ucur) ≫ (g.left ∣_ Ucur)) ≫ Ucur.ι := (Category.assoc _ _ _).symm
      _ = Ucur.ι := by rw [IsIso.inv_hom_id, Category.id_comp]
      _ = (Ucur.ι ≫ inv g.left) ≫ g.left := by
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hφbφ : φ.iso.hom ≫ UM.ι ≫ 𝟙 M.left =
      Ucur.ι ≫ ((asIso g).inv ≫ b').left := by
    have e1 : φ.iso.hom ≫ UM.ι ≫ 𝟙 M.left =
        inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left := by
      rw [Category.comp_id, step1]
    rw [e1, Over.comp_left]
    calc inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι ≫ b'.left
        = (inv (g.left ∣_ Ucur) ≫ (g.left ⁻¹ᵁ Ucur).ι) ≫ b'.left := by
          simp only [Category.assoc]
      _ = (Ucur.ι ≫ inv g.left) ≫ b'.left := by rw [key]
      _ = Ucur.ι ≫ ((asIso g).inv.left ≫ b'.left) := by
          rw [show inv g.left = (asIso g).inv.left from hinv', Category.assoc]
  have hclass : (∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
      (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
        Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
        φ.toRationalMap = b.left.toRationalMap ∧
        ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
      (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
        Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
        φ.symm.toRationalMap = b.left.toRationalMap ∧
        ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) := by
    refine Or.inr (Or.inl ⟨I, (asIso g).inv ≫ b', ?_, ?_, ?_, ?_, ?_⟩)
    · intro htop
      rw [hsupp] at htop
      obtain ⟨y, hy⟩ := hUMDense.nonempty
      have hyZ : y ∈ (Z : Set M.left) := by
        have h2 : (Z : Set M.left) = Set.univ := by
          simp [htop]
        rw [h2]
        exact Set.mem_univ y
      exact Set.disjoint_left.mp hDisj' hyZ hy
    · exact hSmZ'
    · rw [hsupp]
      exact hDisj'
    · have h := ratCompHomEq φ (𝟙 M.left) ((asIso g).inv ≫ b').left hφbφ
      rwa [show Scheme.Hom.toRationalMap (𝟙 M.left) = Scheme.RationalMap.id M.left from rfl,
        Scheme.RationalMap.comp_id] at h
    · refine ⟨(asIso g.left).symm ≪≫ Iso.refl _, ?_⟩
      calc ((asIso g.left).symm ≪≫ Iso.refl _).hom ≫ I.blowUpπ
          = (asIso g.left).inv ≫ I.blowUpπ := by
            simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id]
        _ = ((asIso g).inv ≫ b').left := by
            rw [hinv', show I.blowUpπ = b'.left from rfl, ← Over.comp_left]
  exact ⟨M, hIntM, hPropM, hSmM, rM, φ, hφover, rfl, rfl, hφtor, hclass, hrealM,
    htorM.1, hinvStep⟩


private def StateAux {L : ℕ} (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Γ : Fin (L + 1) → (ConeComplex.mk _ hK).Subdivision) (f : W₁ ⟶ W₂) :
    ∀ k : ℕ, k ≤ L → Sort 2 := fun k hk =>

    Σ' (V : Over 𝐒) (hInt : IsIntegral V.left) (hProp : IsProper V.hom) (hSm : Smooth V.hom)
      (r : V ⟶ W₂) (p : W₁.left.RationalMap V.left) (hpdom : p.IsDominant),
      letI := hInt
      letI := hProp
      letI := hSm
      letI := hpdom
      RealizesSubdivision W₂ V U₂ hK (Γ ⟨k, Nat.lt_succ_of_le hk⟩) r ∧
      IsToroidalEmbedding V (r.left ⁻¹ᵁ U₂) ∧
      p.comp r.left.toRationalMap = f.left.toRationalMap

private def StepRelAux {L : ℕ} (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Γ : Fin (L + 1) → (ConeComplex.mk _ hK).Subdivision) (f : W₁ ⟶ W₂) :
    ∀ {k : ℕ} (hk : k ≤ L) (hk1 : k + 1 ≤ L) (st : StateAux U₂ hK Γ f k hk)
      (st' : StateAux U₂ hK Γ f (k + 1) hk1), Prop := fun {k} hk hk1 st st' =>
    ∃ φ : st.1.left.PartialIso st'.1.left,
      φ.IsOver st.1.hom st'.1.hom ∧ φ.source = st.2.2.2.2.1.left ⁻¹ᵁ U₂ ∧
      φ.target = st'.2.2.2.2.1.left ⁻¹ᵁ U₂ ∧
      (letI := st.2.1
       letI := st.2.2.1
       letI := st'.2.1
       letI := st'.2.2.1
       IsToroidalBirationalMap (st.2.2.2.2.1.left ⁻¹ᵁ U₂)
         (st'.2.2.2.2.1.left ⁻¹ᵁ U₂) φ.toRationalMap) ∧
      ((∃ e : st.1 ≅ st'.1, φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : st'.1.left.IdealSheafData) (b : st.1 ⟶ st'.1),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ st'.1.hom) ∧
            Disjoint (C.support : Set st'.1.left) ((st'.2.2.2.2.1.left ⁻¹ᵁ U₂) : Set st'.1.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : st.1.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : st.1.left.IdealSheafData) (b : st'.1 ⟶ st.1),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ st.1.hom) ∧
            Disjoint (C.support : Set st.1.left) ((st.2.2.2.2.1.left ⁻¹ᵁ U₂) : Set st.1.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : st'.1.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) ∧
      (letI := st.2.1
       letI := st'.2.1
       letI : φ.toRationalMap.IsDominant :=
         (φ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
       φ.toRationalMap.comp st'.2.2.2.2.1.left.toRationalMap =
         st.2.2.2.2.1.left.toRationalMap)

private theorem stepNatExistsAux {L : ℕ}
    (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (hns2 : IsNonsingularToroidalEmbedding W₂ U₂)
    (hsnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ)
    (hchartH : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X),
        topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
          (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
            ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
            (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left (η.chart.eta x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r} ↔
            η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1))
    (Γ : Fin (L + 1) → (ConeComplex.mk _ hK).Subdivision) (f : W₁ ⟶ W₂)
    (hΓ : ∀ j c, ((Γ j).fan c).IsRegular)
    (hStar : ∀ j : Fin L,
      (Γ j.succ).IsSmoothStarSubdivision (Γ j.castSucc) (hΓ j.castSucc) ∨
      (Γ j.castSucc).IsSmoothStarSubdivision (Γ j.succ) (hΓ j.succ))
    (k : ℕ) (hk : k < L) (st : StateAux U₂ hK Γ f k (Nat.le_of_lt hk)) :
    ∃ st' : StateAux U₂ hK Γ f (k + 1) (Nat.succ_le_of_lt hk),
      StepRelAux U₂ hK Γ f (Nat.le_of_lt hk) (Nat.succ_le_of_lt hk) st st' := by
  obtain ⟨V, hInt, hProp, hSm, r, p, hpdom, hb⟩ := st
  obtain ⟨hreal, hembed, hinv⟩ := hb
  haveI := hInt
  haveI := hProp
  haveI := hSm
  have hΓk : ∀ c, ((Γ ⟨k, by omega⟩).fan c).IsRegular := hΓ _
  have hΓk1 : ∀ c, ((Γ ⟨k + 1, by omega⟩).fan c).IsRegular := hΓ _
  have hreal' : RealizesSubdivision W₂ V U₂ hK (Γ ⟨k, by omega⟩) r := hreal
  have hstar := hStar ⟨k, hk⟩
  rcases hstar with hup | hdown
  · obtain ⟨M, hIntM, hPropM, hSmM, rM, φn, hφover, hφsrc, hφtgt, hφtor, hφclass,
      hrealM, hembedM, hinvStep⟩ :=
      stepUpAux U₂ hK hns2 hsnc hchartH (Γ ⟨k, by omega⟩) (Γ ⟨k + 1, by omega⟩) hΓk hΓk1 hup r hreal'
    haveI : φn.toRationalMap.IsDominant :=
      (φn.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    haveI := hpdom
    refine ⟨⟨M, hIntM, hPropM, hSmM, rM, p.comp φn.toRationalMap, inferInstance,
      ⟨hrealM, hembedM, ?_⟩⟩, φn, hφover, hφsrc, hφtgt, hφtor, hφclass, hinvStep⟩
    rw [Scheme.RationalMap.comp_assoc, hinvStep, hinv]
  · obtain ⟨M, hIntM, hPropM, hSmM, rM, φn, hφover, hφsrc, hφtgt, hφtor, hφclass,
      hrealM, hembedM, hinvStep⟩ :=
      stepDownAux U₂ hK hns2 hsnc hchartH (Γ ⟨k, by omega⟩) (Γ ⟨k + 1, by omega⟩) hΓk hΓk1 hdown r hreal'
    haveI : φn.toRationalMap.IsDominant :=
      (φn.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    haveI := hpdom
    refine ⟨⟨M, hIntM, hPropM, hSmM, rM, p.comp φn.toRationalMap, inferInstance,
      ⟨hrealM, hembedM, ?_⟩⟩, φn, hφover, hφsrc, hφtgt, hφtor, hφclass, hinvStep⟩
    rw [Scheme.RationalMap.comp_assoc, hinvStep, hinv]


private def stateAuxFn {L : ℕ} (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Γ : Fin (L + 1) → (ConeComplex.mk _ hK).Subdivision) (f : W₁ ⟶ W₂)
    (stepNat : ∀ k (hk : k < L) (st : StateAux U₂ hK Γ f k (Nat.le_of_lt hk)),
      StateAux U₂ hK Γ f (k + 1) (Nat.succ_le_of_lt hk))
    (st0 : ∀ hn : 0 ≤ L, StateAux U₂ hK Γ f 0 hn) :
    ∀ n (hn : n ≤ L), StateAux U₂ hK Γ f n hn := fun n hn =>
    Nat.rec (motive := fun n => ∀ hn : n ≤ L, StateAux U₂ hK Γ f n hn) st0
      (fun n ih hn1 => stepNat n (by omega) (ih (by omega))) n hn

private theorem stateAux_succ {L : ℕ} (U₂ : W₂.left.Opens)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Γ : Fin (L + 1) → (ConeComplex.mk _ hK).Subdivision) (f : W₁ ⟶ W₂)
    (stepNat : ∀ k (hk : k < L) (st : StateAux U₂ hK Γ f k (Nat.le_of_lt hk)),
      StateAux U₂ hK Γ f (k + 1) (Nat.succ_le_of_lt hk))
    (st0 : ∀ hn : 0 ≤ L, StateAux U₂ hK Γ f 0 hn)
    (n : ℕ) (hn : n + 1 ≤ L) :
    stateAuxFn U₂ hK Γ f stepNat st0 (n + 1) hn =
      stepNat n (by omega) (stateAuxFn U₂ hK Γ f stepNat st0 n (by omega)) :=
    rfl

/-- Assemble the geometric factorization chain from a combinatorial weak-factorization
chain of the subdivision realized by a projective toroidal morphism, together with, for every
stage `V j`, a morphism `r j : V j ⟶ W₂` realizing one of the subdivisions `Γ k` and inducing
`f` from the cumulative rational map `p j`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.realizing_chain"]
theorem projectiveFactorization_fromCombinatorialChain_realizing
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f)
    (hProjective : IsGrothendieckProjective f.left)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Δ : (ConeComplex.mk _ hK).Subdivision)
    (hReal : RealizesSubdivision W₂ W₁ U₂ hK Δ f)
    (hReg : ∀ c, (Δ.fan c).IsRegular)
    (hProj : Δ.IsProjective)
    (ℓ₀ : ℕ) (Γ : Fin (ℓ₀ + 1) → (ConeComplex.mk _ hK).Subdivision)
    (hΓ : ∀ j c, ((Γ j).fan c).IsRegular)
    (hΓ0 : Γ 0 = Δ)
    (hTriv : ∀ c, ((Γ (Fin.last ℓ₀)).fan c).cones =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c → ℝ))})
    (hStar : ∀ j : Fin ℓ₀,
      (Γ j.succ).IsSmoothStarSubdivision (Γ j.castSucc) (hΓ j.castSucc) ∨
      (Γ j.castSucc).IsSmoothStarSubdivision (Γ j.succ) (hΓ j.succ)) :
    ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, W₁.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (f ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) ∧
          ∃ r : ∀ j, V j ⟶ W₂,
            (∀ j, ∃ k, RealizesSubdivision W₂ (V j) U₂ hK (Γ k) (r j)) ∧
            ∀ j, (p j).comp (r j).left.toRationalMap = f.left.toRationalMap := by
  classical
  haveI : IsSeparated W₁.hom := inferInstance
  haveI : LocallyOfFiniteType W₁.hom := inferInstance
  haveI : QuasiCompact W₁.hom := inferInstance
  haveI : IsSeparated W₂.hom := inferInstance
  haveI : LocallyOfFiniteType W₂.hom := inferInstance
  haveI : QuasiCompact W₂.hom := inferInstance
  have hns2 : IsNonsingularToroidalEmbedding W₂ U₂ := hReal.nonsingular
  have hcomp2 := hReal.smooth_component
  have hsnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ :=
    nonsingularToroidalEmbedding_isSncDivisor_compl U₂ hns2 hcomp2
  -- The component-identifying charts of `W₂`, from the realization `hReal`.
  have hchartH : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X),
        topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
          (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
            ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
            (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left (η.chart.eta x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
                {AffineSpace.coord 𝐒 r} ↔
            η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) := by
    intro p hp c hc
    obtain ⟨η, m, hdim, e, h1, h2, -⟩ := hReal.exists_chart p hp c hc
    exact ⟨η, m, e, hdim, h1, h2⟩
  -- A partial isomorphism composed with a morphism, computed on its source open.
  have ratCompHomEq : ∀ {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
      (ψ : X.PartialIso Y) (f : Y ⟶ Z) (g : X ⟶ Z),
      ψ.iso.hom ≫ ψ.target.ι ≫ f = ψ.source.ι ≫ g →
      ψ.toRationalMap.comp f.toRationalMap = g.toRationalMap := by
    intro X Y Z _ _ ψ f g h
    haveI : ψ.toRationalMap.IsDominant :=
      (ψ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    rw [Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.Hom.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨(ψ.toPartialMap.compHom f).domain, (ψ.toPartialMap.compHom f).dense_domain,
      le_rfl, by simp, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
      Scheme.PartialIso.toPartialMap_hom, Scheme.Hom.toPartialMap_hom, Scheme.homOfLE_rfl,
      Category.id_comp, Scheme.topIso_hom, Category.assoc]
    rw [← Scheme.homOfLE_ι X (le_top : ψ.source ≤ ⊤)] at h
    simp only [Category.assoc] at h
    exact h
  -- Preimage under a composition, for schemes.
  have hprecomp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens),
      (f ≫ g) ⁻¹ᵁ U = f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    intro X Y Z f g U
    ext y
    show (f ≫ g) y ∈ U ↔ g (f y) ∈ U
    rw [Scheme.Hom.comp_apply]
  have preferred : ∀ Δ' : (ConeComplex.mk _ hK).Subdivision, (∀ c, (Δ'.fan c).IsRegular) →
      ∃ (M : Over 𝐒) (hInt : IsIntegral M.left) (hProp : IsProper M.hom) (hSm : Smooth M.hom)
        (rM : M ⟶ W₂),
        letI := hInt
        letI := hProp
        letI := hSm
        IsToroidalMorphism (rM.left ⁻¹ᵁ U₂) U₂ rM ∧
          RealizesSubdivision W₂ M U₂ hK Δ' rM :=
    fun Δ' hΔ' => preferredAux U₂ hK hns2 hsnc hchartH Δ' hΔ'
  have stepUp : ∀ (Δ Δ' : (ConeComplex.mk _ hK).Subdivision)
      (hΔ : ∀ c, (Δ.fan c).IsRegular) (hΔ' : ∀ c, (Δ'.fan c).IsRegular)
      (hstar : Δ'.IsSmoothStarSubdivision Δ hΔ)
      {Vcur : Over 𝐒} [IsIntegral Vcur.left] [IsProper Vcur.hom] [Smooth Vcur.hom]
      (rcur : Vcur ⟶ W₂) (hreal : RealizesSubdivision W₂ Vcur U₂ hK Δ rcur),
      ∃ (M : Over 𝐒) (hIntM : IsIntegral M.left) (hPropM : IsProper M.hom) (hSmM : Smooth M.hom)
        (rM : M ⟶ W₂) (φ : Vcur.left.PartialIso M.left),
        letI := hIntM
        letI := hPropM
        letI := hSmM
        φ.IsOver Vcur.hom M.hom ∧ φ.source = rcur.left ⁻¹ᵁ U₂ ∧ φ.target = rM.left ⁻¹ᵁ U₂ ∧
        IsToroidalBirationalMap (rcur.left ⁻¹ᵁ U₂) (rM.left ⁻¹ᵁ U₂) φ.toRationalMap ∧
        ((∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
            Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
            Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) ∧
        RealizesSubdivision W₂ M U₂ hK Δ' rM ∧
        IsToroidalEmbedding M (rM.left ⁻¹ᵁ U₂) ∧
        φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap := by
    intro Δ Δ' hΔ hΔ' hstar Vcur _ _ _ rcur hreal
    exact stepUpAux U₂ hK hns2 hsnc hchartH Δ Δ' hΔ hΔ' hstar rcur hreal
  have stepDown : ∀ (Δ Δ' : (ConeComplex.mk _ hK).Subdivision)
      (hΔ : ∀ c, (Δ.fan c).IsRegular) (hΔ' : ∀ c, (Δ'.fan c).IsRegular)
      (hstar : Δ.IsSmoothStarSubdivision Δ' hΔ')
      {Vcur : Over 𝐒} [IsIntegral Vcur.left] [IsProper Vcur.hom] [Smooth Vcur.hom]
      (rcur : Vcur ⟶ W₂) (hreal : RealizesSubdivision W₂ Vcur U₂ hK Δ rcur),
      ∃ (M : Over 𝐒) (hIntM : IsIntegral M.left) (hPropM : IsProper M.hom) (hSmM : Smooth M.hom)
        (rM : M ⟶ W₂) (φ : Vcur.left.PartialIso M.left),
        letI := hIntM
        letI := hPropM
        letI := hSmM
        φ.IsOver Vcur.hom M.hom ∧ φ.source = rcur.left ⁻¹ᵁ U₂ ∧ φ.target = rM.left ⁻¹ᵁ U₂ ∧
        IsToroidalBirationalMap (rcur.left ⁻¹ᵁ U₂) (rM.left ⁻¹ᵁ U₂) φ.toRationalMap ∧
        ((∃ e : Vcur ≅ M, φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : M.left.IdealSheafData) (b : Vcur ⟶ M),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ M.hom) ∧
            Disjoint (C.support : Set M.left) ((rM.left ⁻¹ᵁ U₂) : Set M.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : Vcur.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : Vcur.left.IdealSheafData) (b : M ⟶ Vcur),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Vcur.hom) ∧
            Disjoint (C.support : Set Vcur.left) ((rcur.left ⁻¹ᵁ U₂) : Set Vcur.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : M.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) ∧
        RealizesSubdivision W₂ M U₂ hK Δ' rM ∧
        IsToroidalEmbedding M (rM.left ⁻¹ᵁ U₂) ∧
        φ.toRationalMap.comp rM.left.toRationalMap = rcur.left.toRationalMap := by
    intro Δ Δ' hΔ hΔ' hstar Vcur _ _ _ rcur hreal
    exact stepDownAux U₂ hK hns2 hsnc hchartH Δ Δ' hΔ hΔ' hstar rcur hreal
  -- States of the induction along the combinatorial chain.
  haveI hid0 : ((Over.Hom.left (𝟙 W₁)).toRationalMap).IsDominant := inferInstance
  let st0 : ∀ hn : 0 ≤ ℓ₀, StateAux U₂ hK Γ f 0 hn := fun hn =>
    ⟨W₁, inferInstance, inferInstance, inferInstance, f, (Over.Hom.left (𝟙 W₁)).toRationalMap,
      hid0,
      ⟨by
        show RealizesSubdivision W₂ W₁ U₂ hK (Γ 0) f
        rw [hΓ0]
        exact hReal,
      by
        rw [← toroidalMorphism_preimage_eq U₁ U₂ f hf]
        exact hf.1,
      by
        exact Scheme.RationalMap.id_comp _⟩⟩
  let stepNat : ∀ k (hk : k < ℓ₀) (st : StateAux U₂ hK Γ f k (Nat.le_of_lt hk)),
      StateAux U₂ hK Γ f (k + 1) (Nat.succ_le_of_lt hk) :=
    fun k hk st => Classical.choose (stepNatExistsAux U₂ hK hns2 hsnc hchartH Γ f hΓ hStar k hk st)
  have hstep : ∀ n (hn : n + 1 ≤ ℓ₀),
      StepRelAux U₂ hK Γ f (by omega) hn
        (stateAuxFn U₂ hK Γ f stepNat st0 n (by omega))
        (stateAuxFn U₂ hK Γ f stepNat st0 (n + 1) hn) := by
    intro n hn
    rw [stateAux_succ]
    exact Classical.choose_spec (stepNatExistsAux U₂ hK hns2 hsnc hchartH Γ f hΓ hStar n (by omega) _)
  -- Cast lemmas for transporting along scheme equalities (all by cases on the equality).
  have cast_partialIso_source : ∀ {X₁ X₂ Y₁ Y₂ : Scheme.{0}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (ψ : X₁.PartialIso Y₁),
      (cast (show (X₁.PartialIso Y₁) = (X₂.PartialIso Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) ψ).source =
        cast (congrArg (fun X => X.Opens) hX) ψ.source := by
    intro X₁ X₂ Y₁ Y₂ hX hY ψ
    subst hX
    subst hY
    simp only [cast_eq]
  have cast_partialIso_target : ∀ {X₁ X₂ Y₁ Y₂ : Scheme.{0}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (ψ : X₁.PartialIso Y₁),
      (cast (show (X₁.PartialIso Y₁) = (X₂.PartialIso Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) ψ).target =
        cast (congrArg (fun Y => Y.Opens) hY) ψ.target := by
    intro X₁ X₂ Y₁ Y₂ hX hY ψ
    subst hX
    subst hY
    simp only [cast_eq]
  have cast_partialIso_rat : ∀ {X₁ X₂ Y₁ Y₂ : Scheme.{0}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (ψ : X₁.PartialIso Y₁),
      (cast (show (X₁.PartialIso Y₁) = (X₂.PartialIso Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) ψ).toRationalMap =
        cast (show (X₁.RationalMap Y₁) = (X₂.RationalMap Y₂) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) ψ.toRationalMap := by
    intro X₁ X₂ Y₁ Y₂ hX hY ψ
    subst hX
    subst hY
    simp only [cast_eq]
  have cast_ratMap_dominant : ∀ {X₁ X₂ Y₁ Y₂ : Scheme.{0}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (a : X₁ ⤏ Y₁) [a.IsDominant],
      (cast (show (X₁.RationalMap Y₁) = (X₂.RationalMap Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) a).IsDominant := by
    intro X₁ X₂ Y₁ Y₂ hX hY a _
    subst hX
    subst hY
    simp only [cast_eq]
    infer_instance
  have cast_ratMap_comp : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Scheme.{0}} [PreirreducibleSpace X₁]
      [PreirreducibleSpace X₂] [Nonempty Y₁] [Nonempty Y₂]
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
      (a : X₁ ⤏ Y₁) (b : Y₁ ⤏ Z₁) [a.IsDominant]
      [(cast (show (X₁.RationalMap Y₁) = (X₂.RationalMap Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) a).IsDominant] [b.IsDominant]
      [(cast (show (Y₁.RationalMap Z₁) = (Y₂.RationalMap Z₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
          (Prod.ext hY hZ : (Y₁, Z₁) = (Y₂, Z₂))) b).IsDominant],
      (cast (show (X₁.RationalMap Y₁) = (X₂.RationalMap Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) a).comp
        (cast (show (Y₁.RationalMap Z₁) = (Y₂.RationalMap Z₂) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext hY hZ : (Y₁, Z₁) = (Y₂, Z₂))) b) =
        cast (show (X₁.RationalMap Z₁) = (X₂.RationalMap Z₂) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext hX hZ : (X₁, Z₁) = (X₂, Z₂))) (a.comp b) := by
    intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ hX hY hZ a b _ _ _ _
    subst hX
    subst hY
    subst hZ
    simp only [cast_eq]
  have cast_ratMap_comp_right : ∀ {X Y₁ Z₁ Z₂ : Scheme.{0}} [PreirreducibleSpace X]
      [Nonempty Y₁] (hZ : Z₁ = Z₂)
      (a : X ⤏ Y₁) (b : Y₁ ⤏ Z₁) [a.IsDominant] [b.IsDominant]
      [(cast (show (Y₁.RationalMap Z₁) = (Y₁.RationalMap Z₂) from
        congrArg (fun Z => Y₁.RationalMap Z) hZ) b).IsDominant],
      a.comp (cast (show (Y₁.RationalMap Z₁) = (Y₁.RationalMap Z₂) from
          congrArg (fun Z => Y₁.RationalMap Z) hZ) b) =
        cast (show (X.RationalMap Z₁) = (X.RationalMap Z₂) from
          congrArg (fun Z => X.RationalMap Z) hZ) (a.comp b) := by
    intro X Y₁ Z₁ Z₂ _ _ hZ a b _ _ _
    subst hZ
    simp only [cast_eq]

  have cast_morphism_left : ∀ {X₁ X₂ Z : Over 𝐒} (h : X₁ = X₂) (g : X₁ ⟶ Z),
      (cast (congrArg (fun X : Over 𝐒 => X ⟶ Z) h) g).left =
        cast (congrArg (fun X : Over 𝐒 => X.left ⟶ Z.left) h) g.left := by
    intro X₁ X₂ Z h g
    subst h
    simp only [cast_eq]
  have cast_morphism_preimage : ∀ {X₁ X₂ Z : Scheme.{0}} (h : X₁ = X₂) (g : X₁ ⟶ Z)
      (U : Z.Opens),
      (cast (congrArg (fun X => X ⟶ Z) h) g) ⁻¹ᵁ U =
        cast (congrArg (fun X => X.Opens) h) (g ⁻¹ᵁ U) := by
    intro X₁ X₂ Z h g U
    subst h
    simp only [cast_eq]
  have cast_morphism_rat : ∀ {X₁ X₂ : Over 𝐒} (h : X₁ = X₂) (g : X₁ ⟶ W₂),
      ((cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) h) g).left).toRationalMap =
        cast (show (X₁.left.RationalMap W₂.left) = (X₂.left.RationalMap W₂.left) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext (congrArg Over.left h) (Eq.refl W₂.left) :
              (X₁.left, W₂.left) = (X₂.left, W₂.left))) g.left.toRationalMap := by
    intro X₁ X₂ h g
    subst h
    simp only [cast_eq]
  have cast_eqToHom_morphism : ∀ {X Y : Over 𝐒} (h : X = Y),
      (eqToHom h).left =
        cast (congrArg (fun Z : Over 𝐒 => Z.left ⟶ Y.left) h.symm) (𝟙 Y.left) := by
    intro X Y h
    subst h
    simp
  have cast_eqToHom_rat : ∀ {X Y : Over 𝐒} (h : X = Y),
      ((eqToHom h).left).toRationalMap =
        cast (show (X.left.RationalMap X.left) = (X.left.RationalMap Y.left) from
          congrArg (fun Z => X.left.RationalMap Z) (congrArg Over.left h))
          (Scheme.RationalMap.id X.left) := by
    intro X Y h
    subst h
    simp
  have cast_isToroidalEmbedding : ∀ {X₁ X₂ : Over 𝐒} (h : X₁ = X₂)
      [IsIntegral X₁.left] [IsSeparated X₁.hom] [LocallyOfFiniteType X₁.hom] [QuasiCompact X₁.hom]
      [IsIntegral X₂.left] [IsSeparated X₂.hom] [LocallyOfFiniteType X₂.hom] [QuasiCompact X₂.hom]
      (U₁ : X₁.left.Opens) (U₂ : X₂.left.Opens),
      U₂ = cast (congrArg (fun X : Over 𝐒 => X.left.Opens) h) U₁ →
      IsToroidalEmbedding X₁ U₁ → IsToroidalEmbedding X₂ U₂ := by
    intro X₁ X₂ h _ _ _ _ _ _ _ _ U₁ U₂ hU h1
    subst h
    subst hU
    exact h1
  have hidgen : ∀ {X Y : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
      (ψ : X.PartialIso Y),
      ψ.toRationalMap.comp ψ.symm.toRationalMap = Scheme.RationalMap.id X := by
    intro X Y _ _ ψ
    haveI : ψ.toRationalMap.IsDominant :=
      (ψ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    haveI : ψ.symm.toRationalMap.IsDominant :=
      (ψ.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialIso.toPartialMap_comp_symm]
    exact Scheme.PartialMap.restrict_toRationalMap _ _ _ _
  have ratMap_eq_of_comp : ∀ {X Y Z : Scheme.{0}} [PreirreducibleSpace Z] [IrreducibleSpace X]
      [Nonempty Y] (ψ : X.PartialIso Y) (a b : Z ⤏ X) [a.IsDominant] [b.IsDominant],
      a.comp ψ.toRationalMap = b.comp ψ.toRationalMap → a = b := by
    intro X Y Z _ _ _ ψ a b _ _ h
    haveI : ψ.toRationalMap.IsDominant :=
      (ψ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    haveI : ψ.symm.toRationalMap.IsDominant :=
      (ψ.symm.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
    calc a = a.comp (ψ.toRationalMap.comp ψ.symm.toRationalMap) := by
          rw [hidgen ψ, Scheme.RationalMap.comp_id]
      _ = (a.comp ψ.toRationalMap).comp ψ.symm.toRationalMap :=
          (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = (b.comp ψ.toRationalMap).comp ψ.symm.toRationalMap := by simp only [h]
      _ = b.comp (ψ.toRationalMap.comp ψ.symm.toRationalMap) :=
          Scheme.RationalMap.comp_assoc _ _ _
      _ = b := by rw [hidgen ψ, Scheme.RationalMap.comp_id]
  -- Final assembly: append one isomorphism step at the end of the state chain.
  set ST : ∀ n (hn : n ≤ ℓ₀), StateAux U₂ hK Γ f n hn :=
    fun n hn => stateAuxFn U₂ hK Γ f stepNat st0 n hn with hSTdef
  set stL := ST ℓ₀ (Nat.le_refl ℓ₀) with hstLdef
  set VL := stL.1 with hVLdef
  set rL := stL.2.2.2.2.1 with hrLdef
  set pL := stL.2.2.2.2.2.1 with hpLdef
  haveI : IsIntegral VL.left := stL.2.1
  haveI : IsProper VL.hom := stL.2.2.1
  haveI : Smooth VL.hom := stL.2.2.2.1
  haveI : IsSeparated VL.hom := inferInstance
  haveI : LocallyOfFiniteType VL.hom := inferInstance
  haveI : QuasiCompact VL.hom := inferInstance
  have hrealL : RealizesSubdivision W₂ VL U₂ hK (Γ (Fin.last ℓ₀)) rL :=
    stL.2.2.2.2.2.2.2.1
  have hembedL : IsToroidalEmbedding VL (rL.left ⁻¹ᵁ U₂) :=
    stL.2.2.2.2.2.2.2.2.1
  haveI : pL.IsDominant := stL.2.2.2.2.2.2.1
  have hinvL : pL.comp rL.left.toRationalMap = f.left.toRationalMap :=
    stL.2.2.2.2.2.2.2.2.2
  have hfdom : f.left.toRationalMap.IsDominant := by
    obtain ⟨i, -, hrat, -⟩ := hf.2.2.2
    rw [hrat]
    apply (i.toPartialMap.isDominant_toRationalMap_iff).2
    change IsDominant (i.iso.hom ≫ i.target.ι)
    have h_iso : IsDominant i.iso.hom := by infer_instance
    have h_target : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
    infer_instance
  haveI : f.left.toRationalMap.IsDominant := hfdom
  have hchart_triv : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (ConeComplex.mk _ hK).Cell, p ∈ toroidalBoundaryComplex.carrier c →
      haveI : Finite (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray :=
        hK.finite_ray
      letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (_ : topologicalKrullDim W₂.left =
            (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ))
        (e : η.chart.X.X ≅
          CategoryTheory.MonoidalCategory.tensorObj
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒)
            (splitTorusOver 𝐒 (Fin m)).X),
        (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
          ∀ r, (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left y ∉
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
              {AffineSpace.coord 𝐒 r}) ∧
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
          (e.hom ≫ CategoryTheory.CartesianMonoidalCategory.fst _ _).left
              (η.chart.eta x) ∈
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤)
              {AffineSpace.coord 𝐒 r} ↔
          η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) := by
    intro p hp c hc
    obtain ⟨η, m, e, hdim, h1, h2⟩ := hchartH p hp c hc
    exact ⟨η, m, hdim, e, h1, h2⟩
  have htriv_id : RealizesSubdivision W₂ W₂ U₂ hK (Γ (Fin.last ℓ₀)) (𝟙 W₂) :=
    realizesSubdivision_trivial_id U₂ hK hns2 hcomp2 hchart_triv
      (Γ (Fin.last ℓ₀)) hTriv
  obtain ⟨gL, ⟨hgLcomp, -, hgLiso⟩, -⟩ :=
    realizationUnique U₂ hK (Γ (Fin.last ℓ₀)) (Γ (Fin.last ℓ₀)) rL (𝟙 W₂)
      hrealL htriv_id (fun c => TauCeti.Toric.Fan.IsSubdivision.refl _)
  have hgL_eq : gL = rL := by rw [← hgLcomp, Category.comp_id]
  haveI : IsIso rL := hgL_eq ▸ hgLiso rfl
  obtain ⟨gLinv, ⟨hgLinvcomp, hgLinvtorg, -⟩, -⟩ :=
    realizationUnique U₂ hK (Γ (Fin.last ℓ₀)) (Γ (Fin.last ℓ₀)) (𝟙 W₂) rL
      htriv_id hrealL (fun c => TauCeti.Toric.Fan.IsSubdivision.refl _)
  have hIdPre : Over.Hom.left (𝟙 W₂) ⁻¹ᵁ U₂ = U₂ := by
    ext y
    show Over.Hom.left (𝟙 W₂) y ∈ U₂ ↔ y ∈ U₂
    simp
  have htorLinv : IsToroidalMorphism U₂ (rL.left ⁻¹ᵁ U₂) gLinv := by
    rw [hIdPre] at hgLinvtorg
    exact hgLinvtorg
  have hU2dense : Dense (U₂ : Set W₂.left) := by
    have h := realizationUnique_dense_preimage U₂ hK (Γ (Fin.last ℓ₀)) (𝟙 W₂)
      htriv_id
    rwa [hIdPre] at h
  have hsrcLdense : Dense ((rL.left ⁻¹ᵁ U₂ : VL.left.Opens) : Set VL.left) :=
    realizationUnique_dense_preimage U₂ hK (Γ (Fin.last ℓ₀)) rL hrealL
  haveI : IsIso (rL.left ∣_ U₂) := inferInstance
  set φlast : VL.left.PartialIso W₂.left :=
    ⟨rL.left ⁻¹ᵁ U₂, hsrcLdense, U₂, hU2dense, asIso (rL.left ∣_ U₂)⟩ with hφlastdef
  have hφlastRat : φlast.toRationalMap = rL.left.toRationalMap := by
    have h := ratCompHomEq φlast (𝟙 W₂.left) rL.left (by
      simp only [Category.comp_id]
      exact morphismRestrict_ι rL.left U₂)
    rwa [show Scheme.Hom.toRationalMap (𝟙 W₂.left) =
        Scheme.RationalMap.id W₂.left from rfl,
      Scheme.RationalMap.comp_id] at h
  have hφlastOver : φlast.IsOver VL.hom W₂.hom := by
    show φlast.iso.hom ≫ φlast.target.ι ≫ W₂.hom = φlast.source.ι ≫ VL.hom
    calc φlast.iso.hom ≫ φlast.target.ι ≫ W₂.hom
        = (rL.left ∣_ U₂) ≫ U₂.ι ≫ W₂.hom := rfl
      _ = (rL.left ⁻¹ᵁ U₂).ι ≫ rL.left ≫ W₂.hom := by
          rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      _ = (rL.left ⁻¹ᵁ U₂).ι ≫ VL.hom := by rw [Over.w rL]
  haveI : gLinv.left.toRationalMap.IsDominant := by
    rcases htorLinv.2.2.2 with ⟨i, hi⟩
    rcases hi with ⟨-, hrat, -⟩
    rw [hrat]
    apply (i.toPartialMap.isDominant_toRationalMap_iff).2
    change IsDominant (i.iso.hom ≫ i.target.ι)
    have h_iso : IsDominant i.iso.hom := by infer_instance
    have h_target : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
    infer_instance
  haveI : IsDominant gLinv.left.toPartialMap.hom :=
    (gLinv.left.toPartialMap.isDominant_toRationalMap_iff).mp inferInstance
  have hφlastTor : IsToroidalBirationalMap (rL.left ⁻¹ᵁ U₂) U₂
      φlast.toRationalMap := by
    refine ⟨inferInstance, inferInstance, ⟨φlast, hφlastOver, rfl⟩, W₂,
      inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, U₂, gLinv, 𝟙 W₂, htorLinv, ?_, ?_⟩
    · exact projective_space_example_identity_toroidal_morphism U₂ hns2
    · rw [hφlastRat, Scheme.RationalMap.toRationalMap_comp,
        Scheme.PartialMap.comp_toPartialMap, Scheme.Hom.toPartialMap_compHom]
      have hleft : gLinv.left ≫ rL.left = Over.Hom.left (𝟙 W₂) := by
        rw [← Over.comp_left, hgLinvcomp]
      rw [hleft]
  have hφlastClass : (∃ e : VL ≅ W₂, φlast.toRationalMap = e.hom.left.toRationalMap) ∨
      (∃ (C : W₂.left.IdealSheafData) (b : VL ⟶ W₂),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ W₂.hom) ∧
        Disjoint (C.support : Set W₂.left) ((U₂ : Set W₂.left)) ∧
        φlast.toRationalMap = b.left.toRationalMap ∧
        ∃ e : VL.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
      (∃ (C : VL.left.IdealSheafData) (b : W₂ ⟶ VL),
        C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ VL.hom) ∧
        Disjoint (C.support : Set VL.left) ((rL.left ⁻¹ᵁ U₂) : Set VL.left) ∧
        φlast.symm.toRationalMap = b.left.toRationalMap ∧
        ∃ e : W₂.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) := by
    refine Or.inl ⟨asIso rL, ?_⟩
    rw [hφlastRat]
    congr 1
  -- Generic cast facts, each by substitution on the equality.
  have cast_hom_eq : ∀ {X₁ X₂ : Over 𝐒} (h : X₁ = X₂),
      cast (congrArg (fun X : Scheme.{0} => X ⟶ 𝐒) (congrArg Over.left h))
        X₁.hom = X₂.hom := by
    intro X₁ X₂ h
    subst h
    rfl
  have cast_isOver_eq : ∀ {X₁ X₂ Y₁ Y₂ S : Scheme.{0}} (hX : X₁ = X₂)
      (hY : Y₁ = Y₂) (ψ : X₁.PartialIso Y₁) (f₁ : X₁ ⟶ S) (f₂ : Y₁ ⟶ S),
      (cast (show (X₁.PartialIso Y₁) = (X₂.PartialIso Y₂) from
        congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
          (Prod.ext hX hY : (X₁, Y₁) = (X₂, Y₂))) ψ).IsOver
        (cast (congrArg (fun X : Scheme.{0} => X ⟶ S) hX) f₁)
        (cast (congrArg (fun X : Scheme.{0} => X ⟶ S) hY) f₂) =
        ψ.IsOver f₁ f₂ := by
    intro X₁ X₂ Y₁ Y₂ S hX hY ψ f₁ f₂
    subst hX
    subst hY
    rfl
  have cast_toroidal_eq : ∀ {X₁ X₂ Y₁ Y₂ : Over 𝐒} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      [IsIntegral X₁.left] [IsSeparated X₁.hom] [LocallyOfFiniteType X₁.hom]
      [QuasiCompact X₁.hom] [IsIntegral X₂.left] [IsSeparated X₂.hom]
      [LocallyOfFiniteType X₂.hom] [QuasiCompact X₂.hom]
      [IsIntegral Y₁.left] [IsSeparated Y₁.hom] [LocallyOfFiniteType Y₁.hom]
      [QuasiCompact Y₁.hom] [IsIntegral Y₂.left] [IsSeparated Y₂.hom]
      [LocallyOfFiniteType Y₂.hom] [QuasiCompact Y₂.hom]
      (U₁ : X₁.left.Opens) (U₂ : Y₁.left.Opens)
      (ψ : X₁.left.RationalMap Y₁.left),
      IsToroidalBirationalMap
        (cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hX) U₁)
        (cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hY) U₂)
        (cast (show (X₁.left.RationalMap Y₁.left) =
            (X₂.left.RationalMap Y₂.left) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext (congrArg Over.left hX) (congrArg Over.left hY) :
              (X₁.left, Y₁.left) = (X₂.left, Y₂.left))) ψ) =
        IsToroidalBirationalMap U₁ U₂ ψ := by
    intro X₁ X₂ Y₁ Y₂ hX hY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U₁ U₂ ψ
    subst hX
    subst hY
    rfl
  have cast_class_eq : ∀ {X₁ X₂ Y₁ Y₂ : Over 𝐒} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (ψ : X₁.left.PartialIso Y₁.left) (U₁ : X₁.left.Opens)
      (U₂ : Y₁.left.Opens),
      ((∃ e : X₂ ≅ Y₂,
          (cast (show (X₁.left.PartialIso Y₁.left) =
              (X₂.left.PartialIso Y₂.left) from
            congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
              (Prod.ext (congrArg Over.left hX) (congrArg Over.left hY) :
                (X₁.left, Y₁.left) = (X₂.left, Y₂.left))) ψ).toRationalMap =
            e.hom.left.toRationalMap) ∨
        (∃ (C : Y₂.left.IdealSheafData) (b : X₂ ⟶ Y₂),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Y₂.hom) ∧
          Disjoint (C.support : Set Y₂.left)
            (((cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hY) U₂ :
              Y₂.left.Opens)) : Set Y₂.left) ∧
          (cast (show (X₁.left.PartialIso Y₁.left) =
              (X₂.left.PartialIso Y₂.left) from
            congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
              (Prod.ext (congrArg Over.left hX) (congrArg Over.left hY) :
                (X₁.left, Y₁.left) = (X₂.left, Y₂.left))) ψ).toRationalMap =
            b.left.toRationalMap ∧
          ∃ e : X₂.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
        (∃ (C : X₂.left.IdealSheafData) (b : Y₂ ⟶ X₂),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ X₂.hom) ∧
          Disjoint (C.support : Set X₂.left)
            (((cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hX) U₁ :
              X₂.left.Opens)) : Set X₂.left) ∧
          (cast (show (X₁.left.PartialIso Y₁.left) =
              (X₂.left.PartialIso Y₂.left) from
            congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.PartialIso p.2)
              (Prod.ext (congrArg Over.left hX) (congrArg Over.left hY) :
                (X₁.left, Y₁.left) = (X₂.left, Y₂.left))) ψ).symm.toRationalMap =
            b.left.toRationalMap ∧
          ∃ e : Y₂.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) =
      ((∃ e : X₁ ≅ Y₁, ψ.toRationalMap = e.hom.left.toRationalMap) ∨
        (∃ (C : Y₁.left.IdealSheafData) (b : X₁ ⟶ Y₁),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ Y₁.hom) ∧
          Disjoint (C.support : Set Y₁.left) ((U₂ : Set Y₁.left)) ∧
          ψ.toRationalMap = b.left.toRationalMap ∧
          ∃ e : X₁.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left) ∨
        (∃ (C : X₁.left.IdealSheafData) (b : Y₁ ⟶ X₁),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ X₁.hom) ∧
          Disjoint (C.support : Set X₁.left) ((U₁ : Set X₁.left)) ∧
          ψ.symm.toRationalMap = b.left.toRationalMap ∧
          ∃ e : Y₁.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b.left)) := by
    intro X₁ X₂ Y₁ Y₂ hX hY ψ U₁ U₂
    subst hX
    subst hY
    rfl
  have cast_realizes_eq : ∀ {X₁ X₂ : Over 𝐒} (h : X₁ = X₂)
      [IsIntegral X₁.left] [IsSeparated X₁.hom] [LocallyOfFiniteType X₁.hom]
      [QuasiCompact X₁.hom] [IsIntegral X₂.left] [IsSeparated X₂.hom]
      [LocallyOfFiniteType X₂.hom] [QuasiCompact X₂.hom]
      (g : X₁ ⟶ W₂) (Δ' : (ConeComplex.mk _ hK).Subdivision),
      RealizesSubdivision W₂ X₂ U₂ hK Δ'
        (cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) h) g) =
        RealizesSubdivision W₂ X₁ U₂ hK Δ' g := by
    intro X₁ X₂ h _ _ _ _ _ _ _ _ g Δ'
    subst h
    rfl
  have hEqPre : ∀ {X Y : Over 𝐒} (h : X = Y) (U : Y.left.Opens),
      (eqToHom h).left ⁻¹ᵁ U =
        cast (congrArg (fun Z : Over 𝐒 => Z.left.Opens) h.symm) U := by
    intro X Y h U
    subst h
    ext y
    simp
  have hEqCompRat : ∀ {X Y Z : Over 𝐒} (h : X = Y) (g : Z ⟶ X)
      [g.left.toRationalMap.IsDominant]
      [(eqToHom h).left.toRationalMap.IsDominant],
      (g ≫ eqToHom h).left.toRationalMap =
        cast (show (Z.left.RationalMap X.left) = (Z.left.RationalMap Y.left) from
          congrArg (fun p : Scheme.{0} × Scheme.{0} => p.1.RationalMap p.2)
            (Prod.ext rfl (congrArg Over.left h) :
              (Z.left, X.left) = (Z.left, Y.left))) g.left.toRationalMap := by
    intro X Y Z h g _ _
    subst h
    simp [Scheme.RationalMap.toRationalMap_comp]
  have hφn : ∀ n (hn : n + 1 ≤ ℓ₀),
      ∃ φ : (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left.PartialIso
          (ST (n + 1) hn).1.left,
        φ.IsOver (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.hom
          (ST (n + 1) hn).1.hom ∧
        φ.source = (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.2.2.2.1.left ⁻¹ᵁ U₂ ∧
        φ.target = (ST (n + 1) hn).2.2.2.2.1.left ⁻¹ᵁ U₂ ∧
        (letI := (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.1
         letI := (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.2.1
         letI := (ST (n + 1) hn).2.1
         letI := (ST (n + 1) hn).2.2.1
         IsToroidalBirationalMap
           ((ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.2.2.2.1.left ⁻¹ᵁ U₂)
           ((ST (n + 1) hn).2.2.2.2.1.left ⁻¹ᵁ U₂) φ.toRationalMap) ∧
        ((∃ e : (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1 ≅ (ST (n + 1) hn).1,
            φ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : (ST (n + 1) hn).1.left.IdealSheafData)
              (b : (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1 ⟶ (ST (n + 1) hn).1),
            C.support ≠ ⊤ ∧
            Smooth (C.subschemeι ≫ (ST (n + 1) hn).1.hom) ∧
            Disjoint (C.support : Set (ST (n + 1) hn).1.left)
              (((ST (n + 1) hn).2.2.2.2.1.left ⁻¹ᵁ U₂) :
                Set (ST (n + 1) hn).1.left) ∧
            φ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left ≅ C.blowUp,
              e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left.IdealSheafData)
              (b : (ST (n + 1) hn).1 ⟶ (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1),
            C.support ≠ ⊤ ∧
            Smooth (C.subschemeι ≫ (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.hom) ∧
            Disjoint (C.support : Set (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left)
              (((ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.2.2.2.1.left ⁻¹ᵁ U₂) :
                Set (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left) ∧
            φ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : (ST (n + 1) hn).1.left ≅ C.blowUp,
              e.hom ≫ C.blowUpπ = b.left)) ∧
        (letI := (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.1
         letI := (ST (n + 1) hn).2.1
         letI : φ.toRationalMap.IsDominant :=
           (φ.toPartialMap.isDominant_toRationalMap_iff).2 inferInstance
         φ.toRationalMap.comp (ST (n + 1) hn).2.2.2.2.1.left.toRationalMap =
           (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).2.2.2.2.1.left.toRationalMap) :=
    fun n hn => hstep n hn
  set φn : ∀ n (hn : n + 1 ≤ ℓ₀),
      (ST n (Nat.le_of_lt (Nat.lt_of_succ_le hn))).1.left.PartialIso
        (ST (n + 1) hn).1.left :=
    fun n hn => Classical.choose (hφn n hn) with hφndef
  have hφn_spec := fun n hn => Classical.choose_spec (hφn n hn)
  set V : Fin (ℓ₀ + 2) → Over 𝐒 := fun j =>
    if h : j.val ≤ ℓ₀ then (ST j.val h).1 else W₂ with hVdef
  have hV_of_le : ∀ (j : Fin (ℓ₀ + 2)) (h : j.val ≤ ℓ₀),
      V j = (ST j.val h).1 := by
    intro j h
    rw [hVdef]
    exact dif_pos h
  have hV_of_gt : ∀ (j : Fin (ℓ₀ + 2)) (h : ¬j.val ≤ ℓ₀),
      V j = W₂ := by
    intro j h
    rw [hVdef]
    exact dif_neg h
  have hVcast : ∀ j : Fin (ℓ₀ + 1),
      V j.castSucc = (ST j.val (Nat.le_of_lt_succ j.isLt)).1 :=
    fun j => hV_of_le j.castSucc (Nat.le_of_lt_succ j.isLt)
  have hVsucc_of_lt : ∀ (j : Fin (ℓ₀ + 1)) (h : j.val < ℓ₀),
      V j.succ = (ST (j.val + 1) (Nat.succ_le_of_lt h)).1 := by
    intro j h
    exact hV_of_le j.succ (by simp only [Fin.val_succ]; omega)
  set U : ∀ j, (V j).left.Opens := fun j =>
    if h : j.val ≤ ℓ₀ then
      cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hV_of_le j h).symm)
        ((ST j.val h).2.2.2.2.1.left ⁻¹ᵁ U₂)
    else
      cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hV_of_gt j h).symm) U₂
    with hUdef
  have hU_of_le : ∀ (j : Fin (ℓ₀ + 2)) (h : j.val ≤ ℓ₀),
      U j = cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hV_of_le j h).symm)
        ((ST j.val h).2.2.2.2.1.left ⁻¹ᵁ U₂) := by
    intro j h
    rw [hUdef]
    exact dif_pos h
  have hU_of_gt : ∀ (j : Fin (ℓ₀ + 2)) (h : ¬j.val ≤ ℓ₀),
      U j = cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hV_of_gt j h).symm)
        U₂ := by
    intro j h
    rw [hUdef]
    exact dif_neg h
  have hUcast : ∀ j : Fin (ℓ₀ + 1),
      U j.castSucc =
        cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hVcast j).symm)
          ((ST j.val (Nat.le_of_lt_succ j.isLt)).2.2.2.2.1.left ⁻¹ᵁ U₂) :=
    fun j => hU_of_le j.castSucc (Nat.le_of_lt_succ j.isLt)
  have hUsucc_of_lt : ∀ (j : Fin (ℓ₀ + 1)) (h : j.val < ℓ₀),
      U j.succ =
        cast (congrArg (fun X : Over 𝐒 => X.left.Opens) (hVsucc_of_lt j h).symm)
          ((ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left ⁻¹ᵁ U₂) := by
    intro j h
    exact hU_of_le j.succ (by simp only [Fin.val_succ]; omega)
  set p : ∀ j, W₁.left.RationalMap (V j).left := fun j =>
    if h : j.val ≤ ℓ₀ then
      cast (show (W₁.left.RationalMap (ST j.val h).1.left) =
          (W₁.left.RationalMap (V j).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
          (Prod.ext rfl (congrArg Over.left (hV_of_le j h).symm) :
            (W₁.left, (ST j.val h).1.left) = (W₁.left, (V j).left)))
        ((ST j.val h).2.2.2.2.2.1)
    else
      cast (show (W₁.left.RationalMap W₂.left) =
          (W₁.left.RationalMap (V j).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
          (Prod.ext rfl (congrArg Over.left (hV_of_gt j h).symm) :
            (W₁.left, W₂.left) = (W₁.left, (V j).left)))
        f.left.toRationalMap
    with hpdef
  have hp_of_le : ∀ (j : Fin (ℓ₀ + 2)) (h : j.val ≤ ℓ₀),
      p j = cast (show (W₁.left.RationalMap (ST j.val h).1.left) =
          (W₁.left.RationalMap (V j).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
          (Prod.ext rfl (congrArg Over.left (hV_of_le j h).symm) :
          (W₁.left, (ST j.val h).1.left) = (W₁.left, (V j).left)))
        ((ST j.val h).2.2.2.2.2.1) := by
    intro j h
    rw [hpdef]
    exact dif_pos h
  have hp_of_gt : ∀ (j : Fin (ℓ₀ + 2)) (h : ¬j.val ≤ ℓ₀),
      p j = cast (show (W₁.left.RationalMap W₂.left) =
          (W₁.left.RationalMap (V j).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
          (Prod.ext rfl (congrArg Over.left (hV_of_gt j h).symm) :
          (W₁.left, W₂.left) = (W₁.left, (V j).left)))
        f.left.toRationalMap := by
    intro j h
    rw [hpdef]
    exact dif_neg h
  have hpcast : ∀ j : Fin (ℓ₀ + 1),
      p j.castSucc =
        cast (show (W₁.left.RationalMap (ST j.val (Nat.le_of_lt_succ j.isLt)).1.left) =
            (W₁.left.RationalMap (V j.castSucc).left) from
          congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
            (Prod.ext rfl (congrArg Over.left (hVcast j).symm) :
            (W₁.left, (ST j.val (Nat.le_of_lt_succ j.isLt)).1.left) =
              (W₁.left, (V j.castSucc).left)))
          ((ST j.val (Nat.le_of_lt_succ j.isLt)).2.2.2.2.2.1) :=
    fun j => hp_of_le j.castSucc (Nat.le_of_lt_succ j.isLt)
  have hpsucc_of_lt : ∀ (j : Fin (ℓ₀ + 1)) (h : j.val < ℓ₀),
      p j.succ =
        cast (show (W₁.left.RationalMap (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
            (W₁.left.RationalMap (V j.succ).left) from
          congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.RationalMap q.2)
            (Prod.ext rfl (congrArg Over.left (hVsucc_of_lt j h).symm) :
            (W₁.left, (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
              (W₁.left, (V j.succ).left)))
          ((ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.1) := by
    intro j h
    exact hp_of_le j.succ (by simp only [Fin.val_succ]; omega)
  set r : ∀ j, V j ⟶ W₂ := fun j =>
    if h : j.val ≤ ℓ₀ then
      cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) (hV_of_le j h).symm)
        ((ST j.val h).2.2.2.2.1)
    else
      cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) (hV_of_gt j h).symm) (𝟙 W₂)
    with hrdef
  have hr_of_le : ∀ (j : Fin (ℓ₀ + 2)) (h : j.val ≤ ℓ₀),
      r j = cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) (hV_of_le j h).symm)
        ((ST j.val h).2.2.2.2.1) := by
    intro j h
    rw [hrdef]
    exact dif_pos h
  have hr_of_gt : ∀ (j : Fin (ℓ₀ + 2)) (h : ¬j.val ≤ ℓ₀),
      r j = cast (congrArg (fun X : Over 𝐒 => X ⟶ W₂) (hV_of_gt j h).symm)
        (𝟙 W₂) := by
    intro j h
    rw [hrdef]
    exact dif_neg h
  have hVLcast : ∀ (j : Fin (ℓ₀ + 1)) (h : ¬j.val < ℓ₀),
      VL.left = (V j.castSucc).left := by
    intro j h
    have hjj : j = Fin.last ℓ₀ :=
      Fin.eq_of_val_eq (by simp only [Fin.val_last]; have h2 := j.isLt; omega)
    subst hjj
    exact congrArg Over.left (hVcast (Fin.last ℓ₀)).symm
  have hVWsucc : ∀ (j : Fin (ℓ₀ + 1)) (h : ¬j.val < ℓ₀),
      W₂.left = (V j.succ).left := by
    intro j h
    rw [hV_of_gt j.succ (by simp only [Fin.val_succ]; have := j.isLt; omega)]
  set φ : ∀ j : Fin (ℓ₀ + 1), (V j.castSucc).left.PartialIso (V j.succ).left :=
    fun j =>
    if h : j.val < ℓ₀ then
      cast (show ((ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).1.left.PartialIso
            (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
          ((V j.castSucc).left.PartialIso (V j.succ).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.PartialIso q.2)
          (Prod.ext (congrArg Over.left (hVcast j).symm)
            (congrArg Over.left (hVsucc_of_lt j h).symm) :
            ((ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).1.left,
              (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
              ((V j.castSucc).left, (V j.succ).left)))
        (φn j.val (Nat.succ_le_of_lt h))
    else
      cast (show (VL.left.PartialIso W₂.left) =
          ((V j.castSucc).left.PartialIso (V j.succ).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.PartialIso q.2)
          (Prod.ext (hVLcast j h) (hVWsucc j h) :
            (VL.left, W₂.left) = ((V j.castSucc).left, (V j.succ).left)))
        φlast
    with hφdef
  have hφ_of_lt : ∀ (j : Fin (ℓ₀ + 1)) (h : j.val < ℓ₀),
      φ j = cast (show ((ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).1.left.PartialIso
            (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
          ((V j.castSucc).left.PartialIso (V j.succ).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.PartialIso q.2)
          (Prod.ext (congrArg Over.left (hVcast j).symm)
            (congrArg Over.left (hVsucc_of_lt j h).symm) :
            ((ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).1.left,
              (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.left) =
              ((V j.castSucc).left, (V j.succ).left)))
        (φn j.val (Nat.succ_le_of_lt h)) := by
    intro j h
    rw [hφdef]
    exact dif_pos h
  have hφ_of_last : ∀ (j : Fin (ℓ₀ + 1)) (h : ¬j.val < ℓ₀),
      φ j = cast (show (VL.left.PartialIso W₂.left) =
          ((V j.castSucc).left.PartialIso (V j.succ).left) from
        congrArg (fun q : Scheme.{0} × Scheme.{0} => q.1.PartialIso q.2)
          (Prod.ext (hVLcast j h) (hVWsucc j h) :
            (VL.left, W₂.left) = ((V j.castSucc).left, (V j.succ).left)))
        φlast := by
    intro j h
    rw [hφdef]
    exact dif_neg h
  have hInt : ∀ j, IsIntegral (V j).left := by
    intro j
    by_cases h : j.val ≤ ℓ₀
    · rw [hV_of_le j h]
      exact (ST j.val h).2.1
    · rw [hV_of_gt j h]
      infer_instance
  have hProp : ∀ j, IsProper (V j).hom := by
    intro j
    by_cases h : j.val ≤ ℓ₀
    · rw [hV_of_le j h]
      exact (ST j.val h).2.2.1
    · rw [hV_of_gt j h]
      infer_instance
  have hSm : ∀ j, Smooth (V j).hom := by
    intro j
    by_cases h : j.val ≤ ℓ₀
    · rw [hV_of_le j h]
      exact (ST j.val h).2.2.2.1
    · rw [hV_of_gt j h]
      infer_instance
  have hDom : ∀ j, (p j).IsDominant := by
    intro j
    by_cases h : j.val ≤ ℓ₀
    · rw [hp_of_le j h]
      haveI := (ST j.val h).2.2.2.2.2.2.1
      exact cast_ratMap_dominant rfl (congrArg Over.left (hV_of_le j h).symm) _
    · rw [hp_of_gt j h]
      exact cast_ratMap_dominant rfl (congrArg Over.left (hV_of_gt j h).symm) _
  have hp0 : (ST (0 : Fin (ℓ₀ + 2)).val (Nat.zero_le ℓ₀)).2.2.2.2.2.1 =
      Scheme.RationalMap.id W₁.left := rfl
  refine ⟨ℓ₀ + 1, by omega, V, hInt, hProp, hSm, U,
    hV_of_le 0 (Nat.zero_le ℓ₀),
    hV_of_gt (Fin.last (ℓ₀ + 1)) (by simp), φ, p, hDom,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j.val ≤ ℓ₀
    · haveI := (ST j.val h).2.1
      haveI := (ST j.val h).2.2.1
      haveI : IsSeparated (ST j.val h).1.hom := inferInstance
      haveI : LocallyOfFiniteType (ST j.val h).1.hom := inferInstance
      haveI : QuasiCompact (ST j.val h).1.hom := inferInstance
      haveI := hInt j
      haveI := hProp j
      haveI : IsSeparated (V j).hom := inferInstance
      haveI : LocallyOfFiniteType (V j).hom := inferInstance
      haveI : QuasiCompact (V j).hom := inferInstance
      exact cast_isToroidalEmbedding (hV_of_le j h).symm _ _ (hU_of_le j h)
        (ST j.val h).2.2.2.2.2.2.2.2.1
    · haveI := hInt j
      haveI := hProp j
      haveI : IsSeparated (V j).hom := inferInstance
      haveI : LocallyOfFiniteType (V j).hom := inferInstance
      haveI : QuasiCompact (V j).hom := inferInstance
      exact cast_isToroidalEmbedding (hV_of_gt j h).symm _ _ (hU_of_gt j h)
        hns2.1
  · have hpre0 : (ST (0 : Fin (ℓ₀ + 2)).val
        (Nat.zero_le ℓ₀)).2.2.2.2.1.left ⁻¹ᵁ U₂ = U₁ :=
      (toroidalMorphism_preimage_eq U₁ U₂ f hf).symm
    calc U 0 = cast (congrArg (fun X : Over 𝐒 => X.left.Opens)
          (hV_of_le 0 (Nat.zero_le ℓ₀)).symm)
          ((ST (0 : Fin (ℓ₀ + 2)).val
            (Nat.zero_le ℓ₀)).2.2.2.2.1.left ⁻¹ᵁ U₂) :=
        hU_of_le 0 (Nat.zero_le ℓ₀)
      _ = cast (congrArg (fun X : Over 𝐒 => X.left.Opens)
          (hV_of_le 0 (Nat.zero_le ℓ₀)).symm) U₁ := by simp only [hpre0]
      _ = (eqToHom (hV_of_le 0 (Nat.zero_le ℓ₀))).left ⁻¹ᵁ U₁ :=
        (hEqPre (hV_of_le 0 (Nat.zero_le ℓ₀)) U₁).symm
  · calc U (Fin.last (ℓ₀ + 1)) =
        cast (congrArg (fun X : Over 𝐒 => X.left.Opens)
          (hV_of_gt (Fin.last (ℓ₀ + 1)) (by simp)).symm) U₂ :=
        hU_of_gt (Fin.last (ℓ₀ + 1)) (by simp)
      _ = (eqToHom (hV_of_gt (Fin.last (ℓ₀ + 1)) (by simp))).left ⁻¹ᵁ U₂ :=
        (hEqPre (hV_of_gt (Fin.last (ℓ₀ + 1)) (by simp)) U₂).symm
  · rw [hp_of_le 0 (Nat.zero_le ℓ₀), cast_eqToHom_rat]
    simp only [hp0]
    rfl
  · rw [hp_of_gt (Fin.last (ℓ₀ + 1)) (by simp), hEqCompRat]
  · intro j
    by_cases h : j.val < ℓ₀
    · obtain ⟨-, -, -, -, -, hcomp6⟩ := hφn_spec j.val (Nat.succ_le_of_lt h)
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.1
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.1
      haveI : (φn j.val (Nat.succ_le_of_lt h)).toRationalMap.IsDominant := by
        apply ((φn j.val (Nat.succ_le_of_lt h)).toPartialMap.isDominant_toRationalMap_iff).2
        change IsDominant ((φn j.val (Nat.succ_le_of_lt h)).iso.hom ≫
          (φn j.val (Nat.succ_le_of_lt h)).target.ι)
        have h_iso : IsDominant (φn j.val (Nat.succ_le_of_lt h)).iso.hom := by
          infer_instance
        have h_target : IsDominant (φn j.val (Nat.succ_le_of_lt h)).target.ι :=
          Opens.isDominant_ι (φn j.val (Nat.succ_le_of_lt h)).dense_target
        infer_instance
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.2.1
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.2.2.2.2.2.1
      have hcomp6' : (φn j.val (Nat.succ_le_of_lt h)).toRationalMap.comp
            (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left.toRationalMap =
          (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
            (Nat.succ_le_of_lt h)))).2.2.2.2.1.left.toRationalMap := hcomp6
      have hinv' : (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.1.comp
            (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left.toRationalMap =
          f.left.toRationalMap :=
        (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.2.2.2.2
      have hinv : (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
            (Nat.succ_le_of_lt h)))).2.2.2.2.2.1.comp
            (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).2.2.2.2.1.left.toRationalMap =
          f.left.toRationalMap :=
        (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
          (Nat.succ_le_of_lt h)))).2.2.2.2.2.2.2.2.2
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.1
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.1
      haveI : IsSeparated (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      haveI : LocallyOfFiniteType (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      haveI : QuasiCompact (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      have hreal' : RealizesSubdivision W₂
          (ST (j.val + 1) (Nat.succ_le_of_lt h)).1 U₂ hK
          (Γ ⟨j.val + 1, by have := j.isLt; omega⟩)
          (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1 :=
        (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.2.2.1
      obtain ⟨i, -, hi⟩ := hreal'.birational
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.2.2.2.2.2.1
      haveI : (φn j.val (Nat.succ_le_of_lt h)).toRationalMap.IsDominant := by
        apply ((φn j.val (Nat.succ_le_of_lt h)).toPartialMap.isDominant_toRationalMap_iff).2
        change IsDominant ((φn j.val (Nat.succ_le_of_lt h)).iso.hom ≫
          (φn j.val (Nat.succ_le_of_lt h)).target.ι)
        have h_iso : IsDominant (φn j.val (Nat.succ_le_of_lt h)).iso.hom := by
          infer_instance
        have h_target : IsDominant (φn j.val (Nat.succ_le_of_lt h)).target.ι :=
          Opens.isDominant_ι (φn j.val (Nat.succ_le_of_lt h)).dense_target
        infer_instance
      have hpstep : (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.2.1 =
          (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
            (Nat.succ_le_of_lt h)))).2.2.2.2.2.1.comp
            (φn j.val (Nat.succ_le_of_lt h)).toRationalMap := by
        apply ratMap_eq_of_comp i
        rw [← hi, Scheme.RationalMap.comp_assoc, hcomp6']
        exact hinv'.trans hinv.symm
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.1
      haveI := cast_ratMap_dominant rfl (congrArg Over.left (hVcast j).symm)
        ((ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
          (Nat.succ_le_of_lt h)))).2.2.2.2.2.1)
      haveI := cast_ratMap_dominant (congrArg Over.left (hVcast j).symm)
        (congrArg Over.left (hVsucc_of_lt j h).symm)
        ((φn j.val (Nat.succ_le_of_lt h)).toRationalMap)
      haveI := hInt j.castSucc
      haveI := hInt j.succ
      simp only [hpcast j]
      rw [hpsucc_of_lt j h, hφ_of_lt j h,
        cast_partialIso_rat (congrArg Over.left (hVcast j).symm)
          (congrArg Over.left (hVsucc_of_lt j h).symm)
          (φn j.val (Nat.succ_le_of_lt h)),
        cast_ratMap_comp rfl (congrArg Over.left (hVcast j).symm)
          (congrArg Over.left (hVsucc_of_lt j h).symm) _ _]
      simp only [hpstep]
    · have hjj : j = Fin.last ℓ₀ :=
        Fin.eq_of_val_eq (by simp only [Fin.val_last]; have h2 := j.isLt; omega)
      subst hjj
      haveI := (ST (Fin.last ℓ₀).val
        (Nat.le_of_lt_succ (Fin.last ℓ₀).isLt)).2.1
      haveI := (ST (Fin.last ℓ₀).val
        (Nat.le_of_lt_succ (Fin.last ℓ₀).isLt)).2.2.2.2.2.2.1
      haveI : φlast.toRationalMap.IsDominant := by
        apply (φlast.toPartialMap.isDominant_toRationalMap_iff).2
        change IsDominant (φlast.iso.hom ≫ φlast.target.ι)
        have h_iso : IsDominant φlast.iso.hom := by infer_instance
        have h_target : IsDominant φlast.target.ι :=
          Opens.isDominant_ι φlast.dense_target
        infer_instance
      haveI := cast_ratMap_dominant rfl
        (congrArg Over.left (hVcast (Fin.last ℓ₀)).symm)
        ((ST (Fin.last ℓ₀).val
          (Nat.le_of_lt_succ (Fin.last ℓ₀).isLt)).2.2.2.2.2.1)
      haveI := cast_ratMap_dominant (hVLcast (Fin.last ℓ₀) h)
        (hVWsucc (Fin.last ℓ₀) h) (φlast.toRationalMap)
      have hpL : (ST (Fin.last ℓ₀).val
          (Nat.le_of_lt_succ (Fin.last ℓ₀).isLt)).2.2.2.2.2.1 = pL := rfl
      haveI := hInt (Fin.last ℓ₀).castSucc
      haveI := hInt (Fin.last ℓ₀).succ
      simp only [hpcast (Fin.last ℓ₀)]
      rw [hφ_of_last (Fin.last ℓ₀) h,
        hp_of_gt (Fin.last ℓ₀).succ
          (by simp only [Fin.val_succ]; have h2 := (Fin.last ℓ₀).isLt; omega),
        cast_partialIso_rat (hVLcast (Fin.last ℓ₀) h) (hVWsucc (Fin.last ℓ₀) h)
          φlast,
        cast_ratMap_comp rfl (congrArg Over.left (hVcast (Fin.last ℓ₀)).symm)
          (hVWsucc (Fin.last ℓ₀) h) _ _]
      simp only [hφlastRat, hpL, hinvL]
  · intro j
    by_cases h : j.val < ℓ₀
    · obtain ⟨hover, hsrc, htgt, htor, hclass, -⟩ :=
        hφn_spec j.val (Nat.succ_le_of_lt h)
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.1
      haveI := (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.succ_le_of_lt h)))).2.2.1
      haveI : IsSeparated (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
          (Nat.succ_le_of_lt h)))).1.hom := inferInstance
      haveI : LocallyOfFiniteType (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
          (Nat.succ_le_of_lt h)))).1.hom := inferInstance
      haveI : QuasiCompact (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
          (Nat.succ_le_of_lt h)))).1.hom := inferInstance
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.1
      haveI := (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.1
      haveI : IsSeparated (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      haveI : LocallyOfFiniteType (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      haveI : QuasiCompact (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom :=
        inferInstance
      haveI := hInt j.castSucc
      haveI := hProp j.castSucc
      haveI : IsSeparated (V j.castSucc).hom := inferInstance
      haveI : LocallyOfFiniteType (V j.castSucc).hom := inferInstance
      haveI : QuasiCompact (V j.castSucc).hom := inferInstance
      haveI := hInt j.succ
      haveI := hProp j.succ
      haveI : IsSeparated (V j.succ).hom := inferInstance
      haveI : LocallyOfFiniteType (V j.succ).hom := inferInstance
      haveI : QuasiCompact (V j.succ).hom := inferInstance
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hφ_of_lt j h, ← cast_hom_eq (hVcast j).symm,
          ← cast_hom_eq (hVsucc_of_lt j h).symm]
        exact (cast_isOver_eq (congrArg Over.left (hVcast j).symm)
          (congrArg Over.left (hVsucc_of_lt j h).symm)
          (φn j.val (Nat.succ_le_of_lt h))
          (ST j.val (Nat.le_of_lt_succ j.isLt)).1.hom
          (ST (j.val + 1) (Nat.succ_le_of_lt h)).1.hom).symm ▸ hover
      · have hsrc' : (φn j.val (Nat.succ_le_of_lt h)).source =
            (ST j.val (Nat.le_of_lt (Nat.lt_of_succ_le
              (Nat.succ_le_of_lt h)))).2.2.2.2.1.left ⁻¹ᵁ U₂ := hsrc
        rw [hφ_of_lt j h,
          cast_partialIso_source (congrArg Over.left (hVcast j).symm)
            (congrArg Over.left (hVsucc_of_lt j h).symm)
            (φn j.val (Nat.succ_le_of_lt h)), hsrc', hUcast j]
      · have htgt' : (φn j.val (Nat.succ_le_of_lt h)).target =
            (ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left ⁻¹ᵁ U₂ := htgt
        rw [hφ_of_lt j h,
          cast_partialIso_target (congrArg Over.left (hVcast j).symm)
            (congrArg Over.left (hVsucc_of_lt j h).symm)
            (φn j.val (Nat.succ_le_of_lt h)), htgt', hUsucc_of_lt j h]
      · have hrat := cast_partialIso_rat (congrArg Over.left (hVcast j).symm)
          (congrArg Over.left (hVsucc_of_lt j h).symm)
          (φn j.val (Nat.succ_le_of_lt h))
        rw [hφ_of_lt j h, hrat, hUcast j, hUsucc_of_lt j h]
        exact (cast_toroidal_eq (hVcast j).symm (hVsucc_of_lt j h).symm
          ((ST j.val (Nat.le_of_lt_succ j.isLt)).2.2.2.2.1.left ⁻¹ᵁ U₂)
          ((ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left ⁻¹ᵁ U₂)
          ((φn j.val (Nat.succ_le_of_lt h)).toRationalMap)).symm ▸ htor
      · rw [hφ_of_lt j h, hUcast j, hUsucc_of_lt j h]
        exact (cast_class_eq (hVcast j).symm (hVsucc_of_lt j h).symm
          (φn j.val (Nat.succ_le_of_lt h))
          ((ST j.val (Nat.le_of_lt_succ j.isLt)).2.2.2.2.1.left ⁻¹ᵁ U₂)
          ((ST (j.val + 1) (Nat.succ_le_of_lt h)).2.2.2.2.1.left ⁻¹ᵁ U₂)).symm ▸
          hclass
    · have hjj : j = Fin.last ℓ₀ :=
        Fin.eq_of_val_eq (by simp only [Fin.val_last]; have h2 := j.isLt; omega)
      subst hjj
      have hXVL : VL = V (Fin.last ℓ₀).castSucc :=
        (hVcast (Fin.last ℓ₀)).symm
      have hYVL : W₂ = V (Fin.last ℓ₀).succ := by
        rw [hV_of_gt (Fin.last ℓ₀).succ
          (by simp only [Fin.val_succ]; have h2 := (Fin.last ℓ₀).isLt; omega)]
      have hrL' : (ST (Fin.last ℓ₀).val
          (Nat.le_of_lt_succ (Fin.last ℓ₀).isLt)).2.2.2.2.1 = rL := rfl
      have hUcastL : U (Fin.last ℓ₀).castSucc =
          cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hXVL)
            (rL.left ⁻¹ᵁ U₂) := by
        rw [hUcast (Fin.last ℓ₀), hrL']
      have hUsuccL : U (Fin.last ℓ₀).succ =
          cast (congrArg (fun X : Over 𝐒 => X.left.Opens) hYVL) U₂ := by
        rw [hU_of_gt (Fin.last ℓ₀).succ
          (by simp only [Fin.val_succ]; have h2 := (Fin.last ℓ₀).isLt; omega)]
      haveI := hInt (Fin.last ℓ₀).castSucc
      haveI := hProp (Fin.last ℓ₀).castSucc
      haveI : IsSeparated (V (Fin.last ℓ₀).castSucc).hom := inferInstance
      haveI : LocallyOfFiniteType (V (Fin.last ℓ₀).castSucc).hom := inferInstance
      haveI : QuasiCompact (V (Fin.last ℓ₀).castSucc).hom := inferInstance
      haveI := hInt (Fin.last ℓ₀).succ
      haveI := hProp (Fin.last ℓ₀).succ
      haveI : IsSeparated (V (Fin.last ℓ₀).succ).hom := inferInstance
      haveI : LocallyOfFiniteType (V (Fin.last ℓ₀).succ).hom := inferInstance
      haveI : QuasiCompact (V (Fin.last ℓ₀).succ).hom := inferInstance
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hφ_of_last (Fin.last ℓ₀) h, ← cast_hom_eq hXVL,
          ← cast_hom_eq hYVL]
        exact (cast_isOver_eq (congrArg Over.left hXVL)
          (congrArg Over.left hYVL) φlast VL.hom W₂.hom).symm ▸ hφlastOver
      · rw [hφ_of_last (Fin.last ℓ₀) h,
          cast_partialIso_source (hVLcast (Fin.last ℓ₀) h)
            (hVWsucc (Fin.last ℓ₀) h) φlast, hUcastL]
      · rw [hφ_of_last (Fin.last ℓ₀) h,
          cast_partialIso_target (hVLcast (Fin.last ℓ₀) h)
            (hVWsucc (Fin.last ℓ₀) h) φlast, hUsuccL]
      · have hrat := cast_partialIso_rat (hVLcast (Fin.last ℓ₀) h)
          (hVWsucc (Fin.last ℓ₀) h) φlast
        rw [hφ_of_last (Fin.last ℓ₀) h, hrat, hUcastL, hUsuccL]
        exact (cast_toroidal_eq hXVL hYVL (rL.left ⁻¹ᵁ U₂) U₂
          φlast.toRationalMap).symm ▸ hφlastTor
      · rw [hφ_of_last (Fin.last ℓ₀) h, hUcastL, hUsuccL]
        exact (cast_class_eq hXVL hYVL φlast (rL.left ⁻¹ᵁ U₂) U₂).symm ▸
          hφlastClass
  · refine ⟨r, ?_, ?_⟩
    · intro j
      by_cases h : j.val ≤ ℓ₀
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        haveI := (ST j.val h).2.1
        haveI := (ST j.val h).2.2.1
        haveI : IsSeparated (ST j.val h).1.hom := inferInstance
        haveI : LocallyOfFiniteType (ST j.val h).1.hom := inferInstance
        haveI : QuasiCompact (ST j.val h).1.hom := inferInstance
        haveI := hInt j
        haveI := hProp j
        haveI : IsSeparated (V j).hom := inferInstance
        haveI : LocallyOfFiniteType (V j).hom := inferInstance
        haveI : QuasiCompact (V j).hom := inferInstance
        rw [hr_of_le j h, cast_realizes_eq (hV_of_le j h).symm]
        exact (ST j.val h).2.2.2.2.2.2.2.1
      · refine ⟨Fin.last ℓ₀, ?_⟩
        haveI := hInt j
        haveI := hProp j
        haveI : IsSeparated (V j).hom := inferInstance
        haveI : LocallyOfFiniteType (V j).hom := inferInstance
        haveI : QuasiCompact (V j).hom := inferInstance
        rw [hr_of_gt j h, cast_realizes_eq (hV_of_gt j h).symm]
        exact htriv_id
    · intro j
      by_cases h : j.val ≤ ℓ₀
      · haveI := (ST j.val h).2.1
        haveI := (ST j.val h).2.2.1
        haveI : IsSeparated (ST j.val h).1.hom := inferInstance
        haveI : LocallyOfFiniteType (ST j.val h).1.hom := inferInstance
        haveI : QuasiCompact (ST j.val h).1.hom := inferInstance
        haveI := (ST j.val h).2.2.2.2.2.2.1
        haveI : (ST j.val h).2.2.2.2.1.left.toRationalMap.IsDominant := by
          have hrS : RealizesSubdivision W₂ (ST j.val h).1 U₂ hK
              (Γ ⟨j.val, by omega⟩) (ST j.val h).2.2.2.2.1 :=
            (ST j.val h).2.2.2.2.2.2.2.1
          obtain ⟨i, -, hi⟩ := hrS.birational
          rw [hi]
          apply (i.toPartialMap.isDominant_toRationalMap_iff).2
          change IsDominant (i.iso.hom ≫ i.target.ι)
          have h_iso : IsDominant i.iso.hom := by infer_instance
          have h_target : IsDominant i.target.ι :=
            Opens.isDominant_ι i.dense_target
          infer_instance
        haveI := cast_ratMap_dominant rfl (congrArg Over.left (hV_of_le j h).symm)
          ((ST j.val h).2.2.2.2.2.1)
        haveI := cast_ratMap_dominant (congrArg Over.left (hV_of_le j h).symm) rfl
          ((ST j.val h).2.2.2.2.1.left.toRationalMap)
        haveI := hInt j
        simp only [hp_of_le j h, hr_of_le j h]
        rw [cast_morphism_rat (hV_of_le j h).symm ((ST j.val h).2.2.2.2.1),
          cast_ratMap_comp rfl (congrArg Over.left (hV_of_le j h).symm) rfl _ _]
        simp only [(ST j.val h).2.2.2.2.2.2.2.2.2]
        rfl
      · haveI := hInt j
        haveI := cast_ratMap_dominant rfl (congrArg Over.left (hV_of_gt j h).symm)
          f.left.toRationalMap
        haveI := cast_ratMap_dominant (congrArg Over.left (hV_of_gt j h).symm) rfl
          ((Over.Hom.left (𝟙 W₂)).toRationalMap)
        simp only [hp_of_gt j h, hr_of_gt j h]
        rw [cast_morphism_rat (hV_of_gt j h).symm (𝟙 W₂),
          cast_ratMap_comp rfl (congrArg Over.left (hV_of_gt j h).symm) rfl _ _]
        simp only [show (Over.Hom.left (𝟙 W₂)).toRationalMap =
            Scheme.RationalMap.id W₂.left from rfl,
          Scheme.RationalMap.comp_id]
        rfl

end HodgeAtoms
