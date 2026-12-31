module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_differential
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.augmentation_comparison
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_relations
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.column_quasi_iso
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.GroupTheory.Complement
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

universe u

section SignedRows

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

private abbrev DolbeaultSheaves (Y : Type u) [TopologicalSpace Y] :=
  Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)

private noncomputable abbrev signedHorizontal (p q : ℕ) :
    (dolbeaultSheafComplex (E := E) Y p).X q ⟶
      (dolbeaultSheafComplex (E := E) Y (p + 1)).X q :=
  (-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential (E := E) Y p q

/-- A row of the Dolbeault bicomplex in outer antiholomorphic degree `q`. -/
private noncomputable def dolbeaultSignedRow (q : ℕ) : CochainComplex (DolbeaultSheaves Y) ℕ :=
  CochainComplex.of (fun p => (dolbeaultSheafComplex (E := E) Y p).X q)
    (fun p => signedHorizontal (E := E) Y p q) fun p => by
    dsimp only [signedHorizontal]
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      (HodgeAtoms.dolbeaultSheafHorizontalRelations (E := E) Y p q).1]
    simp only [zsmul_zero]

/-- The actual adjacent Dolbeault column differential gives a map of signed rows. -/
private noncomputable def dolbeaultSignedVertical (q : ℕ) :
    dolbeaultSignedRow (E := E) Y q ⟶ dolbeaultSignedRow (E := E) Y (q + 1) := by
  refine CochainComplex.ofHom (fun p => (dolbeaultSheafComplex (E := E) Y p).d q (q + 1)) ?_
  intro p
  change CochainComplex.of.d (fun a => (dolbeaultSheafComplex (E := E) Y a).X q)
      (fun a => signedHorizontal (E := E) Y a q) p (p + 1) ≫
      (dolbeaultSheafComplex (E := E) Y (p + 1)).d q (q + 1) =
    (dolbeaultSheafComplex (E := E) Y p).d q (q + 1) ≫
      CochainComplex.of.d (fun a => (dolbeaultSheafComplex (E := E) Y a).X (q + 1))
        (fun a => signedHorizontal (E := E) Y a (q + 1)) p (p + 1)
  rw [CochainComplex.of_d, CochainComplex.of_d]
  dsimp only [signedHorizontal]
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    (HodgeAtoms.dolbeaultSheafHorizontalRelations (E := E) Y p q).2]
  simp only [pow_succ, mul_neg, mul_one, neg_zsmul, zsmul_neg, neg_neg]

/-- The smooth Dolbeault bicomplex built from the existing column objects and the published
holomorphic differential. The outer index is antiholomorphic degree. -/
private noncomputable def dolbeaultSignedBicomplex :
    HomologicalComplex₂ (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ))
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (dolbeaultSignedRow (E := E) Y) (dolbeaultSignedVertical (E := E) Y)
    (fun q => by
      apply HomologicalComplex.hom_ext
      intro p
      change (dolbeaultSheafComplex (E := E) Y p).d q (q + 1) ≫
        (dolbeaultSheafComplex (E := E) Y p).d (q + 1) (q + 1 + 1) = 0
      exact (dolbeaultSheafComplex (E := E) Y p).d_comp_d _ _ _)

end SignedRows

private noncomputable abbrev dolbeaultForget (X : Over (Spec (CommRingCat.of ℂ))) :=
  sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})

section Coaugmentation

variable (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]

private noncomputable abbrev dolbeaultAdditiveColumn (p : ℕ) :=
  ((dolbeaultForget X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (dolbeaultSheafComplex (E := Fin d → ℂ) (ComplexPoint X) p)

/-- Apply the same sheafwise scalar forgetful functor in both complex directions. -/
private noncomputable def signedAdditiveBicomplex :
    HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)))
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (((dolbeaultForget X).mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (dolbeaultSignedBicomplex (E := Fin d → ℂ) (ComplexPoint X))

private theorem signedAdditiveBicomplex_vertical (q p : ℕ) :
    ((signedAdditiveBicomplex X d).d q (q + 1)).f p =
      (dolbeaultAdditiveColumn X d p).d q (q + 1) := by
  change (dolbeaultForget X).map
      ((CochainComplex.of.d (dolbeaultSignedRow (E := Fin d → ℂ) (ComplexPoint X))
        (dolbeaultSignedVertical (E := Fin d → ℂ) (ComplexPoint X)) q (q + 1)).f p) = _
  rw [CochainComplex.of_d]; rfl

private theorem signedAdditiveBicomplex_horizontal (p q : ℕ) :
    ((signedAdditiveBicomplex X d).X q).d p (p + 1) =
      (dolbeaultForget X).map
        ((-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ)
          (ComplexPoint X) p q) := by
  change (dolbeaultForget X).map
      (CochainComplex.of.d
        (fun a => (dolbeaultSheafComplex (E := Fin d → ℂ) (ComplexPoint X) a).X q)
        (fun a => signedHorizontal (E := Fin d → ℂ) (ComplexPoint X) a q) p (p + 1)) = _
  rw [CochainComplex.of_d]

/-- The coaugmented row at fixed holomorphic degree is the existing additive Dolbeault column. -/
private noncomputable def signedAdditiveBicomplex_columnIso (p : ℕ) :
    ((HomologicalComplex.eval
      (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) (ComplexShape.up ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (signedAdditiveBicomplex X d) ≅
      dolbeaultAdditiveColumn X d p := by
  refine HomologicalComplex.Hom.isoOfComponents (fun q => Iso.refl _) ?_
  intro q r hr
  have hr' : q + 1 = r := by simpa only [ComplexShape.up_Rel] using hr
  subst r
  change 𝟙 _ ≫ (dolbeaultAdditiveColumn X d p).d q (q + 1) =
    ((signedAdditiveBicomplex X d).d q (q + 1)).f p ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, signedAdditiveBicomplex_vertical]

private theorem signedAdditiveBicomplex_columnIso_hom_f (p q : ℕ) :
    (signedAdditiveBicomplex_columnIso X d p).hom.f q = 𝟙 _ := rfl

/-- The sectionwise horizontal equation of the normalized augmentation as a sheaf equation. -/
private theorem holomorphicAugmentation_commutes
    (α : ∀ a, holomorphicDeRhamSheaf X d a ⟶
      (dolbeaultForget X).obj ((dolbeaultSheafComplex (E := Fin d → ℂ) (ComplexPoint X) a).X 0))
    (hHorizontal : ∀ a (U : Opens (TopCat.of (ComplexPoint X)))
      (s : (holomorphicDeRhamSheaf X d a).obj.obj (op U)),
      ((α (a + 1)).hom.app (op U)
        ((holomorphicDeRhamSheafDifferential X d a).hom.app (op U) s)).val =
        (ofComplexManifold (Fin d → ℂ) U).del ((α a).hom.app (op U) s).val)
    (p : ℕ) :
    holomorphicDeRhamSheafDifferential X d p ≫ α (p + 1) =
      α p ≫ (dolbeaultForget X).map
        (dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) (ComplexPoint X) p 0) := by
  apply Sheaf.hom_ext
  ext U s
  have hApp : (dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ)
      (ComplexPoint X) p 0).hom.app U =
        ModuleCat.ofHom (dolbeaultHorizontalOnOpen (E := Fin d → ℂ) (ComplexPoint X) U.unop p 0) :=
    eq_of_heq (dolbeaultSheafHorizontalDifferential_app
      (E := Fin d → ℂ) (ComplexPoint X) U.unop p 0)
  change (α (p + 1)).hom.app U ((holomorphicDeRhamSheafDifferential X d p).hom.app U s) =
      (dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ)
        (ComplexPoint X) p 0).hom.app U ((α p).hom.app U s)
  rw [hApp]
  apply Subtype.ext
  change ((α (p + 1)).hom.app U ((holomorphicDeRhamSheafDifferential X d p).hom.app U s)).val =
    (dolbeaultHorizontalOnOpen (E := Fin d → ℂ) (ComplexPoint X) U.unop p 0
      ((α p).hom.app U s)).val
  have hOnOpen := dolbeaultHorizontalOnOpen_apply
    (E := Fin d → ℂ) (ComplexPoint X) U.unop p 0 ((α p).hom.app U s)
  change
    (dolbeaultHorizontalOnOpen (E := Fin d → ℂ) (ComplexPoint X) U.unop p 0
      ((α p).hom.app U s)).val =
      (ofComplexManifold (Fin d → ℂ) U.unop).del ((α p).hom.app U s).val at hOnOpen
  exact (hHorizontal p U.unop s).trans hOnOpen.symm

/-- The row component maps to the supplied column coaugmentation under the canonical iso. -/
private theorem signedAdditiveBicomplex_rowCoaugmentation_comp_columnIso
    (η : holomorphicDeRhamComplex X d ⟶ (signedAdditiveBicomplex X d).X 0)
    (hη : η ≫ (signedAdditiveBicomplex X d).d 0 1 = 0) (p : ℕ)
    (α : holomorphicDeRhamSheaf X d p ⟶ (dolbeaultAdditiveColumn X d p).X 0)
    (hα : α ≫ (dolbeaultAdditiveColumn X d p).d 0 1 = 0)
    (hAt : η.f p = α) :
    (signedAdditiveBicomplex X d).rowCoaugmentation η hη p ≫
        (signedAdditiveBicomplex_columnIso X d p).hom =
      (CochainComplex.fromSingle₀Equiv (dolbeaultAdditiveColumn X d p)
        (holomorphicDeRhamSheaf X d p)).symm ⟨α, hα⟩ := by
  apply HomologicalComplex.from_single_hom_ext
  let L := dolbeaultAdditiveColumn X d p
  let A := holomorphicDeRhamSheaf X d p
  let v : A ⟶ L.X 0 := ((signedAdditiveBicomplex X d).rowCoaugmentation η hη p).f 0
  let g : L.X 0 ⟶ L.X 0 := (signedAdditiveBicomplex_columnIso X d p).hom.f 0
  let w : A ⟶ L.X 0 := ((CochainComplex.fromSingle₀Equiv L A).symm ⟨α, hα⟩).f 0
  have hv : v = α := ((signedAdditiveBicomplex X d).rowCoaugmentation_f_zero η hη p).trans hAt
  have hg : g = 𝟙 (L.X 0) := signedAdditiveBicomplex_columnIso_hom_f X d p 0
  have hw : w = α := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := L) (X := A) α hα
  rw [HomologicalComplex.comp_f]
  change v ≫ g = w
  have hComp : v ≫ g = v ≫ 𝟙 (L.X 0) := congrArg (fun f : L.X 0 ⟶ L.X 0 => v ≫ f) hg
  have hId : v ≫ 𝟙 (L.X 0) = v := Category.comp_id v
  exact hComp.trans (hId.trans (hv.trans hw.symm))

private theorem signedAdditiveBicomplex_rowQuasiIso
    (η : holomorphicDeRhamComplex X d ⟶ (signedAdditiveBicomplex X d).X 0)
    (hη : η ≫ (signedAdditiveBicomplex X d).d 0 1 = 0) (p : ℕ)
    (α : holomorphicDeRhamSheaf X d p ⟶ (dolbeaultAdditiveColumn X d p).X 0)
    (hα : α ≫ (dolbeaultAdditiveColumn X d p).d 0 1 = 0) (hAt : η.f p = α)
    (hColumn : QuasiIso
      ((CochainComplex.fromSingle₀Equiv (dolbeaultAdditiveColumn X d p)
        (holomorphicDeRhamSheaf X d p)).symm ⟨α, hα⟩)) :
    QuasiIso ((signedAdditiveBicomplex X d).rowCoaugmentation η hη p) := by
  let i := signedAdditiveBicomplex_columnIso X d p
  let : IsIso i.hom := i.isIso_hom
  let r := (signedAdditiveBicomplex X d).rowCoaugmentation η hη p
  have hComp : QuasiIso (r ≫ i.hom) :=
    (signedAdditiveBicomplex_rowCoaugmentation_comp_columnIso X d η hη p α hα hAt).symm ▸
      hColumn
  exact (quasiIso_iff_comp_right r i.hom).1 hComp


end Coaugmentation

/-- The native Dolbeault column sheaves and their signed horizontal differentials form a
bicomplex with a chart-normalized holomorphic coaugmentation. -/
@[blueprint "native_dolbeault_bicomplex"]
theorem nativeDolbeaultBicomplex
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let Y := ComplexPoint X
    let I := sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    let D := fun p => dolbeaultSheafComplex (E := Fin d → ℂ) Y p
    ∃ (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y))
        (ComplexShape.up ℕ) (ComplexShape.up ℕ))
      (α : ∀ p, holomorphicDeRhamSheaf X d p ⟶ I.obj ((D p).X 0))
      (η : holomorphicDeRhamComplex X d ⟶ K.X 0)
      (hη : η ≫ K.d 0 1 = 0),
      (∀ p q, (K.X q).X p = I.obj ((D p).X q)) ∧
      (∀ p q, HEq ((K.d q (q + 1)).f p) (I.map ((D p).d q (q + 1)))) ∧
      (∀ p q, HEq ((K.X q).d p (p + 1))
        (I.map ((-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential
          (E := Fin d → ℂ) Y p q))) ∧
      (∀ p, HEq (η.f p) (α p)) ∧
      (∀ p (U : Opens (TopCat.of Y)) (z : U)
        (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) p)
        (y : Fin d → ℂ), y ∈ chartSectionDomain X d (op U) z.val →
        y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target →
          let s := ((holomorphicDeRhamSheafificationUnit X d).f p).app (op U)
            (Submodule.Quotient.mk θ)
          TauCeti.RoughForm.inChartAt (((α p).hom.app (op U) s).val.val) z y =
            (chartEvaluation X d (op U) z.val p θ y).restrictScalars ℝ) ∧
      (∀ p, QuasiIso (K.rowCoaugmentation η hη p)) := by
  obtain ⟨e, φ, hEval, hZero, hChart, hHorizontal⟩ := holomorphicDeRhamDolbeaultAugmentation X d
  let K := signedAdditiveBicomplex X d
  let α (p : ℕ) : holomorphicDeRhamSheaf X d p ⟶ (dolbeaultAdditiveColumn X d p).X 0 :=
    (φ p).hom ≫ (dolbeaultForget X).map (e p)
  let η : holomorphicDeRhamComplex X d ⟶ K.X 0 := CochainComplex.ofHom α (fun p => by
    rw [holomorphicDeRhamComplex_d, signedAdditiveBicomplex_horizontal, pow_zero, one_zsmul]
    exact holomorphicAugmentation_commutes X d α hHorizontal p)
  have hη : η ≫ K.d 0 1 = 0 := by
    apply HomologicalComplex.hom_ext
    intro p
    change α p ≫ (K.d 0 1).f p = 0
    rw [signedAdditiveBicomplex_vertical]
    exact hZero p
  have hColumn (p : ℕ) : QuasiIso
      ((CochainComplex.fromSingle₀Equiv (dolbeaultAdditiveColumn X d p)
        (holomorphicDeRhamSheaf X d p)).symm ⟨α p, hZero p⟩) :=
    holomorphicDeRhamDolbeaultColumnQuasiIso X d p (e p) (φ p) (hEval p) (hZero p)
  have hRows (p : ℕ) : QuasiIso (K.rowCoaugmentation η hη p) :=
    signedAdditiveBicomplex_rowQuasiIso X d η hη p (α p) (hZero p) rfl (hColumn p)
  exact ⟨K, α, η, hη, fun _ _ => rfl,
    fun p q => heq_of_eq (signedAdditiveBicomplex_vertical X d q p),
    fun p q => heq_of_eq (signedAdditiveBicomplex_horizontal X d p q),
    fun _ => HEq.rfl, hChart, hRows⟩

end HodgeAtoms
