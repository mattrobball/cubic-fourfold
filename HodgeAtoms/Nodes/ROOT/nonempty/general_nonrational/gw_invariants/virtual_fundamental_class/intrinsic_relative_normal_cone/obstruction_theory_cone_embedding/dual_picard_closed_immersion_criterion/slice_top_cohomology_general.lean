module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Top cohomology of a pullback of a complex bounded above

For a triangulated functor `L` between derived categories which sends `D^{≤ m}` into
`D^{≤ m}`, an object `C` in `D^{≤ n}` has `H^n(L C)` computed by the degree-`n` piece
of `C`. When the functor also comes with a natural isomorphism
`H⁰(L(M[0])) ≅ F(M)` on objects `M` of the heart, this yields a natural isomorphism
`H^n(L C) ≅ F(H^n C)`. The first half of the file proves the general statement for
abelian categories; the second half records the compatibility on one-degree truncations.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- For an object `C` in `D^{≤ n}`, the `≥ n` truncation of `C` is its `n`-th
cohomology object placed in degree `n`. -/
noncomputable def truncGEIsoSingle (n : ℤ) (C : DerivedCategory A) [C.IsLE n] :
    (DerivedCategory.TStructure.t.truncGE n).obj C ≅
      (DerivedCategory.singleFunctor A n).obj
        ((DerivedCategory.homologyFunctor A n).obj C) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory A) :=
    DerivedCategory.TStructure.t
  haveI : IsIso ((t.truncLTι (n + 1)).app C) :=
    (t.isLE_iff_isIso_truncLTι_app n (n + 1) rfl C).mp inferInstance
  exact ((t.truncGE n).mapIso (asIso ((t.truncLTι (n + 1)).app C))).symm ≪≫
    (Stacks.DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor (C := A) n).app C

/-- The isomorphism `truncGEIsoSingle` is natural in `C` on objects in `D^{≤ n}`. -/
theorem truncGEIsoSingle_hom_naturality (n : ℤ) {C C' : DerivedCategory A}
    [C.IsLE n] [C'.IsLE n] (f : C ⟶ C') :
    (DerivedCategory.TStructure.t.truncGE n).map f ≫ (truncGEIsoSingle n C').hom =
      (truncGEIsoSingle n C).hom ≫
        (DerivedCategory.singleFunctor A n).map
          ((DerivedCategory.homologyFunctor A n).map f) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory A) :=
    DerivedCategory.TStructure.t
  haveI hCiso : IsIso ((t.truncLTι (n + 1)).app C) :=
    (t.isLE_iff_isIso_truncLTι_app n (n + 1) rfl C).mp inferInstance
  haveI hC'iso : IsIso ((t.truncLTι (n + 1)).app C') :=
    (t.isLE_iff_isIso_truncLTι_app n (n + 1) rfl C').mp inferInstance
  let eC : (t.truncLT (n + 1)).obj C ≅ C := asIso ((t.truncLTι (n + 1)).app C)
  let eC' : (t.truncLT (n + 1)).obj C' ≅ C' := asIso ((t.truncLTι (n + 1)).app C')
  have hA : (t.truncLT (n + 1)).map f ≫ eC'.hom = eC.hom ≫ f := by
    simpa only [eC, eC', asIso_hom, Functor.id_obj, Functor.id_map]
      using (t.truncLTι (n + 1)).naturality f
  have hAinv : f ≫ eC'.inv = eC.inv ≫ (t.truncLT (n + 1)).map f := by
    have h := congrArg (fun m => eC.inv ≫ m ≫ eC'.inv) hA
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id] at h
    simpa only [Category.comp_id] using h.symm
  have h2 : (t.truncGE n).map f ≫ (t.truncGE n).map eC'.inv =
      (t.truncGE n).map eC.inv ≫ (t.truncGE n).map ((t.truncLT (n + 1)).map f) := by
    have := congrArg (t.truncGE n).map hAinv
    simpa only [Functor.map_comp] using this
  let e1 := Stacks.DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor
    (C := A) n
  have h1 : (t.truncGE n).map ((t.truncLT (n + 1)).map f) ≫ e1.hom.app C' =
      e1.hom.app C ≫ (DerivedCategory.singleFunctor A n).map
        ((DerivedCategory.homologyFunctor A n).map f) := by
    have h0 := e1.hom.naturality f
    simpa only [Functor.comp_map, CategoryTheory.Triangulated.TStructure.truncGELT] using h0
  have h2' : (t.truncGE n).map f ≫ ((t.truncGE n).mapIso eC').inv =
      ((t.truncGE n).mapIso eC).inv ≫ (t.truncGE n).map ((t.truncLT (n + 1)).map f) := by
    simpa only [Functor.mapIso_inv] using h2
  have hC : (truncGEIsoSingle n C).hom =
      ((t.truncGE n).mapIso eC).inv ≫ e1.hom.app C := rfl
  have hC' : (truncGEIsoSingle n C').hom =
      ((t.truncGE n).mapIso eC').inv ≫ e1.hom.app C' := rfl
  rw [hC, hC']
  calc
    (t.truncGE n).map f ≫
        (((t.truncGE n).mapIso eC').inv ≫ e1.hom.app C') =
      ((t.truncGE n).map f ≫ ((t.truncGE n).mapIso eC').inv) ≫ e1.hom.app C' :=
        (Category.assoc _ _ _).symm
    _ = (((t.truncGE n).mapIso eC).inv ≫
          (t.truncGE n).map ((t.truncLT (n + 1)).map f)) ≫ e1.hom.app C' := by rw [h2']
    _ = ((t.truncGE n).mapIso eC).inv ≫
          ((t.truncGE n).map ((t.truncLT (n + 1)).map f) ≫ e1.hom.app C') :=
        Category.assoc _ _ _
    _ = ((t.truncGE n).mapIso eC).inv ≫
          (e1.hom.app C ≫ (DerivedCategory.singleFunctor A n).map
            ((DerivedCategory.homologyFunctor A n).map f)) := by rw [h1]
    _ = (((t.truncGE n).mapIso eC).inv ≫ e1.hom.app C) ≫
          (DerivedCategory.singleFunctor A n).map
            ((DerivedCategory.homologyFunctor A n).map f) :=
        (Category.assoc _ _ _).symm

/-- Moving the degree of the single-object functor across a shift-commuting functor
of derived categories. -/
noncomputable def singleHomologyShiftIso
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] (n : ℤ) :
    (DerivedCategory.singleFunctor A n) ⋙ L ⋙ DerivedCategory.homologyFunctor B n ≅
      (DerivedCategory.singleFunctor A 0) ⋙ L ⋙
        DerivedCategory.homologyFunctor B 0 :=
  Functor.isoWhiskerRight
      ((DerivedCategory.singleFunctors A).shiftIso (-n) n 0 (by omega)).symm
      (L ⋙ DerivedCategory.homologyFunctor B n) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.singleFunctor A 0)
      (Functor.isoWhiskerRight (L.commShiftIso (-n))
        (DerivedCategory.homologyFunctor B n)) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.singleFunctor A 0)
      (Functor.isoWhiskerLeft L
        ((DerivedCategory.homologyFunctor B 0).shiftIso (-n) n 0 (by omega)))

/-- A triangulated functor preserving `D^{≤ m}` turns the truncation map
`C ⟶ τ_{≥ n} C` into an isomorphism on `H^n` for `C` in `D^{≤ n}`. -/
theorem homologyFunctor_map_truncGEπ_isIso
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (hLE : ∀ (m : ℤ) (X : DerivedCategory A), X.IsLE m → (L.obj X).IsLE m)
    (n : ℤ) (C : DerivedCategory A) [C.IsLE n] :
    IsIso ((DerivedCategory.homologyFunctor B n).map
      (L.map ((DerivedCategory.TStructure.t.truncGEπ n).app C))) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory A) :=
    DerivedCategory.TStructure.t
  let T := (t.triangleLEGE (n - 1) n (by omega)).obj C
  have hT : T ∈ distTriang (DerivedCategory A) :=
    t.triangleLEGE_distinguished (n - 1) n (by omega) C
  let T' := L.mapTriangle.obj T
  have hT' : T' ∈ distTriang (DerivedCategory B) := L.map_distinguished T hT
  have hT1eq : T.obj₁ = (t.truncLE (n - 1)).obj C := by
    simp [T]
  have hT1le : T.obj₁.IsLE (n - 1) := by
    rw [hT1eq]
    infer_instance
  letI : T.obj₁.IsLE (n - 1) := hT1le
  have hLT1le : (L.obj T.obj₁).IsLE (n - 1) := hLE (n - 1) T.obj₁ hT1le
  letI : (L.obj T.obj₁).IsLE (n - 1) := hLT1le
  have hzero1 : IsZero ((DerivedCategory.homologyFunctor B n).obj T'.obj₁) := by
    have h := DerivedCategory.isZero_of_isLE (L.obj T.obj₁) (n - 1) n (by omega)
    simpa [T', Functor.mapTriangle_obj] using h
  have hzero2 : IsZero ((DerivedCategory.homologyFunctor B (n + 1)).obj T'.obj₁) := by
    have h := DerivedCategory.isZero_of_isLE (L.obj T.obj₁) (n - 1) (n + 1) (by omega)
    simpa [T', Functor.mapTriangle_obj] using h
  have hmor : T'.mor₂ = L.map ((t.truncGEπ n).app C) := by
    simp [T', T, Functor.mapTriangle_obj]
  rw [← hmor]
  exact Stacks.TruncationLevel.isIso_homologyMap_mor₂ T' hT' n hzero1 hzero2

/-- The top cohomology of `L C` for `C` in `D^{≤ n}` is `F` applied to `H^n C`:
if `L` is triangulated, preserves `D^{≤ m}`, and `H⁰(L(M[0])) ≅ F(M)` naturally,
then `H^n(L C) ≅ F(H^n C)`. -/
noncomputable def homologyTopLeftDerivedIso
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (F : A ⥤ B) [F.Additive]
    (hLE : ∀ (m : ℤ) (X : DerivedCategory A), X.IsLE m → (L.obj X).IsLE m)
    (e0 : (DerivedCategory.singleFunctor A 0) ⋙ L ⋙
      DerivedCategory.homologyFunctor B 0 ≅ F)
    (n : ℤ) (C : DerivedCategory A) [C.IsLE n] :
    (DerivedCategory.homologyFunctor B n).obj (L.obj C) ≅
      F.obj ((DerivedCategory.homologyFunctor A n).obj C) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory A) :=
    DerivedCategory.TStructure.t
  haveI hIso : IsIso ((DerivedCategory.homologyFunctor B n).map
      (L.map ((t.truncGEπ n).app C))) :=
    homologyFunctor_map_truncGEπ_isIso L hLE n C
  let η : (DerivedCategory.homologyFunctor B n).obj (L.obj C) ≅
      (DerivedCategory.homologyFunctor B n).obj (L.obj ((t.truncGE n).obj C)) :=
    asIso ((DerivedCategory.homologyFunctor B n).map
      (L.map ((t.truncGEπ n).app C)))
  let σ : (DerivedCategory.homologyFunctor B n).obj (L.obj ((t.truncGE n).obj C)) ≅
      (DerivedCategory.homologyFunctor B n).obj
        (L.obj ((DerivedCategory.singleFunctor A n).obj
          ((DerivedCategory.homologyFunctor A n).obj C))) :=
    (DerivedCategory.homologyFunctor B n).mapIso
      (L.mapIso (truncGEIsoSingle n C))
  let τ := (singleHomologyShiftIso L n).app
    ((DerivedCategory.homologyFunctor A n).obj C)
  let ε := e0.app ((DerivedCategory.homologyFunctor A n).obj C)
  exact η ≪≫ σ ≪≫ τ ≪≫ ε

/-- The isomorphism `homologyTopLeftDerivedIso` is natural in `C` on objects in
`D^{≤ n}`. -/
theorem homologyTopLeftDerivedIso_hom_naturality
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (F : A ⥤ B) [F.Additive]
    (hLE : ∀ (m : ℤ) (X : DerivedCategory A), X.IsLE m → (L.obj X).IsLE m)
    (e0 : (DerivedCategory.singleFunctor A 0) ⋙ L ⋙
      DerivedCategory.homologyFunctor B 0 ≅ F)
    (n : ℤ) {C C' : DerivedCategory A} [C.IsLE n] [C'.IsLE n] (f : C ⟶ C') :
    (DerivedCategory.homologyFunctor B n).map (L.map f) ≫
        (homologyTopLeftDerivedIso L F hLE e0 n C').hom =
      (homologyTopLeftDerivedIso L F hLE e0 n C).hom ≫
        F.map ((DerivedCategory.homologyFunctor A n).map f) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory A) :=
    DerivedCategory.TStructure.t
  let HnA := DerivedCategory.homologyFunctor A n
  let HnB := DerivedCategory.homologyFunctor B n
  let H0B := DerivedCategory.homologyFunctor B 0
  have hIsoC : IsIso (HnB.map (L.map ((t.truncGEπ n).app C))) :=
    homologyFunctor_map_truncGEπ_isIso L hLE n C
  have hIsoC' : IsIso (HnB.map (L.map ((t.truncGEπ n).app C'))) :=
    homologyFunctor_map_truncGEπ_isIso L hLE n C'
  let ηC := asIso (HnB.map (L.map ((t.truncGEπ n).app C)))
  let ηC' := asIso (HnB.map (L.map ((t.truncGEπ n).app C')))
  let σC := HnB.mapIso (L.mapIso (truncGEIsoSingle n C))
  let σC' := HnB.mapIso (L.mapIso (truncGEIsoSingle n C'))
  let τM := (singleHomologyShiftIso L n).app (HnA.obj C)
  let τM' := (singleHomologyShiftIso L n).app (HnA.obj C')
  let εM := e0.app (HnA.obj C)
  let εM' := e0.app (HnA.obj C')
  have hNat1 : HnB.map (L.map f) ≫ ηC'.hom =
      ηC.hom ≫ HnB.map (L.map ((t.truncGE n).map f)) := by
    have hnat : f ≫ (t.truncGEπ n).app C' =
        (t.truncGEπ n).app C ≫ (t.truncGE n).map f := by
      simpa only [Functor.id_obj, Functor.id_map] using (t.truncGEπ n).naturality f
    have hL : L.map f ≫ L.map ((t.truncGEπ n).app C') =
        L.map ((t.truncGEπ n).app C) ≫ L.map ((t.truncGE n).map f) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hnat]
    have hmap := congrArg HnB.map hL
    simpa only [Functor.map_comp, ηC, ηC', asIso_hom] using hmap
  have hNat2 : HnB.map (L.map ((t.truncGE n).map f)) ≫ σC'.hom =
      σC.hom ≫ HnB.map (L.map ((DerivedCategory.singleFunctor A n).map (HnA.map f))) := by
    have he := truncGEIsoSingle_hom_naturality n f
    have hL := congrArg (fun m => L.map m) he
    have hmap := congrArg HnB.map hL
    simpa only [Functor.map_comp, Functor.mapIso_hom, σC, σC'] using hmap
  have hNat3 : HnB.map (L.map ((DerivedCategory.singleFunctor A n).map (HnA.map f))) ≫
      τM'.hom =
      τM.hom ≫ H0B.map (L.map ((DerivedCategory.singleFunctor A 0).map (HnA.map f))) := by
    have hnat := (singleHomologyShiftIso L n).hom.naturality (HnA.map f)
    simpa only [Functor.comp_map, τM, τM', HnB, H0B, Iso.app_hom] using hnat
  have hNat4 : H0B.map (L.map ((DerivedCategory.singleFunctor A 0).map (HnA.map f))) ≫
      εM'.hom = εM.hom ≫ F.map (HnA.map f) := by
    have hnat := e0.hom.naturality (HnA.map f)
    simpa only [Functor.comp_map, εM, εM', H0B, Iso.app_hom] using hnat
  have hdefC : (homologyTopLeftDerivedIso L F hLE e0 n C).hom =
      ηC.hom ≫ σC.hom ≫ τM.hom ≫ εM.hom := by
    rfl
  have hdefC' : (homologyTopLeftDerivedIso L F hLE e0 n C').hom =
      ηC'.hom ≫ σC'.hom ≫ τM'.hom ≫ εM'.hom := by
    rfl
  rw [hdefC, hdefC']
  calc
    HnB.map (L.map f) ≫ (ηC'.hom ≫ σC'.hom ≫ τM'.hom ≫ εM'.hom)
        = (HnB.map (L.map f) ≫ ηC'.hom) ≫ σC'.hom ≫ τM'.hom ≫ εM'.hom := by
          simp only [Category.assoc]
    _ = (ηC.hom ≫ HnB.map (L.map ((t.truncGE n).map f))) ≫ σC'.hom ≫ τM'.hom ≫
          εM'.hom := by rw [hNat1]
    _ = ηC.hom ≫ (HnB.map (L.map ((t.truncGE n).map f)) ≫ σC'.hom) ≫ τM'.hom ≫
          εM'.hom := by simp only [Category.assoc]
    _ = ηC.hom ≫ (σC.hom ≫ HnB.map (L.map
          ((DerivedCategory.singleFunctor A n).map (HnA.map f)))) ≫ τM'.hom ≫
          εM'.hom := by rw [hNat2]
    _ = ηC.hom ≫ σC.hom ≫ (HnB.map (L.map
          ((DerivedCategory.singleFunctor A n).map (HnA.map f))) ≫ τM'.hom) ≫
          εM'.hom := by simp only [Category.assoc]
    _ = ηC.hom ≫ σC.hom ≫ (τM.hom ≫ H0B.map (L.map
          ((DerivedCategory.singleFunctor A 0).map (HnA.map f)))) ≫ εM'.hom := by rw [hNat3]
    _ = ηC.hom ≫ σC.hom ≫ τM.hom ≫ (H0B.map (L.map
          ((DerivedCategory.singleFunctor A 0).map (HnA.map f))) ≫ εM'.hom) := by
          simp only [Category.assoc]
    _ = ηC.hom ≫ σC.hom ≫ τM.hom ≫ (εM.hom ≫ F.map (HnA.map f)) := by rw [hNat4]
    _ = (ηC.hom ≫ σC.hom ≫ τM.hom ≫ εM.hom) ≫ F.map (HnA.map f) := by
          simp only [Category.assoc]

end HodgeAtoms
