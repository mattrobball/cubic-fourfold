module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace HodgeAtoms.Stack

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]
  (K : CochainComplex A ℤ) (n : ℤ) (P : A) (α : P ⟶ K.X n)

/-- The complex obtained from `K` by replacing the term in degree `n` by `P`, killing all
terms in degrees below `n`, and using `α` followed by the differential of `K` as the
differential out of degree `n`. -/
noncomputable def replaceBelowComplex : CochainComplex A ℤ where
  X i := if i = n then P else if i < n then 0 else K.X i
  d i j :=
    if h : i = n then
      if h2 : j = n + 1 then
        eqToHom (ite_eq_left h) ≫ (α ≫ K.d n (n + 1)) ≫
          eqToHom ((congrArg K.X h2.symm).trans
            (((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).symm))
      else 0
    else if h2 : j = n then 0
    else if h3 : i < n then 0
    else if h4 : j < n then 0
    else eqToHom ((ite_eq_right h).trans (ite_eq_right h3)) ≫ K.d i j ≫
      eqToHom (((ite_eq_right h2).trans (ite_eq_right h4)).symm)
  shape i j hij := by
    have hrel : ¬(ComplexShape.up ℤ).Rel i j := hij
    rw [ComplexShape.up_Rel] at hij
    by_cases hi : i = n
    · by_cases hj : j = n + 1
      · exact (hij (by omega)).elim
      · simp only [dite_eq_left hi, dite_eq_right hj]
    · by_cases hj : j = n
      · simp only [dite_eq_right hi, dite_eq_left hj]
      · by_cases hi2 : i < n
        · simp only [dite_eq_right hi, dite_eq_right hj, dite_eq_left hi2]
        · by_cases hj2 : j < n
          · simp only [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi2,
              dite_eq_left hj2]
          · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi2,
              dite_eq_right hj2, K.shape i j hrel]
            simp
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    obtain rfl : j = i + 1 := hij.symm
    obtain rfl : k = i + 1 + 1 := hjk.symm
    by_cases hi : i = n
    · simp only [dite_eq_left hi, dite_eq_left (show i + 1 = n + 1 by omega),
        dite_eq_right (show ¬(i + 1 = n) by omega),
        dite_eq_right (show ¬(i + 1 + 1 = n) by omega),
        dite_eq_right (show ¬(i + 1 < n) by omega),
        dite_eq_right (show ¬(i + 1 + 1 < n) by omega)]
      simp [Category.assoc, hi, K.d_comp_d]
    · by_cases hj : i + 1 = n
      · simp only [dite_eq_right hi, dite_eq_left hj]; simp
      · by_cases hk : i + 1 + 1 = n
        · simp only [dite_eq_right hi, dite_eq_right hj,
            dite_eq_left (show i < n by omega)]; simp
        · by_cases hi2 : i < n
          · simp only [dite_eq_right hi, dite_eq_right hj, dite_eq_left hi2]; simp
          · simp only [dite_eq_right hi, dite_eq_right hj, dite_eq_right hk,
              dite_eq_right hi2, dite_eq_right (show ¬(i + 1 < n) by omega),
              dite_eq_right (show ¬(i + 1 + 1 < n) by omega)]
            simp [Category.assoc, K.d_comp_d]

/-- The canonical map from the replaced complex to `K`: `α` in degree `n`, the identity
in degrees above `n`, and zero below `n`. -/
noncomputable def replaceBelowComplexι : replaceBelowComplex K n P α ⟶ K where
  f i :=
    if h : i = n then
      eqToHom (ite_eq_left h) ≫ α ≫ eqToHom (congrArg K.X h.symm)
    else if h2 : i < n then 0
    else eqToHom ((ite_eq_right h).trans (ite_eq_right h2))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    obtain rfl : j = i + 1 := hij.symm
    unfold replaceBelowComplex
    by_cases hi : i = n
    · have h1 : ¬(i + 1 = n) := by omega
      have h2 : ¬(i + 1 < n) := by omega
      simp [hi, h1, h2, Category.assoc]
    · by_cases hj : i + 1 = n
      · have hi2 : i < n := by omega
        simp [hi, hj, hi2]
      · by_cases hi2 : i < n
        · simp only [dite_eq_right hi, dite_eq_left hi2, dite_eq_right hj]; simp
        · simp only [dite_eq_right hi, dite_eq_right hi2, dite_eq_right hj,
            dite_eq_right (show ¬(i + 1 = n) by omega),
            dite_eq_right (show ¬(i + 1 < n) by omega)]
          simp [Category.assoc]

/-- The canonical map from the replaced complex to the single complex on `P` in degree
`n`: the identity in degree `n` and zero elsewhere. -/
noncomputable def replaceBelowComplexπ :
    replaceBelowComplex K n P α ⟶ (HomologicalComplex.single A (.up ℤ) n).obj P where
  f i :=
    if h : i = n then
      eqToHom (ite_eq_left h) ≫ eqToHom (by subst h; simp)
    else 0
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    obtain rfl : j = i + 1 := hij.symm
    unfold replaceBelowComplex
    by_cases hi : i = n
    · have h1 : ¬(i + 1 = n) := by omega
      simp [hi, h1, HomologicalComplex.single_obj_d]
    · by_cases hj : i + 1 = n
      · simp [hi, hj, HomologicalComplex.single_obj_d]
      · by_cases hi2 : i < n
        · simp [hi, hj, hi2, HomologicalComplex.single_obj_d]
        · have h1 : ¬(i + 1 = n) := by omega
          have h2 : ¬(i + 1 < n) := by omega
          simp [hi, hj, hi2, h1, h2, HomologicalComplex.single_obj_d]

theorem replaceBelowComplex_d_succ :
    (replaceBelowComplex K n P α).d n (n + 1) =
      eqToHom (by simp [replaceBelowComplex]) ≫ (α ≫ K.d n (n + 1)) ≫
        eqToHom (by simp [replaceBelowComplex]) := by
  simp [replaceBelowComplex]

theorem replaceBelowComplexι_f_self :
    (replaceBelowComplexι K n P α).f n =
      eqToHom (by simp [replaceBelowComplex]) ≫ α ≫
        eqToHom (congrArg K.X (rfl : n = n).symm) := by
  simp [replaceBelowComplexι]

theorem replaceBelowComplexι_f_of_gt {i : ℤ} (hi : n < i) :
    (replaceBelowComplexι K n P α).f i =
      eqToHom (by simp [replaceBelowComplex, ne_of_gt hi, not_lt.mpr (le_of_lt hi)]) := by
  simp [replaceBelowComplexι, ne_of_gt hi, not_lt.mpr (le_of_lt hi)]

theorem replaceBelowComplexπ_f_self :
    (replaceBelowComplexπ K n P α).f n =
      (eqToHom (by simp [replaceBelowComplex]) :
        (replaceBelowComplex K n P α).X n ⟶ P) ≫
        (eqToHom (by simp [HomologicalComplex.single_obj_X_self]) :
          P ⟶ ((HomologicalComplex.single A (.up ℤ) n).obj P).X n) := by
  show (if h : n = n then eqToHom (ite_eq_left h) ≫
      eqToHom (by simp [HomologicalComplex.single_obj_X_self]) else 0) = _
  rw [dite_eq_left rfl]
  rfl


section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
  [hDerA : HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [hDerM : HasDerivedCategory (SheafOfModules.{w} O)]

set_option quotPrecheck false in
local notation "CategoryTheory.Functor.mapHomologicalComplex(" F ", " hF ")" =>
  (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
    (letI : (F).PreservesZeroMorphisms := hF
     CategoryTheory.Functor.mapHomologicalComplex (F) (.up ℤ)))

local notation "W" => SheafOfModules.toSheaf O

section Slice

variable (U : C)
  [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [hDerU : HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [hDerMU : HasDerivedCategory (SheafOfModules.{w} (O.over U))]

include hA hDerA hDerM hU hDerU hDerMU in
/-- A natural automorphism of the good truncation of restricted complexes is given on
single complexes by natural automorphisms of modules and their presentations. -/
theorem canonicalSliceScalarNormalizationData :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (hWU : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        (SheafOfModules.toSheaf (O.over U))),
      ∀ (β : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)) ≅
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))),
        ∃ (φhom φinv φraw : ∀ M : SheafOfModules.{w} O, (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M)
          (πraw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M).X 0) ≅ cokernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0))
          (κraw : ∀ M : SheafOfModules.{w} O,
            kernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2) ≅ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1))
          (φ1raw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1) ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1)),
          (∀ M : SheafOfModules.{w} O, φhom M ≫ φinv M = 𝟙 _ ∧ φinv M ≫ φhom M = 𝟙 _) ∧
          (∀ {M N : SheafOfModules.{w} O} (f : M ⟶ N),
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map f ≫ φhom N = φhom M ≫ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map f) ∧
          (∀ M : SheafOfModules.{w} O, φhom M =
            ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).inv ≫ φraw M ≫
              ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).hom) ∧
          (∀ M : SheafOfModules.{w} O, φraw M =
            (πraw M).hom ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).left ≫ (πraw M).inv) ∧
          (∀ M : SheafOfModules.{w} O, φ1raw M =
            (κraw M).inv ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).right ≫ (κraw M).hom) ∧
          (∀ M : SheafOfModules.{w} O,
            (κraw M).hom = kernel.ι (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2)) ∧
          (∀ M : SheafOfModules.{w} O,
            (πraw M).hom = cokernel.π (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0)) ∧
          (∀ M : SheafOfModules.{w} O,
            φraw M ≫ (πraw M).hom = (πraw M).hom ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).left) := by
  intro hR hWU β
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hWU
  let F0 : SheafOfModules.{w} O ⥤ Sheaf (J.over U) AddCommGrpCat.{w} :=
    SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)
  let F : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let TU : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) _ _
  have hTUmapleft : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).left = cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0)
        (f.comm (-1) 0) := fun f => rfl
  have hTUmapright : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).right = kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2)
        (f.comm 1 2).symm := fun f => rfl
  let s0 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 0
  let s1 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 1
  have hd0 : ∀ M : SheafOfModules.{w} O, (F.obj ((s0).obj M)).d (-1) 0 = 0 := by
    intro M
    show F0.map (((s0).obj M).d (-1) 0) = 0
    rw [HomologicalComplex.single_obj_d]
    exact F0.map_zero _ _
  have hd1 : ∀ M : SheafOfModules.{w} O, (F.obj ((s1).obj M)).d 1 2 = 0 := by
    intro M
    show F0.map (((s1).obj M).d 1 2) = 0
    rw [HomologicalComplex.single_obj_d]
    exact F0.map_zero _ _
  have hπmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasCokernel f] [HasCokernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : p ≫ f' = f ≫ q),
      cokernel.π f ≫ cokernel.map f f' p q w = q ≫ cokernel.π f' := by
    intro X Y X' Y' f f' _ _ p q w
    simp [cokernel.map]
  let πraw : ∀ M : SheafOfModules.{w} O,
      F0.obj (((s0).obj M).X 0) ≅ cokernel ((F.obj ((s0).obj M)).d (-1) 0) :=
    fun M => @asIso _ _ _ _ (cokernel.π ((F.obj ((s0).obj M)).d (-1) 0))
      (cokernel.π_of_zero (hd0 M))
  have hπraw_hom : ∀ M : SheafOfModules.{w} O,
      (πraw M).hom = cokernel.π ((F.obj ((s0).obj M)).d (-1) 0) := fun M => rfl
  let βl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).hom.left
  let βlI : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).inv.left
  let βr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).hom.right
  let βrI : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).inv.right
  let φraw : ∀ M : SheafOfModules.{w} O,
      F0.obj (((s0).obj M).X 0) ⟶ F0.obj (((s0).obj M).X 0) :=
    fun M => (πraw M).hom ≫ βl ((s0).obj M) ≫ (πraw M).inv
  let φrawI : ∀ M : SheafOfModules.{w} O,
      F0.obj (((s0).obj M).X 0) ⟶ F0.obj (((s0).obj M).X 0) :=
    fun M => (πraw M).hom ≫ βlI ((s0).obj M) ≫ (πraw M).inv
  let raw0 : ∀ M : SheafOfModules.{w} O, F0.obj (((s0).obj M).X 0) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
  let φhom : ∀ M : SheafOfModules.{w} O, F0.obj M ⟶ F0.obj M :=
    fun M => (raw0 M).inv ≫ φraw M ≫ (raw0 M).hom
  let φinv : ∀ M : SheafOfModules.{w} O, F0.obj M ⟶ F0.obj M :=
    fun M => (raw0 M).inv ≫ φrawI M ≫ (raw0 M).hom
  have hφrawnat : ∀ {M N : SheafOfModules.{w} O} (f : M ⟶ N),
      F0.map ((s0.map f).f 0) ≫ φraw N = φraw M ≫ F0.map ((s0.map f).f 0) := by
    intro M N f
    have hnat : (TU.map (F.map ((s0).map f))).left ≫ βl ((s0).obj N) =
        βl ((s0).obj M) ≫ (TU.map (F.map ((s0).map f))).left :=
      congrArg (fun t => t.left) (β.hom.naturality ((s0).map f))
    rw [hTUmapleft] at hnat
    have hπ : (πraw M).hom ≫ cokernel.map ((F.obj ((s0).obj M)).d (-1) 0)
          ((F.obj ((s0).obj N)).d (-1) 0) ((F.map ((s0).map f)).f (-1))
          ((F.map ((s0).map f)).f 0) ((F.map ((s0).map f)).comm (-1) 0)
        = F0.map ((s0.map f).f 0) ≫ (πraw N).hom := by
      rw [hπraw_hom, hπraw_hom]
      exact hπmap _ _ _ _ _
    have hπ2 : (πraw M).inv ≫ F0.map ((s0.map f).f 0) ≫ (πraw N).hom =
        cokernel.map ((F.obj ((s0).obj M)).d (-1) 0) ((F.obj ((s0).obj N)).d (-1) 0)
          ((F.map ((s0).map f)).f (-1)) ((F.map ((s0).map f)).f 0)
          ((F.map ((s0).map f)).comm (-1) 0) := by
      apply (cancel_epi (πraw M).hom).mp
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact hπ.symm
    apply (cancel_mono (πraw N).hom).mp
    show (F0.map ((s0.map f).f 0) ≫
        ((πraw N).hom ≫ βl ((s0).obj N) ≫ (πraw N).inv)) ≫ (πraw N).hom =
      (((πraw M).hom ≫ βl ((s0).obj M) ≫ (πraw M).inv) ≫
        F0.map ((s0.map f).f 0)) ≫ (πraw N).hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, hπ2]
    rw [← Category.assoc, ← hπ, Category.assoc]
    exact congrArg (fun t => (πraw M).hom ≫ t) hnat
  have hφnat : ∀ {M N : SheafOfModules.{w} O} (f : M ⟶ N),
      F0.map f ≫ φhom N = φhom M ≫ F0.map f := by
    intro M N f
    have hraw := hφrawnat f
    have hsingle : F0.map ((s0.map f).f 0) =
        (raw0 M).hom ≫ F0.map f ≫ (raw0 N).inv := by
      rw [HomologicalComplex.single_map_f_self]
      show F0.map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ f ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv) =
        F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ F0.map f ≫
          F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv
      simp [Category.assoc]
    rw [hsingle] at hraw
    have h2 := congrArg (fun t => (raw0 M).inv ≫ t ≫ (raw0 N).hom) hraw
    show F0.map f ≫ ((raw0 N).inv ≫ φraw N ≫ (raw0 N).hom) =
      ((raw0 M).inv ≫ φraw M ≫ (raw0 M).hom) ≫ F0.map f
    simpa [Category.assoc] using h2
  have hβl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      βl X ≫ βlI X = 𝟙 _ ∧ βlI X ≫ βl X = 𝟙 _ := by
    intro X
    constructor
    · show (β.hom.app X).left ≫ (β.inv.app X).left = 𝟙 _
      rw [← Arrow.comp_left, ← NatTrans.comp_app]
      simp
    · show (β.inv.app X).left ≫ (β.hom.app X).left = 𝟙 _
      rw [← Arrow.comp_left, ← NatTrans.comp_app]
      simp
  have hφiso : ∀ M : SheafOfModules.{w} O,
      φhom M ≫ φinv M = 𝟙 _ ∧ φinv M ≫ φhom M = 𝟙 _ := by
    intro M
    constructor
    · show ((raw0 M).inv ≫ ((πraw M).hom ≫ βl ((s0).obj M) ≫ (πraw M).inv) ≫ (raw0 M).hom) ≫
        ((raw0 M).inv ≫ ((πraw M).hom ≫ βlI ((s0).obj M) ≫ (πraw M).inv) ≫ (raw0 M).hom) = 𝟙 _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (βl ((s0).obj M)) (βlI ((s0).obj M)), (hβl ((s0).obj M)).1]
      simp [Category.assoc]
    · show ((raw0 M).inv ≫ ((πraw M).hom ≫ βlI ((s0).obj M) ≫ (πraw M).inv) ≫ (raw0 M).hom) ≫
        ((raw0 M).inv ≫ ((πraw M).hom ≫ βl ((s0).obj M) ≫ (πraw M).inv) ≫ (raw0 M).hom) = 𝟙 _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (βlI ((s0).obj M)) (βl ((s0).obj M)), (hβl ((s0).obj M)).2]
      simp [Category.assoc]
  let κraw : ∀ M : SheafOfModules.{w} O,
      kernel ((F.obj ((s1).obj M)).d 1 2) ≅ F0.obj (((s1).obj M).X 1) :=
    fun M => @asIso _ _ _ _ (kernel.ι ((F.obj ((s1).obj M)).d 1 2)) (by
      rw [hd1 M]; infer_instance)
  have hκraw_hom : ∀ M : SheafOfModules.{w} O,
      (κraw M).hom = kernel.ι ((F.obj ((s1).obj M)).d 1 2) := fun M => rfl
  let φ1raw : ∀ M : SheafOfModules.{w} O,
      F0.obj (((s1).obj M).X 1) ⟶ F0.obj (((s1).obj M).X 1) :=
    fun M => (κraw M).inv ≫ βr ((s1).obj M) ≫ (κraw M).hom
  have hφrawπ : ∀ M : SheafOfModules.{w} O,
      φraw M ≫ (πraw M).hom = (πraw M).hom ≫ βl ((s0).obj M) := by
    intro M
    show ((πraw M).hom ≫ βl ((s0).obj M) ≫ (πraw M).inv) ≫ (πraw M).hom = _
    simp [Category.assoc]
  exact ⟨φhom, φinv, φraw, πraw, κraw, φ1raw, hφiso, hφnat, fun M => rfl, fun M => rfl, fun M => rfl, hκraw_hom, hπraw_hom, hφrawπ⟩

include hA hDerA hDerM hU hDerU hDerMU in
/-- The degree-one form of the module automorphisms attached to a natural automorphism of
the good truncation, with the two commutation rules at degree-one single complexes. -/
theorem canonicalSliceScalarNormalizationEq :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (hWU : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        (SheafOfModules.toSheaf (O.over U))),
      ∀ (β : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)) ≅
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))),
        ∀ (φhom φraw : ∀ M : SheafOfModules.{w} O, (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M)
          (πraw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M).X 0) ≅ cokernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0))
          (κraw : ∀ M : SheafOfModules.{w} O,
            kernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2) ≅ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1))
          (φ1raw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1) ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1))
          (hφhomdef : ∀ M : SheafOfModules.{w} O, φhom M =
            ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).inv ≫ φraw M ≫
              ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).hom)
          (hφ1rawdef : ∀ M : SheafOfModules.{w} O, φ1raw M =
            (κraw M).inv ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).right ≫ (κraw M).hom)
          (hκraw_hom : ∀ M : SheafOfModules.{w} O,
            (κraw M).hom = kernel.ι (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2))
          (hπraw_hom : ∀ M : SheafOfModules.{w} O,
            (πraw M).hom = cokernel.π (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0))
          (hφrawπ : ∀ M : SheafOfModules.{w} O,
            φraw M ≫ (πraw M).hom = (πraw M).hom ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).left),
          (∀ M : SheafOfModules.{w} O, φhom M =
            ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)).inv ≫ φ1raw M ≫
              ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)).hom) ∧
          (∀ X : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv ≫ φ1raw X =
              φ1raw X ≫ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv) ∧
          (∀ X : SheafOfModules.{w} O,
            (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj X)).right ≫ (κraw X).hom = (κraw X).hom ≫ φ1raw X) := by
  intro hR hWU β φhom φraw πraw κraw φ1raw hφhomdef hφ1rawdef hκraw_hom hπraw_hom hφrawπ
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hWU
  let F0 : SheafOfModules.{w} O ⥤ Sheaf (J.over U) AddCommGrpCat.{w} :=
    SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)
  let F : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let TU : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) _ _
  have hTUmapleft : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).left = cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0)
        (f.comm (-1) 0) := fun f => rfl
  have hTUmapright : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).right = kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2)
        (f.comm 1 2).symm := fun f => rfl
  let s0 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 0
  let s1 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 1
  have hπmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasCokernel f] [HasCokernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : p ≫ f' = f ≫ q),
      cokernel.π f ≫ cokernel.map f f' p q w = q ≫ cokernel.π f' := by
    intro X Y X' Y' f f' _ _ p q w
    simp [cokernel.map]
  have hκmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasKernel f] [HasKernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ f'),
      kernel.map f f' p q w ≫ kernel.ι f' = kernel.ι f ≫ p := by
    intro X Y X' Y' f f' _ _ p q w
    simp [kernel.map]
  let βl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).hom.left
  let βr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).hom.right
  let raw1 : ∀ M : SheafOfModules.{w} O, F0.obj (((s1).obj M).X 1) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)
  let φ1hom : ∀ M : SheafOfModules.{w} O, F0.obj M ⟶ F0.obj M :=
    fun M => (raw1 M).inv ≫ φ1raw M ≫ (raw1 M).hom
  let C2 : SheafOfModules.{w} O → CochainComplex (SheafOfModules.{w} O) ℤ :=
    fun M => HomologicalComplex.double (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
      (by simp [ComplexShape.up_Rel])
  have hC2eq : ∀ M : SheafOfModules.{w} O, C2 M =
      HomologicalComplex.double (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel]) := fun M => rfl
  have hdC0 : ∀ M : SheafOfModules.{w} O, (F.obj (C2 M)).d (-1) 0 = 0 := by
    intro M
    show F0.map ((HomologicalComplex.double (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
      (by simp [ComplexShape.up_Rel])).d (-1) 0) = 0
    rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (show (-1 : ℤ) ≠ 0 by norm_num)]
    exact F0.map_zero _ _
  have hdC1 : ∀ M : SheafOfModules.{w} O, (F.obj (C2 M)).d 1 2 = 0 := by
    intro M
    show F0.map ((HomologicalComplex.double (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
      (by simp [ComplexShape.up_Rel])).d 1 2) = 0
    rw [HomologicalComplex.double_d_eq_zero₁ _ _ _ _ (show (2 : ℤ) ≠ 1 by norm_num)]
    exact F0.map_zero _ _
  let πC : ∀ M : SheafOfModules.{w} O,
      F0.obj ((C2 M).X 0) ≅ cokernel ((F.obj (C2 M)).d (-1) 0) :=
    fun M => @asIso _ _ _ _ (cokernel.π ((F.obj (C2 M)).d (-1) 0))
      (cokernel.π_of_zero (hdC0 M))
  have hπC_hom : ∀ M : SheafOfModules.{w} O,
      (πC M).hom = cokernel.π ((F.obj (C2 M)).d (-1) 0) := fun M => rfl
  let κC : ∀ M : SheafOfModules.{w} O,
      kernel ((F.obj (C2 M)).d 1 2) ≅ F0.obj ((C2 M).X 1) :=
    fun M => @asIso _ _ _ _ (kernel.ι ((F.obj (C2 M)).d 1 2)) (by
      rw [hdC1 M]; infer_instance)
  have hκC_hom : ∀ M : SheafOfModules.{w} O,
      (κC M).hom = kernel.ι ((F.obj (C2 M)).d 1 2) := fun M => rfl
  let φC0hom : ∀ M : SheafOfModules.{w} O, F0.obj ((C2 M).X 0) ⟶ F0.obj ((C2 M).X 0) :=
    fun M => (πC M).hom ≫ βl (C2 M) ≫ (πC M).inv
  let φC1raw : ∀ M : SheafOfModules.{w} O, F0.obj ((C2 M).X 1) ⟶ F0.obj ((C2 M).X 1) :=
    fun M => (κC M).inv ≫ βr (C2 M) ≫ (κC M).hom
  let arr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (TU.obj (F.obj X)).hom
  have harr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      arr X = cokernel.desc ((F.obj X).d (-1) 0)
        (kernel.lift ((F.obj X).d 1 2) ((F.obj X).d 0 1) ((F.obj X).d_comp_d 0 1 2)) (by
          apply (cancel_mono (kernel.ι ((F.obj X).d 1 2))).1; simp) :=
    fun X => rfl
  have harrow1 : ∀ M : SheafOfModules.{w} O,
      (πC M).hom ≫ arr (C2 M) ≫ (κC M).hom = (F.obj (C2 M)).d 0 1 := by
    intro M
    rw [harr, hπC_hom, hκC_hom]
    simp
  have harrow2 : ∀ M : SheafOfModules.{w} O,
      arr (C2 M) ≫ (κC M).hom = (πC M).inv ≫ (F.obj (C2 M)).d 0 1 := by
    intro M
    apply (cancel_epi (πC M).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact harrow1 M
  have hw : ∀ M : SheafOfModules.{w} O,
      βl (C2 M) ≫ arr (C2 M) = arr (C2 M) ≫ βr (C2 M) :=
    fun M => (Iso.app β (C2 M)).hom.w
  have hE : ∀ M : SheafOfModules.{w} O,
      φC0hom M ≫ (F.obj (C2 M)).d 0 1 = (F.obj (C2 M)).d 0 1 ≫ φC1raw M := by
    intro M
    calc φC0hom M ≫ (F.obj (C2 M)).d 0 1
        = (πC M).hom ≫ (βl (C2 M) ≫ arr (C2 M)) ≫ (κC M).hom := by
          show (((πC M).hom ≫ βl (C2 M) ≫ (πC M).inv) ≫ (F.obj (C2 M)).d 0 1) = _
          simp only [Category.assoc, ← harrow2 M]
      _ = (πC M).hom ≫ (arr (C2 M) ≫ βr (C2 M)) ≫ (κC M).hom :=
          congrArg (fun t => (πC M).hom ≫ t ≫ (κC M).hom) (hw M)
      _ = (F.obj (C2 M)).d 0 1 ≫ φC1raw M := by
          show (πC M).hom ≫ (arr (C2 M) ≫ βr (C2 M)) ≫ (κC M).hom =
            (F.obj (C2 M)).d 0 1 ≫ ((κC M).inv ≫ βr (C2 M) ≫ (κC M).hom)
          rw [← harrow1 M]
          simp [Category.assoc]
  let e0 : ∀ M : SheafOfModules.{w} O, (C2 M).X 0 ≅ M :=
    fun M => HomologicalComplex.doubleXIso₀ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
      (by simp [ComplexShape.up_Rel])
  let e1 : ∀ M : SheafOfModules.{w} O, (C2 M).X 1 ≅ M :=
    fun M => HomologicalComplex.doubleXIso₁ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
      (by simp [ComplexShape.up_Rel]) (by norm_num)
  have hdC01 : ∀ M : SheafOfModules.{w} O, (F.obj (C2 M)).d 0 1 =
      F0.map (e0 M).hom ≫ F0.map (e1 M).inv := by
    intro M
    show F0.map ((C2 M).d 0 1) = _
    rw [show (C2 M).d 0 1 = (e0 M).hom ≫ (e1 M).inv from by
      show (HomologicalComplex.double (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel])).d 0 1 = _
      rw [HomologicalComplex.double_d _ _ (by norm_num : (0 : ℤ) ≠ 1)]
      simp only [Category.id_comp]
      rfl]
    simp [Category.assoc]
  have hφCπ : ∀ M : SheafOfModules.{w} O,
      (πC M).hom ≫ βl (C2 M) = φC0hom M ≫ (πC M).hom := by
    intro M
    show (πC M).hom ≫ βl (C2 M) =
      ((πC M).hom ≫ βl (C2 M) ≫ (πC M).inv) ≫ (πC M).hom
    simp [Category.assoc]
  have hφC0 : ∀ M : SheafOfModules.{w} O,
      φhom M = F0.map (e0 M).inv ≫ φC0hom M ≫ F0.map (e0 M).hom := by
    intro M
    let π0 : C2 M ⟶ (s0).obj M :=
      HomologicalComplex.doubleπ₀ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel]) (by norm_num)
    have hnat : (TU.map (F.map π0)).left ≫ βl ((s0).obj M) =
        βl (C2 M) ≫ (TU.map (F.map π0)).left :=
      congrArg Arrow.Hom.left (β.hom.naturality π0)
    rw [hTUmapleft] at hnat
    have hnat' : cokernel.map ((F.obj (C2 M)).d (-1) 0) ((F.obj ((s0).obj M)).d (-1) 0)
          ((F.map π0).f (-1)) ((F.map π0).f 0) ((F.map π0).comm (-1) 0) ≫ βl ((s0).obj M) =
        βl (C2 M) ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0) ((F.obj ((s0).obj M)).d (-1) 0)
          ((F.map π0).f (-1)) ((F.map π0).f 0) ((F.map π0).comm (-1) 0) := hnat
    have hπmapC : (πC M).hom ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
          ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
          ((F.map π0).comm (-1) 0) =
        F0.map (π0.f 0) ≫ (πraw M).hom := by
      rw [hπC_hom, hπraw_hom]
      exact hπmap _ _ _ _ _
    have hπmapC_assoc : ∀ (f : cokernel ((F.obj ((s0).obj M)).d (-1) 0) ⟶
        cokernel ((F.obj ((s0).obj M)).d (-1) 0)),
        (πC M).hom ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
            ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
            ((F.map π0).comm (-1) 0) ≫ f =
          F0.map (π0.f 0) ≫ (πraw M).hom ≫ f := by
      intro f
      simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, hπC_hom, hπraw_hom]
      rfl
    have hπ2C : (πC M).inv ≫ F0.map (π0.f 0) ≫ (πraw M).hom =
        cokernel.map ((F.obj (C2 M)).d (-1) 0) ((F.obj ((s0).obj M)).d (-1) 0)
          ((F.map π0).f (-1)) ((F.map π0).f 0) ((F.map π0).comm (-1) 0) := by
      apply (cancel_epi (πC M).hom).mp
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact hπmapC.symm
    have hπ0f : F0.map (π0.f 0) =
        F0.map (e0 M).hom ≫ F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv := by
      show F0.map ((HomologicalComplex.doubleπ₀ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel]) (by norm_num)).f 0) = _
      rw [HomologicalComplex.doubleπ₀_f₀, Functor.map_comp]
    have key : F0.map (π0.f 0) ≫ φraw M = φC0hom M ≫ F0.map (π0.f 0) := by
      apply (cancel_mono (πraw M).hom).mp
      calc (F0.map (π0.f 0) ≫ φraw M) ≫ (πraw M).hom
          = (F0.map (π0.f 0) ≫ (πraw M).hom) ≫ βl ((s0).obj M) := by
            rw [Category.assoc, hφrawπ M]
            exact (Category.assoc _ _ _).symm
        _ = ((πC M).hom ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
              ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
              ((F.map π0).comm (-1) 0)) ≫ βl ((s0).obj M) :=
            congrArg (· ≫ βl ((s0).obj M)) hπmapC.symm
        _ = (πC M).hom ≫ (βl (C2 M) ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
              ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
              ((F.map π0).comm (-1) 0)) := by
            rw [Category.assoc, hnat']
        _ = ((πC M).hom ≫ βl (C2 M)) ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
              ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
              ((F.map π0).comm (-1) 0) := by
            rw [Category.assoc]
        _ = φC0hom M ≫ ((πC M).hom ≫ cokernel.map ((F.obj (C2 M)).d (-1) 0)
              ((F.obj ((s0).obj M)).d (-1) 0) ((F.map π0).f (-1)) ((F.map π0).f 0)
              ((F.map π0).comm (-1) 0)) := by
            rw [hφCπ M, Category.assoc]
        _ = φC0hom M ≫ F0.map (π0.f 0) ≫ (πraw M).hom :=
            congrArg (φC0hom M ≫ ·) hπmapC
        _ = (φC0hom M ≫ F0.map (π0.f 0)) ≫ (πraw M).hom :=
            (Category.assoc (φC0hom M) (F0.map (π0.f 0)) ((πraw M).hom)).symm
    rw [hπ0f] at key
    have h2 := congrArg (fun t => F0.map (e0 M).inv ≫ t ≫
      F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom) key
    rw [hφhomdef M]
    show F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv ≫ φraw M ≫
        F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom = _
    simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.id_comp] at h2
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id] at h2
    exact h2
  have hφC1 : ∀ M : SheafOfModules.{w} O,
      φ1hom M = F0.map (e1 M).inv ≫ φC1raw M ≫ F0.map (e1 M).hom := by
    intro M
    let ι1 : (s1).obj M ⟶ C2 M :=
      HomologicalComplex.doubleι₁ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel]) (by norm_num)
    have hnat : (TU.map (F.map ι1)).right ≫ βr (C2 M) =
        βr ((s1).obj M) ≫ (TU.map (F.map ι1)).right :=
      congrArg Arrow.Hom.right (β.hom.naturality ι1)
    rw [hTUmapright] at hnat
    have hφC1κ : βr (C2 M) ≫ (κC M).hom = (κC M).hom ≫ φC1raw M := by
      show βr (C2 M) ≫ (κC M).hom =
        (κC M).hom ≫ ((κC M).inv ≫ βr (C2 M) ≫ (κC M).hom)
      simp [Category.assoc]
    have hφ1κ : βr ((s1).obj M) ≫ (κraw M).hom = (κraw M).hom ≫ φ1raw M := by
      rw [hφ1rawdef M]
      show βr ((s1).obj M) ≫ (κraw M).hom =
        (κraw M).hom ≫ ((κraw M).inv ≫ βr ((s1).obj M) ≫ (κraw M).hom)
      simp [Category.assoc]
    have hφ1κ_assoc : ∀ (f : F0.obj (((s1).obj M).X 1) ⟶ kernel ((F.obj (C2 M)).d 1 2)),
        βr ((s1).obj M) ≫ (κraw M).hom ≫ f = (κraw M).hom ≫ φ1raw M ≫ f := by
      intro f
      rw [← Category.assoc, hφ1κ, Category.assoc]
    have hκmapC : (TU.map (F.map ι1)).right ≫ (κC M).hom =
        (κraw M).hom ≫ F0.map (ι1.f 1) := by
      rw [hTUmapright, hκC_hom, hκraw_hom]
      exact hκmap _ _ _ _ _
    have hκ2C : (κraw M).hom ≫ F0.map (ι1.f 1) = (TU.map (F.map ι1)).right ≫ (κC M).hom :=
      hκmapC.symm
    have hκ2C_assoc : ∀ (f : F0.obj ((C2 M).X 1) ⟶ kernel ((F.obj (C2 M)).d 1 2)),
        (κraw M).hom ≫ F0.map (ι1.f 1) ≫ f =
          (TU.map (F.map ι1)).right ≫ (κC M).hom ≫ f := by
      intro f
      rw [← Category.assoc, hκ2C]
      exact Category.assoc _ _ _
    have hι1f : F0.map (ι1.f 1) =
        F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M).hom ≫ F0.map (e1 M).inv := by
      show F0.map ((HomologicalComplex.doubleι₁ (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ)) (𝟙 M)
        (by simp [ComplexShape.up_Rel]) (by norm_num)).f 1) = _
      rw [HomologicalComplex.doubleι₁_f₁, Functor.map_comp]
    have hκ3 : (κraw M).inv ≫ (TU.map (F.map ι1)).right =
        F0.map (ι1.f 1) ≫ (κC M).inv := by
      apply (cancel_mono (κC M).hom).mp
      calc ((κraw M).inv ≫ (TU.map (F.map ι1)).right) ≫ (κC M).hom
          = (κraw M).inv ≫ ((TU.map (F.map ι1)).right ≫ (κC M).hom) :=
            Category.assoc _ _ _
        _ = (κraw M).inv ≫ ((κraw M).hom ≫ F0.map (ι1.f 1)) :=
            congrArg ((κraw M).inv ≫ ·) hκmapC
        _ = F0.map (ι1.f 1) := by simp [Category.assoc]
        _ = (F0.map (ι1.f 1) ≫ (κC M).inv) ≫ (κC M).hom := by
            simp [Category.assoc]
    have key1 : F0.map (ι1.f 1) ≫ φC1raw M = φ1raw M ≫ F0.map (ι1.f 1) := by
      apply (cancel_epi (κraw M).hom).mp
      apply (cancel_mono (κC M).inv).mp
      have stepA : (κraw M).hom ≫ ((F0.map (ι1.f 1) ≫ φC1raw M) ≫ (κC M).inv) =
          ((κraw M).hom ≫ F0.map (ι1.f 1)) ≫ ((κC M).inv ≫ βr (C2 M)) := by
        show (κraw M).hom ≫ ((F0.map (ι1.f 1) ≫
            ((κC M).inv ≫ βr (C2 M) ≫ (κC M).hom)) ≫ (κC M).inv) = _
        simp [Category.assoc]
      have stepB : ((κraw M).hom ≫ F0.map (ι1.f 1)) ≫ ((κC M).inv ≫ βr (C2 M)) =
          ((kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
            ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm ≫ (κC M).hom) ≫
            ((κC M).inv ≫ βr (C2 M))) := by
        rw [hκ2C]
        simp only [hTUmapright, Category.assoc]
        rfl
      have stepC : ((kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
            ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm ≫ (κC M).hom) ≫
          ((κC M).inv ≫ βr (C2 M))) =
          kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
            ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm ≫ βr (C2 M) := by
        rw [Category.assoc, ← Category.assoc ((κC M).hom) ((κC M).inv) (βr (C2 M)),
          Iso.hom_inv_id, Category.id_comp]
      have hnat' : kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
            ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm ≫ βr (C2 M) =
          βr ((s1).obj M) ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
            ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm := by
        simp only [← hTUmapright]
        exact hnat
      have hκ3' : (κraw M).inv ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2)
            ((F.obj (C2 M)).d 1 2) ((F.map ι1).f 1) ((F.map ι1).f 2)
            ((F.map ι1).comm 1 2).symm =
          F0.map (ι1.f 1) ≫ (κC M).inv := by
        simp only [← hTUmapright]
        exact hκ3
      have stepE : βr ((s1).obj M) ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2)
            ((F.obj (C2 M)).d 1 2) ((F.map ι1).f 1) ((F.map ι1).f 2)
            ((F.map ι1).comm 1 2).symm =
          ((κraw M).hom ≫ φ1raw M) ≫ ((κraw M).inv ≫
            kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
              ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm) := by
        calc βr ((s1).obj M) ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2)
              ((F.obj (C2 M)).d 1 2) ((F.map ι1).f 1) ((F.map ι1).f 2)
              ((F.map ι1).comm 1 2).symm
            = βr ((s1).obj M) ≫ (κraw M).hom ≫ (κraw M).inv ≫
              kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
                ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm := by
              nth_rw 1 [← Iso.hom_inv_id_assoc (κraw M)
                (kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
                  ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm)]
          _ = ((κraw M).hom ≫ φ1raw M) ≫ ((κraw M).inv ≫
              kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
                ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm) := by
              rw [← Category.assoc, hφ1κ]
      have stepF : ((κraw M).hom ≫ φ1raw M) ≫ ((κraw M).inv ≫
            kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj (C2 M)).d 1 2)
              ((F.map ι1).f 1) ((F.map ι1).f 2) ((F.map ι1).comm 1 2).symm) =
          ((κraw M).hom ≫ φ1raw M) ≫ (F0.map (ι1.f 1) ≫ (κC M).inv) := by
        rw [hκ3']
      have stepG : ((κraw M).hom ≫ φ1raw M) ≫ (F0.map (ι1.f 1) ≫ (κC M).inv) =
          (κraw M).hom ≫ (φ1raw M ≫ F0.map (ι1.f 1)) ≫ (κC M).inv :=
        (Category.assoc ((κraw M).hom) (φ1raw M) (F0.map (ι1.f 1) ≫ (κC M).inv)).trans
          (congrArg ((κraw M).hom ≫ ·)
            (Category.assoc (φ1raw M) (F0.map (ι1.f 1)) ((κC M).inv)).symm)
      exact stepA.trans (stepB.trans (stepC.trans (hnat'.trans (stepE.trans (stepF.trans stepG)))))
    rw [hι1f] at key1
    have h2 := congrArg (fun t => F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M).inv ≫
      t ≫ F0.map (e1 M).hom) key1
    show F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M).inv ≫ φ1raw M ≫
        F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M).hom = _
    simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.id_comp] at h2
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id] at h2
    exact h2.symm
  have hφeq : ∀ M : SheafOfModules.{w} O, φhom M = φ1hom M := by
    intro M
    rw [hφC0 M, hφC1 M]
    have hE' := hE M
    rw [hdC01 M] at hE'
    have h2 := congrArg (fun t => F0.map (e0 M).inv ≫ t ≫ F0.map (e1 M).hom) hE'
    simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.id_comp] at h2
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id] at h2
    exact h2
  have hφ1rawnat : ∀ {M N : SheafOfModules.{w} O} (f : M ⟶ N),
      F0.map ((s1.map f).f 1) ≫ φ1raw N = φ1raw M ≫ F0.map ((s1.map f).f 1) := by
    intro M N f
    have hnat : (TU.map (F.map ((s1).map f))).right ≫ βr ((s1).obj N) =
        βr ((s1).obj M) ≫ (TU.map (F.map ((s1).map f))).right :=
      congrArg Arrow.Hom.right (β.hom.naturality ((s1).map f))
    rw [hTUmapright] at hnat
    have hκmap1 : (TU.map (F.map ((s1).map f))).right ≫ (κraw N).hom =
        (κraw M).hom ≫ F0.map ((s1.map f).f 1) := by
      rw [hTUmapright, hκraw_hom, hκraw_hom]
      exact hκmap _ _ _ _ _
    have hφ1κ1 : ∀ X : SheafOfModules.{w} O,
        βr ((s1).obj X) ≫ (κraw X).hom = (κraw X).hom ≫ φ1raw X := by
      intro X
      rw [hφ1rawdef X]
      show βr ((s1).obj X) ≫ (κraw X).hom =
        (κraw X).hom ≫ ((κraw X).inv ≫ βr ((s1).obj X) ≫ (κraw X).hom)
      simp [Category.assoc]
    have hF1 : F0.map ((s1.map f).f 1) =
        (κraw M).inv ≫ (TU.map (F.map ((s1).map f))).right ≫ (κraw N).hom := by
      have h2 := (congrArg ((κraw M).inv ≫ ·) hκmap1).symm
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp] at h2
      exact h2
    have hnat' : kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ βr ((s1).obj N) =
        βr ((s1).obj M) ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm := by
      simp only [← hTUmapright]
      exact hnat
    have hnat'_assoc2 : kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ βr ((s1).obj N) ≫
          ((κraw N).hom ≫ (κraw N).inv) =
        βr ((s1).obj M) ≫ kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ ((κraw N).hom ≫ (κraw N).inv) := by
      rw [← Category.assoc, hnat', Category.assoc]
    have hκmap1k : kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ (κraw N).hom =
        (κraw M).hom ≫ F0.map ((s1.map f).f 1) := by
      simp only [← hTUmapright]
      exact hκmap1
    have hκmap1k_assoc : kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ (κraw N).hom ≫ (κraw N).inv =
        (κraw M).hom ≫ F0.map ((s1.map f).f 1) ≫ (κraw N).inv := by
      rw [← Category.assoc, hκmap1k, Category.assoc]
    have hφ1κ1_assoc2 : βr ((s1).obj M) ≫ (κraw M).hom ≫
          (F0.map ((s1.map f).f 1) ≫ (κraw N).inv) =
        (κraw M).hom ≫ φ1raw M ≫ (F0.map ((s1.map f).f 1) ≫ (κraw N).inv) := by
      rw [← Category.assoc, hφ1κ1, Category.assoc]
    apply (cancel_epi (κraw M).hom).mp
    apply (cancel_mono (κraw N).inv).mp
    rw [hφ1rawdef N, hφ1rawdef M]
    show (κraw M).hom ≫ ((F0.map ((s1.map f).f 1) ≫
        ((κraw N).inv ≫ βr ((s1).obj N) ≫ (κraw N).hom)) ≫ (κraw N).inv) =
      (κraw M).hom ≫ (((κraw M).inv ≫ βr ((s1).obj M) ≫ (κraw M).hom) ≫
        F0.map ((s1.map f).f 1)) ≫ (κraw N).inv
    rw [hF1]
    simp only [Category.assoc, hTUmapright, hnat'_assoc2, hκmap1k_assoc, hφ1κ1_assoc2,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
    have hkk : (kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm ≫ (κraw N).hom) ≫ (κraw N).inv =
        kernel.map ((F.obj ((s1).obj M)).d 1 2) ((F.obj ((s1).obj N)).d 1 2)
          ((F.map ((s1).map f)).f 1) ((F.map ((s1).map f)).f 2)
          ((F.map ((s1).map f)).comm 1 2).symm := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ((Category.assoc _ _ _).trans
      (congrArg _ (Iso.hom_inv_id_assoc (κraw N) (βr ((s1).obj N))))).trans
      (hnat'.trans (congrArg _ hkk).symm)
  have hφ1raw_sinv : ∀ (X : SheafOfModules.{w} O),
      F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv ≫ φ1raw X =
        φ1raw X ≫ F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv := by
    intro X
    have h := hφ1rawnat (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv
    rw [HomologicalComplex.single_map_f_self] at h
    simp only [Functor.map_comp, Category.assoc] at h
    apply (cancel_epi (F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1
      (((s1).obj X).X 1)).hom)).mp
    apply (cancel_mono (F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1
      (((s1).obj X).X 1)).inv)).mp
    simp only [Category.assoc]
    exact h
  have hφ1κ1top : ∀ X : SheafOfModules.{w} O,
      βr ((s1).obj X) ≫ (κraw X).hom = (κraw X).hom ≫ φ1raw X := by
    intro X
    rw [hφ1rawdef X]
    show βr ((s1).obj X) ≫ (κraw X).hom =
      (κraw X).hom ≫ ((κraw X).inv ≫ βr ((s1).obj X) ≫ (κraw X).hom)
    simp [Category.assoc]
  exact ⟨hφeq, hφ1raw_sinv, hφ1κ1top⟩

include hA hDerA hDerM hU hDerU hDerMU in
private theorem canonicalSliceScalarNormalizationLiftKernel :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (hWU : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        (SheafOfModules.toSheaf (O.over U))),
      ∀ (β : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)) ≅
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))),
        ∀ (φhom : ∀ M : SheafOfModules.{w} O, (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M)
          (κraw : ∀ M : SheafOfModules.{w} O,
            kernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2) ≅ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1))
          (φ1raw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1) ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M).X 1))
          (hφ1rawdef : ∀ M : SheafOfModules.{w} O, φ1raw M =
            (κraw M).inv ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).right ≫ (κraw M).hom)
          (hκraw_hom : ∀ M : SheafOfModules.{w} O,
            (κraw M).hom = kernel.ι (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj M)).d 1 2))
          (hφeq : ∀ M : SheafOfModules.{w} O, φhom M =
            ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)).inv ≫ φ1raw M ≫
              ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)).hom)
          (hφ1raw_sinv : ∀ X : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv ≫ φ1raw X =
              φ1raw X ≫ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 X).inv)
          (hφ1κ1top : ∀ X : SheafOfModules.{w} O,
            (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 1).obj X)).right ≫ (κraw X).hom = (κraw X).hom ≫ φ1raw X),
          ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
            (β.hom.app K).right ≫ kernel.ι ((((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)).obj K).d 1 2) =
              kernel.ι ((((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)).obj K).d 1 2) ≫ φhom (K.X 1) := by
  intro hR hWU β φhom κraw φ1raw hφ1rawdef hκraw_hom hφeq hφ1raw_sinv hφ1κ1top
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hWU
  let F0 : SheafOfModules.{w} O ⥤ Sheaf (J.over U) AddCommGrpCat.{w} :=
    SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)
  let F : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let TU : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) _ _
  have hTUmapleft : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).left = cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0)
        (f.comm (-1) 0) := fun f => rfl
  have hTUmapright : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).right = kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2)
        (f.comm 1 2).symm := fun f => rfl
  let s0 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 0
  let s1 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 1
  have hπmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasCokernel f] [HasCokernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : p ≫ f' = f ≫ q),
      cokernel.π f ≫ cokernel.map f f' p q w = q ≫ cokernel.π f' := by
    intro X Y X' Y' f f' _ _ p q w
    simp [cokernel.map]
  have hκmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasKernel f] [HasKernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ f'),
      kernel.map f f' p q w ≫ kernel.ι f' = kernel.ι f ≫ p := by
    intro X Y X' Y' f f' _ _ p q w
    simp [kernel.map]
  let βl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).hom.left
  let βr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).hom.right
  let raw0 : ∀ M : SheafOfModules.{w} O, F0.obj (((s0).obj M).X 0) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
  let raw1 : ∀ M : SheafOfModules.{w} O, F0.obj (((s1).obj M).X 1) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)
  have hβrKι : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
      βr K ≫ kernel.ι ((F.obj K).d 1 2) =
        kernel.ι ((F.obj K).d 1 2) ≫ φhom (K.X 1) := by
    intro K
    let S : CochainComplex (SheafOfModules.{w} O) ℤ :=
      replaceBelowComplex K 1 (K.X 1) (𝟙 (K.X 1))
    let Φ₁ : S ⟶ K := replaceBelowComplexι K 1 (K.X 1) (𝟙 _)
    let Pi1 : S ⟶ (s1).obj (K.X 1) := replaceBelowComplexπ K 1 (K.X 1) (𝟙 _)
    have hdS : (F.obj S).d 1 2 = (F.obj K).d 1 2 := by
      show F0.map ((replaceBelowComplex K 1 (K.X 1) (𝟙 (K.X 1))).d 1 (1 + 1)) =
        F0.map (K.d 1 2)
      rw [replaceBelowComplex_d_succ]
      rfl
    have hΦ1f1 : Φ₁.f 1 = 𝟙 _ := by
      show (replaceBelowComplexι K 1 (K.X 1) (𝟙 (K.X 1))).f 1 = 𝟙 _
      rw [replaceBelowComplexι_f_self]
      rfl
    have hΦ1f2 : Φ₁.f 2 = 𝟙 _ := by
      show (replaceBelowComplexι K 1 (K.X 1) (𝟙 (K.X 1))).f 2 = 𝟙 _
      rw [replaceBelowComplexι_f_of_gt _ _ _ _ (show (1 : ℤ) < 2 by norm_num)]
      rfl
    have hPi1f1 : Pi1.f 1 = 𝟙 _ := by
      show (replaceBelowComplexπ K 1 (K.X 1) (𝟙 (K.X 1))).f 1 = 𝟙 _
      rw [replaceBelowComplexπ_f_self]
      rfl
    have hFΦ1f1 : (F.map Φ₁).f 1 = 𝟙 _ := by
      show F0.map (Φ₁.f 1) = 𝟙 _
      rw [hΦ1f1]
      exact F0.map_id _
    have hFΦ1f2 : (F.map Φ₁).f 2 = 𝟙 _ := by
      show F0.map (Φ₁.f 2) = 𝟙 _
      rw [hΦ1f2]
      exact F0.map_id _
    have hFPi1f1 : (F.map Pi1).f 1 = 𝟙 _ := by
      show F0.map (Pi1.f 1) = 𝟙 _
      rw [hPi1f1]
      exact F0.map_id _
    have hTUΦι : (TU.map (F.map Φ₁)).right ≫ kernel.ι ((F.obj K).d 1 2) =
        kernel.ι ((F.obj S).d 1 2) :=
      (congrArg (· ≫ kernel.ι ((F.obj K).d 1 2)) (hTUmapright (F.map Φ₁))).trans
        ((hκmap _ _ _ _ _).trans
          ((congrArg (kernel.ι ((F.obj S).d 1 2) ≫ ·) hFΦ1f1).trans (Category.comp_id _)))
    have hTUPiι : (TU.map (F.map Pi1)).right ≫ (κraw (K.X 1)).hom =
        kernel.ι ((F.obj S).d 1 2) :=
      (congrArg (· ≫ (κraw (K.X 1)).hom) (hTUmapright (F.map Pi1))).trans
        ((congrArg (kernel.map ((F.obj S).d 1 2) ((F.obj ((s1).obj (K.X 1))).d 1 2)
            ((F.map Pi1).f 1) ((F.map Pi1).f 2) ((F.map Pi1).comm 1 2).symm ≫ ·
            ) (hκraw_hom (K.X 1))).trans
          ((hκmap _ _ _ _ _).trans
            ((congrArg (kernel.ι ((F.obj S).d 1 2) ≫ ·) hFPi1f1).trans
              (Category.comp_id _))))
    have hκmapC' : (TU.map (F.map Pi1)).right ≫ (κraw (K.X 1)).hom =
        kernel.ι ((F.obj S).d 1 2) ≫ (F.map Pi1).f 1 := by
      rw [hTUmapright, hκraw_hom]
      exact hκmap _ _ _ _ _
    have hιSκ : kernel.ι ((F.obj S).d 1 2) ≫ (κraw (K.X 1)).inv =
        (TU.map (F.map Pi1)).right := by
      rw [← hTUPiι]
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))
    have hφ1rawκ : φ1raw (K.X 1) ≫ (κraw (K.X 1)).inv =
        (κraw (K.X 1)).inv ≫ βr ((s1).obj (K.X 1)) := by
      rw [hφ1rawdef (K.X 1)]
      show ((κraw (K.X 1)).inv ≫ βr ((s1).obj (K.X 1)) ≫ (κraw (K.X 1)).hom) ≫
          (κraw (K.X 1)).inv = _
      simp [Category.assoc]
    have hnatΦ₁ : (TU.map (F.map Φ₁)).right ≫ βr K =
        βr S ≫ (TU.map (F.map Φ₁)).right :=
      congrArg Arrow.Hom.right (β.hom.naturality Φ₁)
    have hnatPi1 : (TU.map (F.map Pi1)).right ≫ βr ((s1).obj (K.X 1)) =
        βr S ≫ (TU.map (F.map Pi1)).right :=
      congrArg Arrow.Hom.right (β.hom.naturality Pi1)
    have hβrSι : βr S ≫ kernel.ι ((F.obj S).d 1 2) =
        kernel.ι ((F.obj S).d 1 2) ≫ φhom (K.X 1) := by
      have hφ1rawφhom : kernel.ι ((F.obj S).d 1 2) ≫ φ1raw (K.X 1) =
          kernel.ι ((F.obj S).d 1 2) ≫ φhom (K.X 1) := by
        apply (cancel_mono (κraw (K.X 1)).inv).mp
        have hstep2 : (TU.map (F.map Pi1)).right ≫ βr ((s1).obj (K.X 1)) =
            kernel.ι ((F.obj S).d 1 2) ≫ φhom (K.X 1) ≫ (κraw (K.X 1)).inv := by
          rw [hφeq (K.X 1)]
          show (TU.map (F.map Pi1)).right ≫ βr ((s1).obj (K.X 1)) =
            kernel.ι ((F.obj S).d 1 2) ≫
              ((raw1 (K.X 1)).inv ≫ φ1raw (K.X 1) ≫ (raw1 (K.X 1)).hom) ≫
                (κraw (K.X 1)).inv
          rw [← hTUPiι]
          show (TU.map (F.map Pi1)).right ≫ βr ((s1).obj (K.X 1)) =
            (TU.map (F.map Pi1)).right ≫ (κraw (K.X 1)).hom ≫
              (F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).inv ≫
                φ1raw (K.X 1) ≫
                F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).hom) ≫
              (κraw (K.X 1)).inv
          simp only [Category.assoc, hκmapC', hFPi1f1, Category.id_comp,
            HomologicalComplex.single_obj_X_self]
          have hsinv_assoc : ∀ (f : F0.obj (K.X 1) ⟶ kernel ((F.obj ((s1).obj (K.X 1))).d 1 2)),
              F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).inv ≫
                φ1raw (K.X 1) ≫ f =
              φ1raw (K.X 1) ≫
                F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).inv ≫ f := by
            intro f
            rw [← Category.assoc, hφ1raw_sinv, Category.assoc]
          have hinvhom_assoc : ∀ (f : F0.obj (K.X 1) ⟶ kernel ((F.obj ((s1).obj (K.X 1))).d 1 2)),
              F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).inv ≫
                F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).hom ≫ f = f := by
            intro f
            rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
            simp
          simp only [hsinv_assoc, hinvhom_assoc, hφ1rawκ]
          rw [hTUmapright]
          exact congrArg _ (Iso.hom_inv_id_assoc (κraw (K.X 1)) (βr ((s1).obj (K.X 1)))).symm
        exact ((Category.assoc _ _ _).trans
          (congrArg (kernel.ι ((F.obj S).d 1 2) ≫ ·) hφ1rawκ)).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ βr ((s1).obj (K.X 1))) hιSκ)).trans
            ((Category.assoc _ _ _).symm.trans hstep2))
      exact ((congrArg (βr S ≫ ·) hTUPiι.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (κraw (K.X 1)).hom) hnatPi1.symm).trans
          ((Category.assoc _ _ _).trans
          ((congrArg ((TU.map (F.map Pi1)).right ≫ ·) (hφ1κ1top (K.X 1))).trans
            ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ φ1raw (K.X 1)) hTUPiι).trans hφ1rawφhom)))))))
    have hTUΦι_assoc : ∀ (f : F0.obj (K.X 1) ⟶ F0.obj (K.X 1)),
        (TU.map (F.map Φ₁)).right ≫ kernel.ι ((F.obj K).d 1 2) ≫ f =
          kernel.ι ((F.obj S).d 1 2) ≫ f := by
      intro f
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hTUΦι)
    have hnatΦ₁_assoc : ∀ (f : kernel ((F.obj K).d 1 2) ⟶ F0.obj (K.X 1)),
        (TU.map (F.map Φ₁)).right ≫ βr K ≫ f =
          βr S ≫ (TU.map (F.map Φ₁)).right ≫ f := by
      intro f
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hnatΦ₁)
    haveI : IsIso ((F.map Φ₁).f 1) := by rw [hFΦ1f1]; exact CategoryTheory.IsIso.id _
    haveI : IsIso ((F.map Φ₁).f 2) := by rw [hFΦ1f2]; exact CategoryTheory.IsIso.id _
    have hinvcomm : (F.obj K).d 1 2 ≫ inv ((F.map Φ₁).f 2) =
        inv ((F.map Φ₁).f 1) ≫ (F.obj S).d 1 2 := by
      calc (F.obj K).d 1 2 ≫ inv ((F.map Φ₁).f 2)
          = inv ((F.map Φ₁).f 1) ≫ ((F.map Φ₁).f 1 ≫ (F.obj K).d 1 2) ≫
              inv ((F.map Φ₁).f 2) := by simp [Category.assoc]
        _ = inv ((F.map Φ₁).f 1) ≫ (F.obj S).d 1 2 := by
            rw [(F.map Φ₁).comm 1 2]; simp [Category.assoc]
    haveI : IsIso (TU.map (F.map Φ₁)).right := by
      rw [hTUmapright]
      exact ⟨⟨kernel.map ((F.obj K).d 1 2) ((F.obj S).d 1 2) (inv ((F.map Φ₁).f 1))
          (inv ((F.map Φ₁).f 2)) hinvcomm, by
        apply (cancel_mono (kernel.ι ((F.obj S).d 1 2))).mp
        exact ((Category.assoc _ _ _).trans
          (congrArg (kernel.map ((F.obj S).d 1 2) ((F.obj K).d 1 2) ((F.map Φ₁).f 1)
            ((F.map Φ₁).f 2) ((F.map Φ₁).comm 1 2).symm ≫ ·) (hκmap _ _ _ _ _))).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ inv ((F.map Φ₁).f 1)) (hκmap _ _ _ _ _))).trans
            (((Category.assoc _ _ _).trans
              (congrArg (kernel.ι ((F.obj S).d 1 2) ≫ ·) (IsIso.hom_inv_id _))).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm))), by
        apply (cancel_mono (kernel.ι ((F.obj K).d 1 2))).mp
        exact ((Category.assoc _ _ _).trans
          (congrArg (kernel.map ((F.obj K).d 1 2) ((F.obj S).d 1 2) (inv ((F.map Φ₁).f 1))
            (inv ((F.map Φ₁).f 2)) hinvcomm ≫ ·) (hκmap _ _ _ _ _))).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((F.map Φ₁).f 1)) (hκmap _ _ _ _ _))).trans
            (((Category.assoc _ _ _).trans
              (congrArg (kernel.ι ((F.obj K).d 1 2) ≫ ·) (IsIso.inv_hom_id _))).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm)))⟩⟩
    apply (cancel_epi (TU.map (F.map Φ₁)).right).mp
    exact (hnatΦ₁_assoc _).trans
      ((congrArg (βr S ≫ ·) hTUΦι).trans (hβrSι.trans
        ((congrArg (· ≫ φhom (K.X 1)) hTUΦι).symm.trans (Category.assoc _ _ _))))
  exact hβrKι

include hA hDerA hDerM hU hDerU hDerMU in
private theorem canonicalSliceScalarNormalizationLiftCokernel :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (hWU : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        (SheafOfModules.toSheaf (O.over U))),
      ∀ (β : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)) ≅
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))),
        ∀ (φhom : ∀ M : SheafOfModules.{w} O, (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M)
          (φraw : ∀ M : SheafOfModules.{w} O, (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M ⟶ (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj M)
          (πraw : ∀ M : SheafOfModules.{w} O,
            (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).obj (((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M).X 0) ≅ cokernel (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0))
          (hφhomdef : ∀ M : SheafOfModules.{w} O, φhom M =
            ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).inv ≫ φraw M ≫
              ((SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).hom)
          (hφrawdef : ∀ M : SheafOfModules.{w} O, φraw M =
            (πraw M).hom ≫ (β.hom.app ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).left ≫ (πraw M).inv)
          (hπraw_hom : ∀ M : SheafOfModules.{w} O,
            (πraw M).hom = cokernel.π (((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)).obj ((HomologicalComplex.single (SheafOfModules.{w} O) (.up ℤ) 0).obj M)).d (-1) 0)),
          ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
            cokernel.π ((((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)).obj K).d (-1) 0) ≫ (β.hom.app K).left =
              φhom (K.X 0) ≫ cokernel.π ((((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)).obj K).d (-1) 0) := by
  intro hR hWU β φhom φraw πraw hφhomdef hφrawdef hπraw_hom
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hWU
  let F0 : SheafOfModules.{w} O ⥤ Sheaf (J.over U) AddCommGrpCat.{w} :=
    SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)
  let F : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let TU : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) _ _
  have hTUmapleft : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).left = cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0)
        (f.comm (-1) 0) := fun f => rfl
  have hTUmapright : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).right = kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2)
        (f.comm 1 2).symm := fun f => rfl
  let s0 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 0
  let s1 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 1
  have hπmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasCokernel f] [HasCokernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : p ≫ f' = f ≫ q),
      cokernel.π f ≫ cokernel.map f f' p q w = q ≫ cokernel.π f' := by
    intro X Y X' Y' f f' _ _ p q w
    simp [cokernel.map]
  have hκmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasKernel f] [HasKernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ f'),
      kernel.map f f' p q w ≫ kernel.ι f' = kernel.ι f ≫ p := by
    intro X Y X' Y' f f' _ _ p q w
    simp [kernel.map]
  let βl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).hom.left
  let βr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).hom.right
  let raw0 : ∀ M : SheafOfModules.{w} O, F0.obj (((s0).obj M).X 0) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
  let raw1 : ∀ M : SheafOfModules.{w} O, F0.obj (((s1).obj M).X 1) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)
  have hβlKπ : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel.π ((F.obj K).d (-1) 0) ≫ βl K =
        φhom (K.X 0) ≫ cokernel.π ((F.obj K).d (-1) 0) := by
    intro K
    let T' : CochainComplex (SheafOfModules.{w} O) ℤ :=
      replaceBelowComplex K 0 (K.X 0) (𝟙 (K.X 0))
    let Φ₀ : T' ⟶ K := replaceBelowComplexι K 0 (K.X 0) (𝟙 _)
    let Pi0 : T' ⟶ (s0).obj (K.X 0) := replaceBelowComplexπ K 0 (K.X 0) (𝟙 _)
    have hΦ0f0 : Φ₀.f 0 = 𝟙 _ := by
      show (replaceBelowComplexι K 0 (K.X 0) (𝟙 (K.X 0))).f 0 = 𝟙 _
      rw [replaceBelowComplexι_f_self]
      rfl
    have hPi0f0 : Pi0.f 0 = 𝟙 _ := by
      show (replaceBelowComplexπ K 0 (K.X 0) (𝟙 (K.X 0))).f 0 = 𝟙 _
      rw [replaceBelowComplexπ_f_self]
      rfl
    have hFΦ0f0 : (F.map Φ₀).f 0 = 𝟙 _ := by
      show F0.map (Φ₀.f 0) = 𝟙 _
      rw [hΦ0f0]
      exact F0.map_id _
    have hFPi0f0 : (F.map Pi0).f 0 = 𝟙 _ := by
      show F0.map (Pi0.f 0) = 𝟙 _
      rw [hPi0f0]
      exact F0.map_id _
    have hTUΦπ : cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Φ₀)).left =
        cokernel.π ((F.obj K).d (-1) 0) :=
      (congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·) (hTUmapleft (F.map Φ₀))).trans
        ((hπmap _ _ _ _ _).trans
          ((congrArg (· ≫ cokernel.π ((F.obj K).d (-1) 0)) hFΦ0f0).trans
            (Category.id_comp _)))
    have hTUPiπ : cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left =
        (πraw (K.X 0)).hom :=
      (congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·) (hTUmapleft (F.map Pi0))).trans
        ((hπmap _ _ _ _ _).trans
          ((congrArg (· ≫ cokernel.π ((F.obj ((s0).obj (K.X 0))).d (-1) 0)) hFPi0f0).trans
            ((Category.id_comp _).trans (hπraw_hom (K.X 0)).symm)))
    have hnatΦ0 : (TU.map (F.map Φ₀)).left ≫ βl K =
        βl T' ≫ (TU.map (F.map Φ₀)).left :=
      congrArg Arrow.Hom.left (β.hom.naturality Φ₀)
    have hnatPi0 : (TU.map (F.map Pi0)).left ≫ βl ((s0).obj (K.X 0)) =
        βl T' ≫ (TU.map (F.map Pi0)).left :=
      congrArg Arrow.Hom.left (β.hom.naturality Pi0)
    have hπT' : (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫
        (TU.map (F.map Pi0)).left = 𝟙 _ :=
      (congrArg ((πraw (K.X 0)).inv ≫ ·) hTUPiπ).trans (Iso.inv_hom_id _)
    have hTUleftinv : (TU.map (F.map Pi0)).left ≫ (πraw (K.X 0)).inv ≫
        cokernel.π ((F.obj T').d (-1) 0) = 𝟙 _ :=
      (cancel_epi (cokernel.π ((F.obj T').d (-1) 0))).mp
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) hTUPiπ)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ cokernel.π ((F.obj T').d (-1) 0)) (Iso.hom_inv_id _)).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm))))
    haveI : Mono (TU.map (F.map Pi0)).left := by
      refine ⟨?_⟩
      intro Z g h hg
      have h2 := congrArg (· ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) hg
      have step1 : g = g ≫ (TU.map (F.map Pi0)).left ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) :=
        (Category.comp_id _).symm.trans (congrArg (g ≫ ·) hTUleftinv.symm)
      have step2 : g ≫ (TU.map (F.map Pi0)).left ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) = (g ≫ (TU.map (F.map Pi0)).left) ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) :=
        (Category.assoc _ _ _).symm
      have step3 : (h ≫ (TU.map (F.map Pi0)).left) ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) = h ≫ (TU.map (F.map Pi0)).left ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) :=
        Category.assoc _ _ _
      have step4 : h ≫ (TU.map (F.map Pi0)).left ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) = h :=
        (congrArg (h ≫ ·) hTUleftinv).trans (Category.comp_id _)
      exact step1.trans (step2.trans (h2.trans (step3.trans step4)))
    have hπT'p : ((πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) ≫ (TU.map (F.map Pi0)).left = 𝟙 _ :=
      (Category.assoc _ _ _).trans ((congrArg ((πraw (K.X 0)).inv ≫ ·) hTUPiπ).trans (Iso.inv_hom_id _))
    have hπβl : (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫ βl T' =
        βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) := by
      have stepL1 : ((πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫ βl T') ≫ (TU.map (F.map Pi0)).left = (πraw (K.X 0)).inv ≫ ((cokernel.π ((F.obj T').d (-1) 0) ≫ βl T') ≫ (TU.map (F.map Pi0)).left) :=
        Category.assoc _ _ _
      have stepL2 : (πraw (K.X 0)).inv ≫ ((cokernel.π ((F.obj T').d (-1) 0) ≫ βl T') ≫ (TU.map (F.map Pi0)).left) = (πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (βl T' ≫ (TU.map (F.map Pi0)).left)) :=
        congrArg _ (Category.assoc _ _ _)
      have stepL3 : (πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (βl T' ≫ (TU.map (F.map Pi0)).left)) = (πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ ((TU.map (F.map Pi0)).left ≫ βl ((s0).obj (K.X 0)))) :=
        congrArg _ (congrArg _ hnatPi0.symm)
      have stepL4 : (πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ ((TU.map (F.map Pi0)).left ≫ βl ((s0).obj (K.X 0)))) = (πraw (K.X 0)).inv ≫ ((cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left) ≫ βl ((s0).obj (K.X 0))) :=
        congrArg _ (Category.assoc _ _ _).symm
      have stepL5 : (πraw (K.X 0)).inv ≫ ((cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left) ≫ βl ((s0).obj (K.X 0))) = ((πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left)) ≫ βl ((s0).obj (K.X 0)) :=
        (Category.assoc _ _ _).symm
      have stepL6 : ((πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left)) ≫ βl ((s0).obj (K.X 0)) = βl ((s0).obj (K.X 0)) :=
        (congrArg (· ≫ βl ((s0).obj (K.X 0))) hπT').trans (Category.id_comp _)
      have stepR1 : (βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) ≫ (TU.map (F.map Pi0)).left = βl ((s0).obj (K.X 0)) ≫ (((πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) ≫ (TU.map (F.map Pi0)).left) :=
        Category.assoc _ _ _
      have stepR2 : βl ((s0).obj (K.X 0)) ≫ (((πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0)) ≫ (TU.map (F.map Pi0)).left) = βl ((s0).obj (K.X 0)) ≫ ((πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left)) :=
        congrArg _ (Category.assoc _ _ _)
      have stepR3 : βl ((s0).obj (K.X 0)) ≫ ((πraw (K.X 0)).inv ≫ (cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left)) = βl ((s0).obj (K.X 0)) :=
        (congrArg (βl ((s0).obj (K.X 0)) ≫ ·) hπT').trans (Category.comp_id _)
      exact (cancel_mono (TU.map (F.map Pi0)).left).mp
        ((stepL1.trans (stepL2.trans (stepL3.trans (stepL4.trans (stepL5.trans stepL6))))).trans
          (stepR1.trans (stepR2.trans stepR3)).symm)
    have hraw0hom : (raw0 (K.X 0)).hom = 𝟙 _ := by
      show F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (K.X 0)).hom = 𝟙 _
      rw [show (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (K.X 0)).hom = eqToHom _ from rfl,
        eqToHom_map]
      exact eqToHom_refl _ _
      exact HomologicalComplex.single_obj_X_self _ _ _
    have hraw0inv : (raw0 (K.X 0)).inv = 𝟙 _ := by
      show F0.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (K.X 0)).inv = 𝟙 _
      rw [show (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (K.X 0)).inv = eqToHom _ from rfl,
        eqToHom_map]
      exact eqToHom_refl _ _
      exact (HomologicalComplex.single_obj_X_self _ _ _).symm
    have hβlTπ : cokernel.π ((F.obj T').d (-1) 0) ≫ βl T' =
        φhom (K.X 0) ≫ cokernel.π ((F.obj T').d (-1) 0) := by
      have hφrawφhom : φraw (K.X 0) = φhom (K.X 0) := by
        rw [hφhomdef (K.X 0), hraw0hom]
        rw [hraw0inv, Category.id_comp]
        exact (Category.comp_id _).symm
      have step_insert : cokernel.π ((F.obj T').d (-1) 0) ≫ βl T' =
          cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left ≫
            (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫ βl T' :=
        (congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·) (Category.id_comp _).symm).trans
          ((congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·)
            (congrArg (· ≫ βl T') hTUleftinv.symm)).trans
            (congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·) (Category.assoc _ _ _)))
      have step_hπβl : cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left ≫
            (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫ βl T' =
          cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left ≫
            βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫
            cokernel.π ((F.obj T').d (-1) 0) :=
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (πraw (K.X 0)).inv ≫ cokernel.π ((F.obj T').d (-1) 0) ≫ βl T')
            hTUPiπ).trans
            ((congrArg ((πraw (K.X 0)).hom ≫ ·) hπβl).trans
              ((congrArg (· ≫ (βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫
                cokernel.π ((F.obj T').d (-1) 0))) hTUPiπ.symm).trans
                (Category.assoc _ _ _)))))
      have step_final : cokernel.π ((F.obj T').d (-1) 0) ≫ (TU.map (F.map Pi0)).left ≫
            βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫
            cokernel.π ((F.obj T').d (-1) 0) =
          φhom (K.X 0) ≫ cokernel.π ((F.obj T').d (-1) 0) :=
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (βl ((s0).obj (K.X 0)) ≫ (πraw (K.X 0)).inv ≫
              cokernel.π ((F.obj T').d (-1) 0))) hTUPiπ).trans
            ((congrArg ((πraw (K.X 0)).hom ≫ ·) (Category.assoc _ _ _).symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ cokernel.π ((F.obj T').d (-1) 0)) (hφrawdef (K.X 0)).symm).trans (congrArg (· ≫ cokernel.π ((F.obj T').d (-1) 0)) hφrawφhom))))))
      exact step_insert.trans (step_hπβl.trans step_final)
    exact (congrArg (· ≫ βl K) hTUΦπ.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (cokernel.π ((F.obj T').d (-1) 0) ≫ ·) hnatΦ0).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (TU.map (F.map Φ₀)).left) hβlTπ).trans
              ((Category.assoc _ _ _).trans (congrArg (φhom (K.X 0) ≫ ·) hTUΦπ))))))
  exact hβlKπ

include hA hDerA hDerM hU hDerU hDerMU in
/-- Every natural automorphism of the good-truncation-after-forgetting functor
arises from a natural automorphism of the forgetful complex functor itself,
componentwise: the lift in degree `n` is the component of the automorphism at
the single complex on the `n`-th term. -/
theorem canonicalSliceScalarNormalizationLift :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (hWU : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
        (SheafOfModules.toSheaf (O.over U))),
      ∀ (β : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)) ≅
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ⋙
          transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))),
        ∃ w : ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU)) ≅
          (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), hWU))),
          ∀ K, (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).map
              (w.hom.app K) = β.hom.app K := by
  intro hR hWU β
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hWU
  let F0 : SheafOfModules.{w} O ⥤ Sheaf (J.over U) AddCommGrpCat.{w} :=
    SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)
  let F : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let TU : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) _ _
  have hTUmapleft : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).left = cokernel.map (K.d (-1) 0) (L.d (-1) 0) (f.f (-1)) (f.f 0)
        (f.comm (-1) 0) := fun f => rfl
  have hTUmapright : ∀ {K L : CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ}
      (f : K ⟶ L),
      (TU.map f).right = kernel.map (K.d 1 2) (L.d 1 2) (f.f 1) (f.f 2)
        (f.comm 1 2).symm := fun f => rfl
  let s0 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 0
  let s1 : SheafOfModules.{w} O ⥤ CochainComplex (SheafOfModules.{w} O) ℤ :=
    HomologicalComplex.single _ (.up ℤ) 1
  have hπmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasCokernel f] [HasCokernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : p ≫ f' = f ≫ q),
      cokernel.π f ≫ cokernel.map f f' p q w = q ≫ cokernel.π f' := by
    intro X Y X' Y' f f' _ _ p q w
    simp [cokernel.map]
  have hκmap : ∀ {X Y X' Y' : Sheaf (J.over U) AddCommGrpCat.{w}}
      (f : X ⟶ Y) (f' : X' ⟶ Y') [HasKernel f] [HasKernel f']
      (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ f'),
      kernel.map f f' p q w ≫ kernel.ι f' = kernel.ι f ≫ p := by
    intro X Y X' Y' f f' _ _ p q w
    simp [kernel.map]
  let βl : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      cokernel ((F.obj X).d (-1) 0) ⟶ cokernel ((F.obj X).d (-1) 0) :=
    fun X => (Iso.app β X).hom.left
  let βr : ∀ X : CochainComplex (SheafOfModules.{w} O) ℤ,
      kernel ((F.obj X).d 1 2) ⟶ kernel ((F.obj X).d 1 2) :=
    fun X => (Iso.app β X).hom.right
  let raw0 : ∀ M : SheafOfModules.{w} O, F0.obj (((s0).obj M).X 0) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)
  let raw1 : ∀ M : SheafOfModules.{w} O, F0.obj (((s1).obj M).X 1) ≅ F0.obj M :=
    fun M => F0.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 M)
  obtain ⟨φhom, φinv, φraw, πraw, κraw, φ1raw, hφiso, hφnat, hφhomdef, hφrawdef,
    hφ1rawdef, hκraw_hom, hπraw_hom, hφrawπ⟩ :=
    canonicalSliceScalarNormalizationData J O U hR hWU β
  obtain ⟨hφeq, hφ1raw_sinv, hφ1κ1top⟩ :=
    canonicalSliceScalarNormalizationEq J O U hR hWU β φhom φraw πraw κraw φ1raw
      hφhomdef hφ1rawdef hκraw_hom hπraw_hom hφrawπ
  have hβrKι := canonicalSliceScalarNormalizationLiftKernel J O U hR hWU β φhom κraw φ1raw hφ1rawdef hκraw_hom hφeq hφ1raw_sinv hφ1κ1top
  have hβlKπ := canonicalSliceScalarNormalizationLiftCokernel J O U hR hWU β φhom φraw πraw hφhomdef hφrawdef hπraw_hom
  have hφinvnat : ∀ {M N : SheafOfModules.{w} O} (f : M ⟶ N),
      F0.map f ≫ φinv N = φinv M ≫ F0.map f := by
    intro M N f
    haveI : IsIso (φhom M) := ⟨⟨φinv M, (hφiso M).1, (hφiso M).2⟩⟩
    apply (cancel_epi (φhom M)).mp
    rw [← Category.assoc, ← hφnat f, Category.assoc, (hφiso N).1, Category.comp_id,
      ← Category.assoc, (hφiso M).1, Category.id_comp]
  let φC : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ, F.obj K ⟶ F.obj K :=
    fun K => HomologicalComplex.Hom.mk (fun n => φhom (K.X n))
      (fun i j _ => (hφnat (K.d i j)).symm)
  let φCinv : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ, F.obj K ⟶ F.obj K :=
    fun K => HomologicalComplex.Hom.mk (fun n => φinv (K.X n))
      (fun i j _ => (hφinvnat (K.d i j)).symm)
  let φIso : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ, F.obj K ≅ F.obj K :=
    fun K => ⟨φC K, φCinv K, by
      apply HomologicalComplex.hom_ext
      intro n
      show φhom (K.X n) ≫ φinv (K.X n) = 𝟙 _
      exact (hφiso (K.X n)).1, by
      apply HomologicalComplex.hom_ext
      intro n
      show φinv (K.X n) ≫ φhom (K.X n) = 𝟙 _
      exact (hφiso (K.X n)).2⟩
  let w : F ≅ F := NatIso.ofComponents φIso (by
    intro M N f
    apply HomologicalComplex.hom_ext
    intro n
    show F0.map (f.f n) ≫ φhom (N.X n) = φhom (M.X n) ≫ F0.map (f.f n)
    exact hφnat (f.f n))
  refine ⟨w, ?_⟩
  intro K
  have hwf : ∀ n, (w.hom.app K).f n = φhom (K.X n) := fun n => rfl
  apply Arrow.hom_ext
  · have step1 : cokernel.π ((F.obj K).d (-1) 0) ≫ (TU.map (w.hom.app K)).left = cokernel.π ((F.obj K).d (-1) 0) ≫ cokernel.map ((F.obj K).d (-1) 0) ((F.obj K).d (-1) 0) ((w.hom.app K).f (-1)) ((w.hom.app K).f 0) ((w.hom.app K).comm (-1) 0) :=
      congrArg _ (hTUmapleft (w.hom.app K))
    have step2 : cokernel.π ((F.obj K).d (-1) 0) ≫ cokernel.map ((F.obj K).d (-1) 0) ((F.obj K).d (-1) 0) ((w.hom.app K).f (-1)) ((w.hom.app K).f 0) ((w.hom.app K).comm (-1) 0) = ((w.hom.app K).f 0) ≫ cokernel.π ((F.obj K).d (-1) 0) :=
      hπmap _ _ _ _ _
    have step3 : ((w.hom.app K).f 0) ≫ cokernel.π ((F.obj K).d (-1) 0) = cokernel.π ((F.obj K).d (-1) 0) ≫ βl K := by
      rw [hwf 0]
      exact (hβlKπ K).symm
    exact (cancel_epi (cokernel.π ((F.obj K).d (-1) 0))).mp (step1.trans (step2.trans step3))
  · have step1 : (TU.map (w.hom.app K)).right ≫ kernel.ι ((F.obj K).d 1 2) = kernel.map ((F.obj K).d 1 2) ((F.obj K).d 1 2) ((w.hom.app K).f 1) ((w.hom.app K).f 2) ((w.hom.app K).comm 1 2).symm ≫ kernel.ι ((F.obj K).d 1 2) :=
      congrArg (· ≫ kernel.ι ((F.obj K).d 1 2)) (hTUmapright (w.hom.app K))
    have step2 : kernel.map ((F.obj K).d 1 2) ((F.obj K).d 1 2) ((w.hom.app K).f 1) ((w.hom.app K).f 2) ((w.hom.app K).comm 1 2).symm ≫ kernel.ι ((F.obj K).d 1 2) = kernel.ι ((F.obj K).d 1 2) ≫ ((w.hom.app K).f 1) :=
      hκmap _ _ _ _ _
    have step3 : kernel.ι ((F.obj K).d 1 2) ≫ ((w.hom.app K).f 1) = βr K ≫ kernel.ι ((F.obj K).d 1 2) := by
      rw [hwf 1]
      exact (hβrKι K).symm
    exact (cancel_mono (kernel.ι ((F.obj K).d 1 2))).mp (step1.trans (step2.trans step3))
