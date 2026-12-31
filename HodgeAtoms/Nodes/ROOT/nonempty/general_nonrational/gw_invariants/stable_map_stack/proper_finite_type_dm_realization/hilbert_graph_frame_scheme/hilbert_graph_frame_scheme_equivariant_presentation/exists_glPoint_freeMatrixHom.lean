module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms

open TauCeti.AlgebraicGeometry TauCeti.GeneralLinear

/-- Every automorphism of a free sheaf of rank `r` over a scheme `T` over `R` is given by the
matrix of a `T`-point of the general linear group scheme. -/
@[blueprint "exists_glPoint_freeMatrixHom"]
theorem exists_glPoint_freeMatrixHom (R : Type u) [CommRing R] (r : ℕ)
    (T : Over (Spec (CommRingCat.of R)))
    (α : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r))) :
    ∃ g : T ⟶ (groupScheme R r).X,
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left)
        (fun (i j : ULift.{u} (Fin r)) =>
          ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
            (g.left ≫ eqToHom (groupScheme_X_left R r)).appTop)
              (genericMatrix R r i.down j.down))).hom = α.hom := by
  classical
  let J := ULift.{u} (Fin r)
  let toMat : (SheafOfModules.free (R := T.left.ringCatSheaf) J ⟶
      SheafOfModules.free (R := T.left.ringCatSheaf) J) → Matrix J J Γ(T.left, ⊤) :=
    fun φ j i => FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left J (SheafOfModules.ιFree i ≫ φ) j
  have hmat : ∀ φ, (FiniteLocallyFreeSheaf.freeMatrixHom (toMat φ)).hom = φ := by
    intro φ
    have h : FiniteLocallyFreeSheaf.freeMatrixHom (toMat φ) =
        ObjectProperty.homMk φ := by
      refine FiniteLocallyFreeSheaf.free_hom_ext fun i => ?_
      rw [FiniteLocallyFreeSheaf.ιFree_freeMatrixHom]
      exact (FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left J).symm_apply_eq.2 rfl
    rw [h]
    rfl
  have hinj : ∀ M N : Matrix J J Γ(T.left, ⊤),
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) M).hom =
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) N).hom → M = N := by
    intro M N h
    funext j i
    have e1 : ∀ P : Matrix J J Γ(T.left, ⊤), FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left J
        (SheafOfModules.ιFree i ≫ (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) P).hom) j =
        P j i := by
      intro P
      erw [FiniteLocallyFreeSheaf.ιFree_freeMatrixHom, AddEquiv.apply_symm_apply]
    rw [← e1 M, ← e1 N, h]
  let A := toMat α.hom
  let B := toMat α.inv
  have hAB : A * B = 1 := by
    apply hinj
    rw [FiniteLocallyFreeSheaf.freeMatrixHom_mul, FiniteLocallyFreeSheaf.freeMatrixHom_one]
    change (FiniteLocallyFreeSheaf.freeMatrixHom B).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom A).hom = 𝟙 _
    rw [hmat, hmat]
    exact α.inv_hom_id
  let e : Fin r ≃ J := Equiv.ulift.symm
  let A' : Matrix (Fin r) (Fin r) Γ(T.left, ⊤) := A.submatrix e e
  let B' : Matrix (Fin r) (Fin r) Γ(T.left, ⊤) := B.submatrix e e
  have hAB' : A' * B' = 1 := by
    rw [Matrix.submatrix_mul_equiv, hAB, Matrix.submatrix_one_equiv]
  have hBA' : B' * A' = 1 := mul_eq_one_comm.mp hAB'
  let U : Matrix.GeneralLinearGroup (Fin r) Γ(T.left, ⊤) := ⟨A', B', hAB', hBA'⟩
  let φ : CommRingCat.of R ⟶ Γ(T.left, ⊤) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ T.hom.appTop
  let _ : Algebra R Γ(T.left, ⊤) := φ.hom.toAlgebra
  let q := (pointsMulEquiv (R := R) (A := Γ(T.left, ⊤)) r).symm U
  let w : T.left ⟶ Spec (CommRingCat.of (coordinateHopfAlgebra R r)) :=
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom q.ofConv)
  have hbase : T.left.toSpecΓ ≫ Spec.map φ = T.hom := by
    have h1 : Spec.map φ = Spec.map T.hom.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
      rw [← Spec.map_comp]
    rw [h1, ← Scheme.toSpecΓ_naturality_assoc]
    rw [show (Spec (CommRingCat.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 _ from
      toSpecΓ_SpecMap_ΓSpecIso_inv _]
    rw [Category.comp_id]
  have hover : (w ≫ eqToHom (groupScheme_X_left R r).symm) ≫ (groupScheme R r).X.hom = T.hom := by
    have h2 : eqToHom (groupScheme_X_left R r).symm ≫ (groupScheme R r).X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r))) := by
      have h3 := groupSchemePointMulEquiv_apply_left (R := R) r
        (coordinateHopfAlgebra R r) (WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r)))
      have h4 := Over.w (groupSchemePointMulEquiv (R := R) r (coordinateHopfAlgebra R r)
        (WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r))))
      rw [h3] at h4
      refine Eq.trans ?_ h4
      have h6 : Spec.map (CommRingCat.ofHom
          ((WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r))).ofConv :
            coordinateHopfAlgebra R r →+* coordinateHopfAlgebra R r)) =
          𝟙 (Spec (CommRingCat.of (coordinateHopfAlgebra R r))) := Spec.map_id _
      erw [h6, Category.id_comp]
      rfl
    rw [Category.assoc, h2]
    dsimp only [w]
    rw [Category.assoc, ← Spec.map_comp]
    have h5 : CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r)) ≫
        CommRingCat.ofHom q.ofConv = φ := by
      ext x
      exact q.ofConv.commutes x
    rw [h5, hbase]
  refine ⟨Over.homMk (w ≫ eqToHom (groupScheme_X_left R r).symm) hover, ?_⟩
  have hEval : (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
      ((Over.homMk (U := T) (V := (groupScheme R r).X)
        (w ≫ eqToHom (groupScheme_X_left R r).symm) hover).left ≫
          eqToHom (groupScheme_X_left R r)).appTop =
        CommRingCat.ofHom q.ofConv := by
    have h6 : (Over.homMk (U := T) (V := (groupScheme R r).X)
        (w ≫ eqToHom (groupScheme_X_left R r).symm) hover).left ≫
          eqToHom (groupScheme_X_left R r) = w := by
      simp
    rw [h6]
    dsimp only [w]
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hA : (fun (i j : J) =>
      ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
        ((Over.homMk (U := T) (V := (groupScheme R r).X)
          (w ≫ eqToHom (groupScheme_X_left R r).symm) hover).left ≫
            eqToHom (groupScheme_X_left R r)).appTop)
              (genericMatrix R r i.down j.down)) = A := by
    funext i j
    rw [hEval]
    have h7 : q.ofConv (genericMatrix R r i.down j.down) = U i.down j.down := by
      have h8 : pointsMulEquiv (R := R) (A := Γ(T.left, ⊤)) r q = U := MulEquiv.apply_symm_apply _ U
      rw [← h8, pointsMulEquiv_apply, pointToGeneralLinear_apply, genericMatrix_apply]
    exact h7
  rw [hA]
  exact hmat α.hom

end HodgeAtoms
