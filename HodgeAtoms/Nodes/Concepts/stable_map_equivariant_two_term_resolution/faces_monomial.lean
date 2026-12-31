module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pulling back a monomial along the action's unit section gives the identity monomial
endomorphism. -/
theorem dmOrbitFaces_unit_monomial
    {X : StackOver (Spec (CommRingCat.of ℂ))}
    (_hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (_hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (r : ℕ)
    (φ : T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r)))
    (k : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X X).X)
    (hk_fst : Pseudofunctor.StrongTrans.vcomp k
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X) X.toBase) =
      Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) X.toBase)
        (schemeStackMap φ.hom.hom.hom.left))
    (χ : Fin r → ℤ) :
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp a.unitMap
      (Pseudofunctor.StrongTrans.vcomp k
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X)
          X.toBase))) χ = 𝟙 _ := by
  let S := Spec (CommRingCat.of ℂ)
  let V := splitTorusOver S (ULift.{0} (Fin r))
  let φO : T.X ⟶ V.X := φ.hom.hom.hom
  have hη : (Over.forget S).map (CategoryTheory.MonObj.one (X := T.X)) ≫ φO.left =
      (Over.forget S).map (CategoryTheory.MonObj.one (X := V.X)) := by
    have h1 : CategoryTheory.MonObj.one (X := T.X) ≫ φO =
        CategoryTheory.MonObj.one (X := V.X) :=
      CategoryTheory.IsMonHom.one_hom (f := φO)
    have h2 := congrArg (fun f => (Over.forget S).map f) h1
    rw [Functor.map_comp] at h2
    exact h2
  have hstep : Pseudofunctor.StrongTrans.vcomp
      (schemeStackMap ((Over.forget S).map (CategoryTheory.MonObj.one (X := T.X))))
      (schemeStackMap φO.left) =
      schemeStackMap ((Over.forget S).map (CategoryTheory.MonObj.one (X := V.X))) := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq]
    exact congrArg schemeStackMap hη
  have hfu : Pseudofunctor.StrongTrans.vcomp a.unitMap
      (Pseudofunctor.StrongTrans.vcomp k (actFst (G := V.X) X.toBase)) =
      Pseudofunctor.StrongTrans.vcomp X.toBase
        (schemeStackMap ((Over.forget S).map (CategoryTheory.MonObj.one (X := V.X)))) := by
    rw [hk_fst]
    rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc a.unitMap
      (actFst (G := T.X) X.toBase) (schemeStackMap φO.left)]
    rw [a.unitMap_fst]
    rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc X.toBase
      (schemeStackMap ((Over.forget S).map (CategoryTheory.MonObj.one (X := T.X))))
      (schemeStackMap φO.left)]
    rw [hstep]
  rw [hfu]
  exact dmMonomialEndo_vcomp_schemeStackMap_unit X.toBase χ

/-- On the triple product, the pulled-back monomial endomorphisms of the two faces multiply
to the pulled-back monomial endomorphism of the composite multiplication map. -/
theorem dmOrbitFaces_mul_monomial
    {X : StackOver (Spec (CommRingCat.of ℂ))}
    (_hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (_hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (_ht : IsDeligneMumford (tripDom (G := T.X) X.toBase))
    (r : ℕ)
    (φ : T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r)))
    (k : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X X).X)
    (hk_fst : Pseudofunctor.StrongTrans.vcomp k
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X) X.toBase) =
      Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) X.toBase)
        (schemeStackMap φ.hom.hom.hom.left))
    (χ : Fin r → ℤ) :
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (Pseudofunctor.StrongTrans.vcomp k
          (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X)
            X.toBase))) χ ≫
      dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp a.faceDrop
        (Pseudofunctor.StrongTrans.vcomp k
          (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X)
            X.toBase))) χ =
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp a.mulWhisker
      (Pseudofunctor.StrongTrans.vcomp k
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X)
          X.toBase))) χ := by
  let S := Spec (CommRingCat.of ℂ)
  let V := splitTorusOver S (ULift.{0} (Fin r))
  let φO : T.X ⟶ V.X := φ.hom.hom.hom
  let f_c := Pseudofunctor.StrongTrans.vcomp k (actFst (G := V.X) X.toBase)
  let f_z := Pseudofunctor.StrongTrans.vcomp
    (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) f_c
  let f_y := Pseudofunctor.StrongTrans.vcomp a.faceDrop f_c
  let f_m := Pseudofunctor.StrongTrans.vcomp a.mulWhisker f_c
  apply dmMonomialEndo_comp_of_pullback f_z f_y f_m χ χ χ
  intro U j
  let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
  let y := ((tripFst (G := T.X) X.toBase).app ⟨j.1⟩).toFunctor.obj x
  have hfz_eq : f_z = Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase)
        (gSqFst (S := S) (G := T.X))) (schemeStackMap φO.left) := by
    dsimp [f_z, f_c]
    rw [hk_fst]
    rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc
      (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
      (actFst (G := T.X) X.toBase) (schemeStackMap φO.left)]
    have hD : Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (actFst (G := T.X) X.toBase) =
        Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase)
          (gSqFst (S := S) (G := T.X)) := by
      rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc a.assoc a.actWhisker
        (actFst (G := T.X) X.toBase)]
      rw [a.actWhisker_fst]
      exact a.assoc_fst
    rw [hD]
  have hfy_eq : f_y = Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase)
        (gSqSnd (S := S) (G := T.X))) (schemeStackMap φO.left) := by
    dsimp [f_y, f_c]
    rw [hk_fst]
    rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc a.faceDrop
      (actFst (G := T.X) X.toBase) (schemeStackMap φO.left)]
    rw [a.faceDrop_fst]
  have hfm_eq : f_m = Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase) a.mulStack)
      (schemeStackMap φO.left) := by
    dsimp [f_m, f_c]
    rw [hk_fst]
    rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc a.mulWhisker
      (actFst (G := T.X) X.toBase) (schemeStackMap φO.left)]
    rw [a.mulWhisker_fst]
  let a0 : j.1.unop ⟶ S := y.fst.down.as ≫ T.X.hom
  let pt₁ : Over.mk a0 ⟶ T.X := Over.homMk y.fst.down.as rfl
  let pt₂ : Over.mk a0 ⟶ T.X :=
    Over.homMk y.snd.down.as (Discrete.eq_of_hom y.iso.hom).symm
  have hfz_down :
      (((f_z.app ⟨j.1⟩).toFunctor.obj x).down.as) = (pt₁ ≫ φO).left := by
    rw [hfz_eq]
    rw [vcomp_schemeStack_point
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase)
        (gSqFst (S := S) (G := T.X))) (schemeStackMap φO.left) ⟨j.1⟩ x]
    rw [schemeStackMap_point_down_as φO.left ⟨j.1⟩]
    rw [vcomp_schemeStack_point (tripFst (G := T.X) X.toBase)
      (gSqFst (S := S) (G := T.X)) ⟨j.1⟩ x]
    rfl
  have hfy_down :
      (((f_y.app ⟨j.1⟩).toFunctor.obj x).down.as) = (pt₂ ≫ φO).left := by
    rw [hfy_eq]
    rw [vcomp_schemeStack_point
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase)
        (gSqSnd (S := S) (G := T.X))) (schemeStackMap φO.left) ⟨j.1⟩ x]
    rw [schemeStackMap_point_down_as φO.left ⟨j.1⟩]
    rw [vcomp_schemeStack_point (tripFst (G := T.X) X.toBase)
      (gSqSnd (S := S) (G := T.X)) ⟨j.1⟩ x]
    rfl
  have hmul_comp_pt :
      (pt₁ * pt₂) ≫ φO = (pt₁ ≫ φO) * (pt₂ ≫ φO) :=
    CategoryTheory.MonObj.mul_comp pt₁ pt₂ φO
  have hfm_down :
      (((f_m.app ⟨j.1⟩).toFunctor.obj x).down.as) =
        ((pt₁ ≫ φO) * (pt₂ ≫ φO)).left := by
    rw [hfm_eq]
    rw [vcomp_schemeStack_point
      (Pseudofunctor.StrongTrans.vcomp (tripFst (G := T.X) X.toBase) a.mulStack)
      (schemeStackMap φO.left) ⟨j.1⟩ x]
    rw [schemeStackMap_point_down_as φO.left ⟨j.1⟩]
    rw [vcomp_schemeStack_point (tripFst (G := T.X) X.toBase) a.mulStack ⟨j.1⟩ x]
    have hmulstack := dmStackGroupAction_mulStack_point a ⟨j.1⟩ y
    rw [hmulstack]
    have hprod := groupSquareMultiplication_point T.X ⟨j.1⟩ y pt₁ pt₂ rfl rfl
    rw [hprod]
    rw [← congrArg (fun k : Over.mk a0 ⟶ V.X => k.left) hmul_comp_pt]
    rfl
  rw [hfm_down, hfz_down, hfy_down]
  exact splitTorusMonomial_mul χ (pt₁ ≫ φO) (pt₂ ≫ φO)

end HodgeAtoms
