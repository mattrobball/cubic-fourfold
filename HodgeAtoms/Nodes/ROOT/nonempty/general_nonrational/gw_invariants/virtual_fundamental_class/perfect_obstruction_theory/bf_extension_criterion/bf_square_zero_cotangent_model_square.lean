module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_cotangent_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_model_square

/-!
# The cotangent models of two square-zero base changes

For a map of square-zero lifting problems over a Deligne-Mumford stack, the comparison of the two
test complexes defined through their models is compatible with the cotangent comparisons.
-/

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The isomorphism between the pulled back test complex and the new one, through models of both. -/
private theorem transported_square_formal {V W : Type*} [Category V] [Category W] (P : W ⥤ V)
    {L' Ki N : W} {L'' Kj M : V} (ei : L' ≅ Ki) (ci : Ki ⟶ N) (c : L'' ≅ P.obj L')
    (ej : L'' ≅ Kj) (cj : Kj ⟶ M) (R : P.obj N ⟶ M) {x : L' ⟶ N} (hx : ei.hom ≫ ci = x)
    {y : L'' ⟶ M} (hy : ej.hom ≫ cj = y) (H : c.hom ≫ P.map x ≫ R = y) :
    ∃ e : P.obj Ki ≅ Kj, c.hom ≫ P.map ei.hom ≫ e.hom = ej.hom ∧ P.map ci ≫ R = e.hom ≫ cj := by
  refine ⟨(P.mapIso ei).symm ≪≫ c.symm ≪≫ ej, ?_, ?_⟩
  · simp [← CategoryTheory.Functor.map_comp_assoc]
  · subst hx hy
    rw [CategoryTheory.Functor.map_comp, Category.assoc] at H
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
    rw [← H, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- For a map `(a, b)` between two square-zero lifting problems over a Deligne-Mumford stack `X`,
and a compatible map `m` between the base changes, there is an isomorphism from the pulled back test
complex to the test complex of the pulled back problem which is compatible with the models of both
by the relative cotangent object of `X`, and with the comparisons to the cotangent complexes. -/
theorem bfSquareZeroCotangentModel_square
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' U U' : Scheme.{u}} (i : T ⟶ T') (j : U ⟶ U') (a : U ⟶ T) (b : U' ⟶ T')
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p) :
    let sa : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      schemeStackMap a
    let sb : (schemeStack U').toSchPseudofunctor ⟶ (schemeStack T').toSchPseudofunctor :=
      schemeStackMap b
    let hu : (schemeStack U').toSchPseudofunctor ⟶ S.toSchPseudofunctor := sb ≫ h'
    let gu : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := sa ≫ g
    let Yi := twoFibreProductStack p h'
    let Yj := twoFibreProductStack p hu
    let qi : StackInGroupoids.Hom Yi (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let qj : StackInGroupoids.Hom Yj (schemeStack U') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p hu
    let ri : StackInGroupoids.Hom Yi X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
    let rj : StackInGroupoids.Hom Yj X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p hu
    let hYi := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
    let hYj := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1
    ∀ (γu : gu ≫ p ≅ schemeStackMap j ≫ hu)
      (Ci : RelativeDmCotangentPresentation (X := Yi) (S := schemeStack T') qi)
      (Cj : RelativeDmCotangentPresentation (X := Yj) (S := schemeStack U') qj)
      [HasDerivedCategory.{u + 1} (Modules X)]
      [HasDerivedCategory.{u + 1} (Modules Yi)]
      [HasDerivedCategory.{u + 1} (Modules Yj)]
      [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
      [HasDerivedCategory.{u + 1} (Modules (schemeStack U))],
    let ti := squareZeroBaseChangedPoint (X := X) (S := S) i p g h' γ
    let tj := squareZeroBaseChangedPoint (X := X) (S := S) j p gu hu γu
    let ci := squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i p hp g h' γ A Ci
    let cj := squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj
    ∀ (m : Yj.toSchPseudofunctor ⟶ Yi.toSchPseudofunctor) (eFst : m ≫ ri ≅ rj)
      (eSnd : m ≫ qi ≅ qj ≫ sb)
      (_ : eFst.hom ▷ p ≫ ((twoFibreProductComm.{u, u + 1} p hu) ≪≫
            (@Bicategory.associator _ _ Yj.toSchPseudofunctor (schemeStack U').toSchPseudofunctor
              (schemeStack T').toSchPseudofunctor S.toSchPseudofunctor qj sb h').symm).hom =
        (α_ m ri p).hom ≫ m ◁ (twoFibreProductComm.{u, u + 1} p h').hom ≫
          (α_ m qi h').inv ≫ eSnd.hom ▷ h')
      (theta : tj.1 ≫ m ≅ sa ≫ ti.1)
      (_ : theta.hom ▷ ri = ((α_ tj.1 m ri) ≪≫ Bicategory.whiskerLeftIso tj.1 eFst ≪≫ tj.2.1 ≪≫
        ((α_ sa ti.1 ri) ≪≫ Bicategory.whiskerLeftIso sa ti.2.1).symm).hom),
    ∃ e : (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) sa (SchemeDM T)
        (SchemeDM U)).obj ci.1 ≅ cj.1,
      (dmDerivedPullbackCompIso (X := X) (Y := schemeStack T) (Z := schemeStack U) g sa hX
            (SchemeDM T) (SchemeDM U)).hom.app (A.cotangentObject hX hS) ≫
          (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) sa (SchemeDM T)
            (SchemeDM U)).map
            (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose.hom ≫ e.hom =
        (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose.hom ∧
      (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) sa (SchemeDM T)
            (SchemeDM U)).map ci.2 ≫
          (dmDerivedPullbackCompIso (X := Yi) (Y := schemeStack T) (Z := schemeStack U) ti.1 sa hYi
            (SchemeDM T) (SchemeDM U)).inv.app
            (dmEtaleCotangentComplex qi hYi (SchemeDM T')) ≫
          (dmEtaleDerivedTwoMorphism (X := Yi) (Y := schemeStack U) hYi (SchemeDM U)
            theta).inv.app _ ≫
          (dmDerivedPullbackCompIso (X := Yi) (Y := Yj) (Z := schemeStack U) m tj.1 hYi hYj
            (SchemeDM U)).hom.app _ ≫
          (dmStackDerivedPullback (X := Yj) (X' := schemeStack U) tj.1 hYj (SchemeDM U)).map
            ((dmStackDerivedPullback (X := Yi) (X' := Yj) m hYi hYj).map
                (dmCotangentPresentationIso (X := Yi) (S := schemeStack T') hYi (SchemeDM T')
                  qi Ci).hom ≫
              (RelativeDmCotangentDescent (X := Yi) (S := schemeStack T') (X' := Yj)
                (S' := schemeStack U') hYi hYj (SchemeDM T').isAlgebraicStack
                (SchemeDM U').isAlgebraicStack qi qj m sb eSnd Ci Cj).val ≫
              (dmCotangentPresentationIso (X := Yj) (S := schemeStack U') hYj (SchemeDM U')
                qj Cj).inv) = e.hom ≫ cj.2 := by
  intro sa sb hu gu Yi Yj qi qj ri rj hYi hYj γu Ci Cj instX instYi instYj instT instU ti tj
    ci cj m eFst eSnd hm theta hθ
  have H := relativeDmCotangentDescent_pulled_square (X := X) (S := S) (Y := Yi)
    (D := schemeStack T') (Z := Yj) (E := schemeStack U') (T := schemeStack T)
    (U := schemeStack U) hX hYi hYj (SchemeDM T) (SchemeDM U) hS (SchemeDM T').isAlgebraicStack
    (SchemeDM U').isAlgebraicStack (twoFibreProductComm.{u, u + 1} p h')
    (twoFibreProductComm.{u, u + 1} p hu) m eFst eSnd hm g ti.1 tj.1 sa ti.2.1 tj.2.1 theta hθ
    A Ci Cj (dmCotangentPresentationIso (X := Yi) (S := schemeStack T') hYi (SchemeDM T') qi Ci)
    (dmCotangentPresentationIso (X := Yj) (S := schemeStack U') hYj (SchemeDM U') qj Cj)
  exact transported_square_formal
    (dmStackDerivedPullback (X := schemeStack T) (X' := schemeStack U) sa (SchemeDM T) (SchemeDM U))
    (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose ci.2
    ((dmDerivedPullbackCompIso (X := X) (Y := schemeStack T) (Z := schemeStack U) g sa hX
      (SchemeDM T) (SchemeDM U)).app (A.cotangentObject hX hS))
    (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose cj.2 _
    (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose_spec
    (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose_spec H

end HodgeAtoms
