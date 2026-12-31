module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTest_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTest_etale_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineAtTest_compat_pullback
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


private theorem transportTestPredicate {A B : Type*} (D : A → B → Type*)
    (P : ∀ a b, D a b → Prop) {a a' : A} {b b' : B} {d : D a b} {d' : D a' b'}
    (ha : a = a') (hb : b = b') (hd : HEq d d') (h : P a' b' d') : P a b d := by
  subst a' b'
  cases eq_of_heq hd
  exact h

private theorem nodalTest_compat_restrict
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (line : Mod[X])
    (U V : NodalSchemeChart f)
    (bU : (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    (bV : (P(E[V.toCurve,hX,DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
    (nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) →
    nodalLineAtTest hX line U bU (p ≫ k_U) ≫
        (τ.trans U V W _ _ (nodalTestRestrictCell U V p k_U k_V e)).hom =
      (etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
        nodalLineAtTest hX line V bV (p ≫ k_V) := by
  intro h
  exact (nodalLineAtTest_compat_pullback hX τ line U V bU bV T k_U k_V e p).mp
    (congrArg (P(E[schemeStackMap p,DM[T],DM[W]])).map (h))

private theorem nodalTest_compat_reflect
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (line : Mod[X])
    (U V : NodalSchemeChart f)
    (bU : (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    (bV : (P(E[V.toCurve,hX,DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) (hp : Etale p) (hs : Surjective p) :
    (nodalLineAtTest hX line U bU (p ≫ k_U) ≫
        (τ.trans U V W _ _ (nodalTestRestrictCell U V p k_U k_V e)).hom =
      (etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
        nodalLineAtTest hX line V bV (p ≫ k_V)) →
    nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V := by
  intro h
  exact nodalTest_map_injective p hp hs _ _
    ((nodalLineAtTest_compat_pullback hX τ line U V bU bV T k_U k_V e p).mpr h)

private theorem nodalTest_descent_predicate
    {A B : Scheme.{u}} (D : ∀ T : Scheme.{u}, (T ⟶ A) → (T ⟶ B) → Type*)
    (res : ∀ {T W : Scheme.{u}} (p : W ⟶ T) (a : T ⟶ A) (b : T ⟶ B),
      D T a b → D W (p ≫ a) (p ≫ b))
    (P : ∀ T a b, D T a b → Prop)
    (pull : ∀ T a b d {W : Scheme.{u}} (p : W ⟶ T), P T a b d →
      P W (p ≫ a) (p ≫ b) (res p a b d))
    (reflect : ∀ T a b d {W : Scheme.{u}} (p : W ⟶ T), Etale p → Surjective p →
      P W (p ≫ a) (p ≫ b) (res p a b d) → P T a b d)
    (h : ∀ T a b d, Etale a → Etale b → P T a b d)
    (T : Scheme.{u}) (a : T ⟶ A) (b : T ⟶ B) (d : D T a b)
    (fac : ∃ (W Z : Scheme.{u}) (p : W ⟶ T) (q : W ⟶ Z) (i : Z ⟶ A) (j : Z ⟶ B)
      (c : D Z i j), Etale p ∧ Surjective p ∧ Etale i ∧ Etale j ∧
      p ≫ a = q ≫ i ∧ p ≫ b = q ≫ j ∧ HEq (res p a b d) (res q i j c)) :
    P T a b d := by
  obtain ⟨W, Z, p, q, i, j, c, hp, hs, hi, hj, hu, hv, hc⟩ := fac
  exact reflect T a b d p hp hs
    (transportTestPredicate (D W) (P W) hu hv hc (pull Z i j c q (h Z i j c hi hj)))

/-- For two nodal charts étale over the base stack, if the comparisons from a fixed module to the chart lines agree via the transitions on tests étale over both curves, they agree on all scheme tests. -/
theorem nodalAtlas_compat_of_etale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (line : Mod[X])
    (U V : NodalSchemeChart f)
    (eu : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (bU : (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    (bV : (P(E[V.toCurve,hX,DM[V.curve]])).obj line ≅ V.etaleLine)
    (h : ∀ (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)),
    Etale k_U → Etale k_V →
    nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V := by
  exact nodalTest_descent_predicate (A := U.curve) (B := V.curve)
    (fun W a b => Cell(schemeStack W, X; (schemeStackMap a).vcomp U.toCurve,
        (schemeStackMap b).vcomp V.toCurve)) (fun {_ _} g i j c => nodalTestRestrictCell U V g i j c)
    (fun W a b d => nodalLineAtTest hX line U bU a ≫ (τ.trans U V W a b d).hom =
      (etaleModuleTwoIso d hX DM[W]).hom.app line ≫ nodalLineAtTest hX line V bV b)
    (fun Z a b d {_} p => nodalTest_compat_restrict hX τ line U V bU bV Z a b d p)
    (fun Z a b d {_} p => nodalTest_compat_reflect hX τ line U V bU bV Z a b d p)
    h T k_U k_V e (nodalTest_etale_factor U V eu ev T k_U k_V e)

end HodgeAtoms
