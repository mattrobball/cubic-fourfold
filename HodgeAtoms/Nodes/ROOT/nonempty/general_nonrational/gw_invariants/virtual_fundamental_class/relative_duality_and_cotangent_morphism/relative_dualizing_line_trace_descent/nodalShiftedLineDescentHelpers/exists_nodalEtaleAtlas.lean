module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_read
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeCoverDense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.sheafOfModules_glue_of_dense_cocycle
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


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
private theorem nodalSchemeSlice_glued
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) {I : Type v}
    (U : I → NodalSchemeChart f)
    (hu : ∀ a, IsRepresentableWith (HoldsViaSome @Etale) (U a).toCurve) :
    let A := fun a => (⟨AlgSpace.ofScheme.obj (U a).curve, (U a).toCurve, hu a⟩ : Site(X))
    ∀ d : ∀ a, NodalSchemeSliceData hX (A a),
    let D := fun z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))
    let M := fun a : I => (letI := sliceForget_isContinuous hX (A a)
      SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX (A a)) (d a).φ).obj (U a).etaleLine
    ∃ (L : Mod[X]) (Φ : ∀ a : I, L.over (A a) ≅ M a),
    ∀ (a b : I) (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}))
      (i : z.1 ⟶ (U a).curve) (j : z.1 ⟶ (U b).curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp (U a).toCurve))
      (r : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap j).vcomp (U b).toCurve))
      (u : D z ⟶ A a) (v : D z ⟶ A b)
      (p : (sectionPairPresheaf (schemeStackMap i) ((sliceForgetFunctor hX (A a)).obj (Over.mk u))
        DM[(U a).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1))))
      (q : (sectionPairPresheaf (schemeStackMap j) ((sliceForgetFunctor hX (A b)).obj (Over.mk v))
        DM[(U b).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1)))),
      Etale i → Etale j → u.φ.hom = yoneda.map i → HEq u.iso l →
      v.φ.hom = yoneda.map j → HEq v.iso r →
      p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) →
      q.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) →
      ∀ x : L.val.obj (op (D z)),
      ((τ.trans (U a) (U b) z.1 i j (l.symm ≪≫ r)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
        (etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
          ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p (((Φ a).hom.val.app (op (Over.mk u))).hom x)) =
      etaleSectionPullbackPub (schemeStackMap j) DM[(U b).curve] DM[z.1] (U b).etaleLine
        ((sliceForgetFunctor hX (A b)).obj (Over.mk v)) _ q (((Φ b).hom.val.app (op (Over.mk v))).hom x) := by
  classical
  intro A d D M
  let t := (nodalSchemeSlice_cocycle hX τ U hu d).choose
  have H := (nodalSchemeSlice_cocycle hX τ U hu d).choose_spec
  have ht := H.2.2.2
  obtain ⟨L, Φ, hΦ⟩ := sheafOfModules_glue_of_dense_cocycle (ringCatSheaf (Oet[X]))
    D (nodalSchemeCoverDense X) A M t H.1 H.2.1 H.2.2.1
  refine ⟨L, Φ, ?_⟩
  intro a b z i j l r u v p q ei ej hu hl hv hr hp hq x
  refine (ht a b z i j l r u v p q ei ej hu hl hv hr hp hq
    (((Φ a).hom.val.app (op (Over.mk u))).hom x)).trans ?_
  exact congrArg (fun y => etaleSectionPullbackPub (schemeStackMap j) DM[(U b).curve] DM[z.1]
    (U b).etaleLine ((sliceForgetFunctor hX (A b)).obj (Over.mk v)) _ q y)
    (hΦ a b z u v x)

private theorem nodalSchemeSlice_family
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) {I : Type v}
    (U : I → NodalSchemeChart f)
    (hu : ∀ a, IsRepresentableWith (HoldsViaSome @Etale) (U a).toCurve) :

    ∃ (L : Mod[X]) (b : ∀ a, (P(E[(U a).toCurve,hX,DM[(U a).curve]])).obj L ≅ (U a).etaleLine),
    ∀ (a c : I) (T : Scheme.{u}) (i : T ⟶ (U a).curve) (j : T ⟶ (U c).curve)
      (e : Cell(schemeStack T, X; (schemeStackMap i).vcomp (U a).toCurve,
        (schemeStackMap j).vcomp (U c).toCurve)), Etale i → Etale j →
    nodalLineAtTest hX L (U a) (b a) i ≫ (τ.trans (U a) (U c) T i j e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app L ≫ nodalLineAtTest hX L (U c) (b c) j := by
  classical
  let A := fun a => (⟨AlgSpace.ofScheme.obj (U a).curve, (U a).toCurve, hu a⟩ : Site(X))
  have hd (a : I) : Nonempty (NodalSchemeSliceData hX (A a)) := by
    have := sliceForget_isContinuous hX (A a)
    obtain ⟨φ, hφ, hf', -⟩ := sliceForget_ringedComparison hX (A a)
    exact ⟨⟨φ, hφ, hf'⟩⟩
  let d := fun a => (hd a).some
  have gl := nodalSchemeSlice_glued hX τ U hu d
  let L := gl.choose
  let Φ := gl.choose_spec.choose
  have ht := gl.choose_spec.choose_spec
  let b := fun a => (nodalSchemeSlice_read hX (U a) (hu a) (d a) L (Φ a)).choose
  have hb (a : I) := (nodalSchemeSlice_read hX (U a) (hu a) (d a) L (Φ a)).choose_spec
  refine ⟨L, b, fun a c => ?_⟩
  refine nodalSchemeSlice_compat hX τ L (U a) (U c) (hu a) (hu c) (b a) (b c) ?_
  intro z i j l r ei ej x
  have hu1 := hb a z i ei l
  have hv1 := hb c z j ej r
  let u := hu1.choose
  let v := hv1.choose
  let p := hu1.choose_spec.choose
  let q := hv1.choose_spec.choose
  have hp := hu1.choose_spec.choose_spec
  have hq := hv1.choose_spec.choose_spec
  have HX := ht a c z i j l r u v p q ei ej hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2.1 hq.2.2.1 x
  exact (congrArg (fun y => ((τ.trans (U a) (U c) z.1 i j (l.symm ≪≫ r)).hom.val.app
    (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom y)
    (hp.2.2.2 x).symm).trans (HX.trans (hq.2.2.2 x))

/-- For a morphism of DM stacks with affine nodal scheme charts and line transitions, glue a module with comparisons on affine étale charts compatible on tests étale over both curves. -/
theorem exists_nodalEtaleAtlas
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (τ : NodalLineTransitions f) :
    ∃ (line : Mod[X]) (iso : ∀ (U : NodalSchemeChart f) (ha : IsAffine U.base)
    (he : IsRepresentableWith (HoldsViaSome @Etale) U.toBase),
    (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine),
    ∀ (U V : NodalSchemeChart f) (hu : IsAffine U.base)
    (eu : IsRepresentableWith (HoldsViaSome @Etale) U.toBase) (hv : IsAffine V.base)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)),
    Etale k_U → Etale k_V →
    nodalLineAtTest hX line U (iso U hu eu) k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V (iso V hv ev) k_V := by
  classical
  let I := {U : NodalSchemeChart f // IsAffine U.base ∧
    IsRepresentableWith (HoldsViaSome @Etale) U.toBase}
  let U : I → NodalSchemeChart f := fun a => a.val
  have hu (a : I) := nodalChart_toCurve_isRepresentableEtale (U a) a.property.2
  refine (nodalSchemeSlice_family hX τ U hu).elim fun L h => ?_
  refine h.elim fun b hb => ?_
  let cmp (V : NodalSchemeChart f) (hV : IsAffine V.base)
      (eV : IsRepresentableWith (HoldsViaSome @Etale) V.toBase) :
      (P(E[V.toCurve,hX,DM[V.curve]])).obj L ≅ V.etaleLine := by with_reducible exact b (⟨V, hV, eV⟩ : I)
  refine ⟨L, cmp, ?_⟩
  intro V W hV eV hW eW T i j e hi hj
  with_reducible exact hb (⟨V, hV, eV⟩ : I) (⟨W, hW, eW⟩ : I) T i j e hi hj

end HodgeAtoms
