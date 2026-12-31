module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_restrict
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
/-- On the slices of any family of nodal charts étale over the stack, the line transitions define linear section maps on scheme objects, natural in both marked legs, with identity and cocycle laws. On identity-chart pullbacks these maps act by the given transition for the composite marking. -/
theorem nodalSchemeSlice_cocycle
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
    ∃ t : ∀ (a b : I) (z : _) (u : D z ⟶ A a) (v : D z ⟶ A b),
        (M a).val.obj (op (Over.mk u)) ⟶ (M b).val.obj (op (Over.mk v)),
    (∀ (a b : I) (z w : _) (g : D w ⟶ D z) (u : D z ⟶ A a) (v : D z ⟶ A b)
      (u' : D w ⟶ A a) (v' : D w ⟶ A b) (hi : g ≫ u = u') (hj : g ≫ v = v')
      (x : (M a).val.obj (op (Over.mk u))),
      (t a b w u' v').hom (((M a).val.map (Over.homMk g hi : Over.mk u' ⟶ Over.mk u).op).hom x) =
        ((M b).val.map (Over.homMk g hj : Over.mk v' ⟶ Over.mk v).op).hom ((t a b z u v).hom x)) ∧
    (∀ (a : I) (z : _) (u : D z ⟶ A a), t a a z u u = 𝟙 _) ∧
    (∀ (a b c : I) (z : _) (u : D z ⟶ A a) (v : D z ⟶ A b) (w : D z ⟶ A c),
      t a b z u v ≫ t b c z v w = t a c z u w) ∧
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
      ∀ x : (M a).val.obj (op (Over.mk u)),
      ((τ.trans (U a) (U b) z.1 i j (l.symm ≪≫ r)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
        (etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
          ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p x) =
      etaleSectionPullbackPub (schemeStackMap j) DM[(U b).curve] DM[z.1] (U b).etaleLine
        ((sliceForgetFunctor hX (A b)).obj (Over.mk v)) _ q ((t a b z u v).hom x) := by
  intro A d D M
  obtain ⟨t, ht⟩ := nodalSchemeSlice_pair hX τ U hu d
  have mark := nodalSchemeSlice_mark hX U hu d
  refine ⟨t, nodalSchemeSlice_restrict hX τ U hu d t ht, ?_, ?_, ht⟩
  · intro a z u
    obtain ⟨i, l, p, ei, ui, ul, hp, ep⟩ := mark a z u
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    apply ep.injective
    have h := ht a a z i i l l u u p p ei ei ui ul ui ul hp hp x
    rw [Iso.symm_self_id, τ.identity] at h
    exact h.symm
  · intro a b c z u v w
    obtain ⟨i, l, p, ei, ui, ul, hp, ep⟩ := mark a z u
    obtain ⟨j, r, q, ej, vj, vr, hq, eq⟩ := mark b z v
    obtain ⟨k, s, o, ek, wk, ws, ho, eo⟩ := mark c z w
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    apply eo.injective
    have h₁ := ht a b z i j l r u v p q ei ej ui ul vj vr hp hq x
    have h₂ := ht b c z j k r s v w q o ej ek vj vr wk ws hq ho ((t a b z u v).hom x)
    have h₃ := ht a c z i k l s u w p o ei ek ui ul wk ws hp ho x
    have hcomp := τ.comp (U a) (U b) (U c) z.1 i j k (l.symm ≪≫ r) (r.symm ≪≫ s)
    have hcell : (l.symm ≪≫ r) ≪≫ (r.symm ≪≫ s) = l.symm ≪≫ s := by
      apply Iso.ext
      simp
    rw [hcell] at hcomp
    rw [← hcomp] at h₃
    exact h₂.symm.trans ((congrArg (fun y => ((τ.trans (U b) (U c) z.1 j k
      (r.symm ≪≫ s)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom y)
      h₁.symm).trans h₃)

end HodgeAtoms
