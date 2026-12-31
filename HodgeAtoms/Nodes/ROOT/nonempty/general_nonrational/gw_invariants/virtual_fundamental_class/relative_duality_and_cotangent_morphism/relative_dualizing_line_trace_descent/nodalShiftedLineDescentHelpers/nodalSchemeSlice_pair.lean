module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_linear
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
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
/-- On scheme objects the transition between two marked charts induces a linear map of slice sections giving the prescribed action on every identity-chart evaluation. -/
theorem nodalSchemeSlice_pair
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
  choose i l p mark using nodalSchemeSlice_mark hX U hu d
  let ev := fun (a : I) (z : _) (u : D z ⟶ A a) (x : (M a).val.obj (op (Over.mk u))) =>
    etaleSectionPullbackPub (schemeStackMap (i a z u)) DM[(U a).curve] DM[z.1] (U a).etaleLine
      ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ (p a z u) x
  have step : ∀ (a b : I) (z : _) (u : D z ⟶ A a) (v : D z ⟶ A b),
      ∃ t : (M a).val.obj (op (Over.mk u)) ⟶ (M b).val.obj (op (Over.mk v)),
      ∀ x, ((τ.trans (U a) (U b) z.1 (i a z u) (i b z v)
        ((l a z u).symm ≪≫ l b z v)).hom.val.app
          (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom (ev a z u x) =
        ev b z v (t.hom x) := by
    intro a b z u v
    refine nodalSchemeSlice_linear (A := (M a).val.obj (op (Over.mk u)))
      (B := (M b).val.obj (op (Over.mk v))) (ev a z u) (ev b z v)
      ((τ.trans (U a) (U b) z.1 (i a z u) (i b z v)
        ((l a z u).symm ≪≫ l b z v)).hom.val.app
          (op (identityChart (AlgSpace.ofScheme.obj z.1))))
      (mark b z v).2.2.2.2 ?_ ?_ ?_
    · exact etaleSectionPullbackPub_add _ _ _ _ _ _ (p a z u)
    · exact etaleSectionPullbackPub_add _ _ _ _ _ _ (p b z v)
    intro r
    obtain ⟨_, _, hs⟩ := exists_structureSheaf_schemeChart_equiv (X := X)
      (D z) (U := z.1) (Iso.refl _)
    obtain ⟨g, hg⟩ := hs r
    have hr : (show ((ringCatSheaf (Oet[X])).over (A a)).obj.obj (op (Over.mk u))
        from chartRingSection X (D z) g) = r := by
      exact (chartRingSection_eq X (D z) g).trans hg
    clear hg
    subst r
    refine ⟨chartRingSection (schemeStack z.1) (identityChart (AlgSpace.ofScheme.obj z.1))
      (globalFunctionsMap (sliceMap (identityChart (AlgSpace.ofScheme.obj z.1))).hom g), ?_, ?_⟩
    · intro x
      refine (congrArg (ev a z u)
        (nodalSchemeSlice_smul hX (A a) (d a) (Over.mk u) (U a).etaleLine g x)).trans ?_
      refine (etaleSectionPullbackPub_smul (schemeStackMap (i a z u)) _ _ (U a).etaleLine _ _ (p a z u) g x).trans ?_
      rw [(mark a z u).2.2.2.1]
      rfl
    · intro x
      refine (congrArg (ev b z v)
        (nodalSchemeSlice_smul hX (A b) (d b) (Over.mk v) (U b).etaleLine g x)).trans ?_
      refine (etaleSectionPullbackPub_smul (schemeStackMap (i b z v)) _ _ (U b).etaleLine _ _ (p b z v) g x).trans ?_
      rw [(mark b z v).2.2.2.1]
      rfl
  choose t ht using step
  refine ⟨t, ?_⟩
  intro a b z j k l' r' u v p' q' _ _ hj hl hk hr hp hq x
  have hj' : j = i a z u := yoneda.map_injective (hj.symm.trans (mark a z u).2.1)
  have hk' : k = i b z v := yoneda.map_injective (hk.symm.trans (mark b z v).2.1)
  subst j k
  have hl' : l' = l a z u := eq_of_heq (hl.symm.trans (mark a z u).2.2.1)
  have hr' : r' = l b z v := eq_of_heq (hr.symm.trans (mark b z v).2.2.1)
  have hp' := spSectionPair_ext (A := AlgSpace.ofScheme.obj z.1)
    (B := AlgSpace.ofScheme.obj (U a).curve) (schemeStackMap (i a z u)) _ _ (s₁ := p') (s₂ := p a z u)
    (hp.trans (mark a z u).2.2.2.1.symm)
  have hq' := spSectionPair_ext (A := AlgSpace.ofScheme.obj z.1)
    (B := AlgSpace.ofScheme.obj (U b).curve) (schemeStackMap (i b z v)) _ _ (s₁ := q') (s₂ := p b z v)
    (hq.trans (mark b z v).2.2.2.1.symm)
  subst l' r' p' q'
  exact ht a b z u v x

end HodgeAtoms
