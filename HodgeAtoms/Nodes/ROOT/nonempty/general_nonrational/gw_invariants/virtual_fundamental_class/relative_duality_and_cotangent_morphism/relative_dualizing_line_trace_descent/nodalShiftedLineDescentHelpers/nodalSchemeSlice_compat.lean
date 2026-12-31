module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.moduleMap_of_coverDense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineAtTest_compat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeCoverDense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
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
private theorem nodalSchemeSlice_conjugate {X : StackInGroupoids.{u}}
    {M N M' N' : Mod[X]} (F G : M ⟶ N) (F' G' : M' ⟶ N')
    (l : M' ≅ M) (r : N' ≅ N)
    (hF : F' ≫ r.hom = l.hom ≫ F) (hG : G' ≫ r.hom = l.hom ≫ G)
    (W : Site(X))
    (ht : ∀ x : M'.val.obj (op W), (F'.val.app (op W)).hom x = (G'.val.app (op W)).hom x)
    (x : M.val.obj (op W)) :
    (F.val.app (op W)).hom x = (G.val.app (op W)).hom x := by
  have eF : F = l.inv ≫ F' ≫ r.hom := by rw [hF, Iso.inv_hom_id_assoc]
  have eG : G = l.inv ≫ G' ≫ r.hom := by rw [hG, Iso.inv_hom_id_assoc]
  rw [eF, eG]
  exact congrArg (fun y => (r.hom.val.app (op W)).hom y)
    (ht ((l.inv.val.app (op W)).hom x))

private theorem nodalSchemeSlice_detect {T : Scheme.{u}} {M₁ M₂ : Mod[schemeStack T]}
    (F G : M₁ ⟶ M₂)
    (ht : ∀ (W : Scheme.{u}) (p : W ⟶ T), Etale p →
      let D := op (identityChart (AlgSpace.ofScheme.obj W))
      let Pp := Sheaf.modulePullback.{u+1} _ _ E[schemeStackMap p, DM[T], DM[W]]
      ∀ x : (Pp.obj M₁).val.obj D,
        ((Pp.map F).val.app D).hom x = ((Pp.map G).val.app D).hom x) : F = G := by
  apply SheafOfModules.hom_ext
  let pDense := inducedFunctor (fun z : (Σ W : Scheme.{u},
      {g : StackInGroupoids.Hom (schemeStack W) (schemeStack T) //
        IsRepresentableWith (HoldsViaSome @Etale) g}) =>
    (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(schemeStack T)))
  have hcov : pDense.IsCoverDense (etaleTopology (schemeStack T).toSchPseudofunctor) :=
    nodalSchemeCoverDense (schemeStack T)
  refine Stack.moduleMap_ext_of_coverDense (p := pDense)
    (J := etaleTopology (schemeStack T).toSchPseudofunctor)
    (R := (ringCatSheaf (Oet[schemeStack T])).obj) M₂.isSheaf F.val G.val ?_
  intro z m
  rcases z with ⟨W, k, hk⟩
  have hpEx : ∃ p : W ⟶ T, schemeStackMap p = k ∧ Etale p := by
    refine ⟨yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T) k), ?_, ?_⟩
    · exact HodgeAtoms.Stack.schemeStackMap_preimage_homOfStrongTrans k
    · refine HodgeAtoms.Stack.etale_of_isRepresentableWith_etale_schemeStackMap _ ?_
      rw [HodgeAtoms.Stack.schemeStackMap_preimage_homOfStrongTrans k]
      exact hk
  obtain ⟨p, hk_eq, hpEt⟩ := hpEx
  subst k
  let A : Site(schemeStack T) := ⟨AlgSpace.ofScheme.obj W, schemeStackMap p, hk⟩
  let B := identityChart (AlgSpace.ofScheme.obj W)
  let q := chartIdentityPair DM[T] A
  apply (chartIdentityPair_pullback_bijective DM[T] A M₂).injective
  have hf := etaleSectionPullbackPub_naturality_pub (schemeStackMap p) DM[T] DM[W] F A B q m
  have hg := etaleSectionPullbackPub_naturality_pub (schemeStackMap p) DM[T] DM[W] G A B q m
  exact hf.trans ((ht W p hpEt _).trans hg.symm)

private theorem nodalSchemeSlice_of_pull {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (L : Mod[X]) {T : Scheme.{u}}
    (f : StackInGroupoids.Hom (schemeStack T) X)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    {N : Mod[schemeStack T]} (m n : (P(E[f,hX,DM[T]])).obj L ⟶ N) :
    let A : Site(X) := ⟨AlgSpace.ofScheme.obj T, f, hf⟩
    let D := identityChart (AlgSpace.ofScheme.obj T)
    (∀ y : L.val.obj (op A),
      (m.val.app (op D)).hom (etaleSectionPullbackPub f hX DM[T] L A D (chartIdentityPair hX A) y) =
      (n.val.app (op D)).hom (etaleSectionPullbackPub f hX DM[T] L A D (chartIdentityPair hX A) y)) →
    ∀ x : ((P(E[f,hX,DM[T]])).obj L).val.obj (op D),
      (m.val.app (op D)).hom x = (n.val.app (op D)).hom x := by
  intro A D h x
  have hi : IsIso (chartIdentityPair hX A).1 := by
    rw [chartIdentityPair_fst]
    suffices IsIso (sliceMap (identityChart (AlgSpace.ofScheme.obj T))) from this
    rw [identityChart_eq]
    exact inferInstanceAs (IsIso (𝟙 (AlgSpace.ofScheme.obj T)))
  have surj := (etaleSectionPullbackPub_bijective_of_isIso (X := X) (Y := schemeStack T)
    hX DM[T] f hf L A D (chartIdentityPair hX A)).surjective
  exact (surj.forall (p := fun z => (m.val.app (op D)).hom z = (n.val.app (op D)).hom z)).mpr h x

private theorem nodalSchemeSlice_refl
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (L : Mod[X])
    (U V : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    (T : Scheme.{u}) (i : T ⟶ U.curve) (j : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap i).vcomp U.toCurve,
      (schemeStackMap j).vcomp V.toCurve)) :
    let l : Cell(schemeStack T, X; (schemeStackMap i).vcomp U.toCurve,
      (schemeStackMap i).vcomp U.toCurve) := Iso.refl _
    ((etaleModuleTwoIso l hX DM[T]).hom.app L ≫ nodalLineAtTest hX L U b i) ≫
      (τ.trans U V T i j (l.symm ≪≫ e)).hom =
      nodalLineAtTest hX L U b i ≫ (τ.trans U V T i j e).hom := by
  intro l
  have he : l.symm ≪≫ e = e := Iso.ext (Category.id_comp e.hom)
  have hl : (etaleModuleTwoIso l hX DM[T]).hom.app L = 𝟙 _ :=
    congrArg (fun a => a.hom.app L)
      (etaleModuleTwoIso_refl ((schemeStackMap i).vcomp U.toCurve) hX DM[T])
  rw [he, hl, Category.id_comp]

private theorem nodalSchemeSlice_top
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (L : Mod[X])
    (U V : NodalSchemeChart f)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) U.toCurve)
    (_hv : IsRepresentableWith (HoldsViaSome @Etale) V.toCurve)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    (c : (P(E[V.toCurve,hX,DM[V.curve]])).obj L ≅ V.etaleLine)
    (h : ∀ (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g})) (i : z.1 ⟶ U.curve) (j : z.1 ⟶ V.curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp U.toCurve))
      (r : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap j).vcomp V.toCurve)),
      Etale i → Etale j → ∀ x : L.val.obj (op (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))),
      ((τ.trans U V z.1 i j (l.symm ≪≫ r)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
        ((((etaleModuleTwoIso l hX DM[z.1]).hom.app L ≫ nodalLineAtTest hX L U b i).val.app
        (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
          (etaleSectionPullbackPub z.2.val hX DM[z.1] L (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) _
            (chartIdentityPair hX (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))) x)) =
      (((etaleModuleTwoIso r hX DM[z.1]).hom.app L ≫ nodalLineAtTest hX L V c j).val.app
        (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
          (etaleSectionPullbackPub z.2.val hX DM[z.1] L (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) _
            (chartIdentityPair hX (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))) x))
    (T : Scheme.{u}) (i : T ⟶ U.curve) (j : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap i).vcomp U.toCurve,
      (schemeStackMap j).vcomp V.toCurve)) (hi : Etale i) (hj : Etale j) :
    let D := op (identityChart (AlgSpace.ofScheme.obj T))
    ∀ x : ((P(E[(schemeStackMap i).vcomp U.toCurve,hX,DM[T]])).obj L).val.obj D,
      ((nodalLineAtTest hX L U b i ≫ (τ.trans U V T i j e).hom).val.app D).hom x =
      (((etaleModuleTwoIso e hX DM[T]).hom.app L ≫ nodalLineAtTest hX L V c j).val.app D).hom x := by
  intro D x
  let f := (schemeStackMap i).vcomp U.toCurve
  have hf : IsRepresentableWith (HoldsViaSome @Etale) f :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale i) hu
  let l : Cell(schemeStack T, X; f, (schemeStackMap i).vcomp U.toCurve) := Iso.refl _
  have he := nodalSchemeSlice_refl hX τ L U V b T i j e
  rw [← he]
  refine nodalSchemeSlice_of_pull hX L (T := T) f hf _ _ ?_ x
  intro y
  exact h ⟨T,f,hf⟩ i j l e hi hj y

/-- For two nodal charts étale over the stack, if the pulled comparisons agree via the transition on all identity-chart sections pulled from marked étale scheme tests, they agree as module maps on every test étale over both curves. -/
theorem nodalSchemeSlice_compat
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (L : Mod[X])
    (U V : NodalSchemeChart f)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) U.toCurve)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) V.toCurve)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    (c : (P(E[V.toCurve,hX,DM[V.curve]])).obj L ≅ V.etaleLine)
    (h : ∀ (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g})) (i : z.1 ⟶ U.curve) (j : z.1 ⟶ V.curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp U.toCurve))
      (r : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap j).vcomp V.toCurve)),
      Etale i → Etale j → ∀ x : L.val.obj (op (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))),
      ((τ.trans U V z.1 i j (l.symm ≪≫ r)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
        ((((etaleModuleTwoIso l hX DM[z.1]).hom.app L ≫ nodalLineAtTest hX L U b i).val.app
        (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
          (etaleSectionPullbackPub z.2.val hX DM[z.1] L (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) _
            (chartIdentityPair hX (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))) x)) =
      (((etaleModuleTwoIso r hX DM[z.1]).hom.app L ≫ nodalLineAtTest hX L V c j).val.app
        (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
          (etaleSectionPullbackPub z.2.val hX DM[z.1] L (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) _
            (chartIdentityPair hX (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))) x))
    (T : Scheme.{u}) (i : T ⟶ U.curve) (j : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap i).vcomp U.toCurve,
      (schemeStackMap j).vcomp V.toCurve)) (hi : Etale i) (hj : Etale j) :
    nodalLineAtTest hX L U b i ≫ (τ.trans U V T i j e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app L ≫ nodalLineAtTest hX L V c j := by
  refine nodalSchemeSlice_detect (T := T) _ _ ?_
  intro W p hp D Pp x
  obtain ⟨l, r, hF, hG⟩ := nodalLineAtTest_pullback_square hX τ L U V b c T i j e p
  refine nodalSchemeSlice_conjugate (X := schemeStack W) _ _ _ _ l r hF hG
    (identityChart (AlgSpace.ofScheme.obj W)) ?_ x
  exact nodalSchemeSlice_top hX τ L U V hu hv b c h W (p ≫ i) (p ≫ j)
    (nodalTestRestrictCell U V p i j e) (by infer_instance) (by infer_instance)

end HodgeAtoms
