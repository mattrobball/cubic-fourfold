module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Bijections of lifted sections over two tests carry restriction to restriction when each is
identified with an injective map by four maps in a row that commute with restriction. -/
theorem chartFlatEval_restrict {A A' B B' C C' D D' L L' : Type 1} {P P' Q Q' : Type}
    (up : Q → L) (down : L → Q) (up' : Q' → L') (down' : L' → Q')
    (hd : ∀ x, down (up x) = x) (hd' : ∀ x, down' (up' x) = x)
    (u : A → B) (t : B → C) (c : C → D) (j : D → L)
    (u' : A' → B') (t' : B' → C') (c' : C' → D') (j' : D' → L')
    (e : ULift.{1} P ≃ A) (n : P → Q) (e' : ULift.{1} P' ≃ A') (n' : P' → Q')
    (rA : A → A') (rB : B → B') (rC : C → C') (rD : D → D') (rP : P → P') (rQ : Q → Q')
    (hu : ∀ x, u' (rA x) = rB (u x))
    (ht : ∀ x, t' (rB x) = rC (t x))
    (hc : ∀ x, c' (rC x) = rD (c x))
    (hj : ∀ x, j' (rD x) = up' (rQ (down (j x))))
    (hn : ∀ x, rQ (n x) = n' (rP x))
    (hi : Function.Injective n')
    (hs : ∀ x, j (c (t (u (e (ULift.up x))))) = up (n x))
    (hs' : ∀ x, j' (c' (t' (u' (e' (ULift.up x))))) = up' (n' x)) :
    ∀ x, e' (ULift.up (rP x)) = rA (e (ULift.up x)) := by
  intro x
  obtain ⟨⟨z⟩, hz⟩ := e'.surjective (rA (e ⟨x⟩))
  rw [← hz]
  apply congrArg e'
  apply ULift.ext
  apply hi
  have hz' := hs' z
  rw [hz, hu, ht, hc, hj, hs, hd] at hz'
  exact (hn x).symm.trans ((hd' _).symm.trans ((congrArg down' hz').trans (hd' _)))

/-- Transport of sections along an equality of module sheaves commutes with restriction. -/
theorem moduleSection_eqToHom_map {T : Type 1} [Category.{1} T] {K : GrothendieckTopology T}
    {O : Sheaf K RingCat.{1}} {M₁ M₂ : SheafOfModules.{1} O} (h : M₁ = M₂)
    {V V' : T} (f : V' ⟶ V) (z : M₁.val.obj (op V)) :
    (eqToHom (congrArg (fun M => M.val.obj (op V')) h)) (M₁.val.map f.op z) =
      M₂.val.map f.op ((eqToHom (congrArg (fun M => M.val.obj (op V)) h)) z) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a flat realization on tests commutes with restriction. -/
theorem flatRealizationEval_restrict {T : Type 1} [Category.{1} T] {K : GrothendieckTopology T}
    [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {O : Sheaf K RingCat.{1}} {U : Scheme.{0}} (project : T ⥤ Over U)
    (G : QuasicoherentSheaf U ⥤ SheafOfModules.{1} O)
    (ev : G ⋙ SheafOfModules.toSheaf O ⋙ sheafToPresheaf _ AddCommGrpCat.{1} ≅
      (SheafOfModules.isQuasicoherent U.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor U ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf U).obj ⋙
        (Functor.whiskeringLeft _ _ _).obj project.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1, 0})
    (M : QuasicoherentSheaf U) {V V' : T} (f : V' ⟶ V) (z : (G.obj M).val.obj (op V)) :
    (ev.hom.app M).app (op V') ((G.obj M).val.map f.op z) =
      ULift.up ((Scheme.Modules.bigPresheaf M.obj).map (project.map f).op
        ((ev.hom.app M).app (op V) z).down) :=
  ConcreteCategory.congr_hom ((ev.hom.app M).naturality f.op) z

/-- Native pullback to flat tests commutes with restriction, also when the base of the tests
is only equal to the scheme carrying the module. -/
theorem chartNativeFlatOpenSection_restrict_transport {U U' : Scheme.{0}} (h : U' = U)
    {V V' : Over U'} (f : V' ⟶ V) (M : QuasicoherentSheaf U) {W W' : U.Opens} (i : W' ⟶ W)
    (o : IsOpenImmersion V.hom) (o' : IsOpenImmersion V'.hom)
    (r : HEq V.hom.opensRange W) (r' : HEq V'.hom.opensRange W') (s : M.obj.val.obj (op W)) :
    (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).map f.op
        (chartNativeFlatOpenSection h V M W o r s) =
      chartNativeFlatOpenSection h V' M W' o' r' (M.obj.val.map i.op s) := by
  cases h
  exact chartNativeFlatOpenSection_restrict f M i.le o o' r r' s

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of Zariski sections with étale sections of a module commutes with restriction. -/
theorem etaleZariskiUnderlying_restrict (U : Scheme.{0})
    (E : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
      (schemeStack U).toSchPseudofunctor))) {W W' : U.Opens} (i : W' ⟶ W) :
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let u : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → E.val.obj (op (G.obj W)) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    let u' : (schemeEtaleZariskiModulePresheaf U E).obj (op W') → E.val.obj (op (G.obj W')) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W')) x
    ∀ y : (schemeEtaleZariskiModulePresheaf U E).obj (op W),
      u' ((schemeEtaleZariskiModulePresheaf U E).map i.op y) = E.val.map (G.map i).op (u y) := by
  intro tr G uD u u' y
  exact etaleZariskiDirectImage_map U E (AsSmall.equiv.functor.map i).op y

/-- Restriction in the module on the chart slice transported to the chart is restriction in the
original module. -/
theorem normalChartSliceModules_obj_val_map {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor} (φ : W' ⟶ W)
    (y : ((normalChartSliceModules hX Z).obj M).val.obj (op W)) :
    (show M.val.obj (op ((sliceChartFunctor hX Z).obj W')) from
      ((normalChartSliceModules hX Z).obj M).val.map φ.op y) =
      M.val.map ((sliceChartFunctor hX Z).map φ).op
        (show M.val.obj (op ((sliceChartFunctor hX Z).obj W)) from y) := by
  have key : ∀ {C' D' : Type 1} [Category.{1} C'] [Category.{1} D']
      {F' : C' ⥤ D'} {R₁ : C'ᵒᵖ ⥤ RingCat.{1}} {R₂ : D'ᵒᵖ ⥤ RingCat.{1}}
      {φ' : R₁ ⟶ F'.op ⋙ R₂} {M₁ : PresheafOfModules.{1} R₁} {M₂ : PresheafOfModules.{1} R₂}
      (_ : M₁ = (PresheafOfModules.pushforward φ').obj M₂) {Q Q' : C'} (k : Q' ⟶ Q)
      (x : M₁.obj (op Q)) (x' : M₂.obj (op (F'.obj Q))), HEq x x' →
        HEq (M₁.map k.op x) (M₂.map (F'.map k).op x') := by
    intro C' _ D' _ F' R₁ R₂ φ' M₁ M₂ h Q Q' k x x' hx
    subst h
    cases eq_of_heq hx
    rfl
  exact eq_of_heq (key (normalChartSliceModules_obj_val hX Z M) φ y y HEq.rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from Zariski sections on opens of the chart to sections on the slice commutes
with restriction. -/
theorem chartSliceUnderlying_restrict {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (chart : RelativeConeEmbeddingChart p)
    (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over
      (normalSheafChartEtaleObject chart).object)))
    {W W' : chart.U.Opens} (i : W' ⟶ W) :
    let Z := normalSheafChartEtaleObject chart
    let E := (normalChartSliceModules hX Z.object).obj M
    let U := chart.U
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let B := (sliceChartFunctor hX Z.object).obj (G.obj W)
    let B' := (sliceChartFunctor hX Z.object).obj (G.obj W')
    let eps := etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let l : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → M.val.obj (op B) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    let l' : (schemeEtaleZariskiModulePresheaf U E).obj (op W') → M.val.obj (op B') :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W')) x
    ∀ y : (schemeEtaleZariskiModulePresheaf U E).obj (op W),
      l' ((schemeEtaleZariskiModulePresheaf U E).map i.op y) =
        M.val.map ((sliceChartFunctor hX Z.object).map (G.map i)).op (l y) := by
  intro Z E U tr G B B' eps uD l l' y
  exact (etaleZariskiDirectImage_map U E (AsSmall.equiv.functor.map i).op y).trans
    (normalChartSliceModules_obj_val_map hX Z.object M _ (l y))

end HodgeAtoms.Stack
