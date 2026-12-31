module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_top_sections

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_smul
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Sheaf
set_option quotPrecheck false in
local notation "sectionK(" T ")" =>
  (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
    ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
    ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj ⊤
/-- Compare two evaluations, one of which agrees at every section pair. -/
private theorem nativeSectionPair_compare {S T : Scheme.{u}} {g : S ⟶ T}
    {A : T.Modules} {B : S.Modules} {c : (Scheme.Modules.pullback g).obj A ⟶ B}
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))}
    {d : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj N}
    {b : Γ(A, ⊤) ≃+ M.val.obj (op (sectionK(T)))}
    {b' : Γ(B, ⊤) ≃+ N.val.obj (op (sectionK(S)))}
    (h : nativeSectionPair g A B c M N d b b')
    (s : Γ(A, ⊤)) (x : M.val.obj (op (sectionK(T)))) (y : N.val.obj (op (sectionK(S))))
    (hx : x = b s) :
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    (∀ (d' : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj N),
      d' = d → ∀ (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor),
      V = K T → ∀ (m : M.val.obj (op V)), HEq m x → ∀ (w : P.obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N),
      HEq w (d'.val.app (op V) m) → ∀ t : (P.obj V).obj.obj (op (K S)), y = w.hom.app (op (K S)) t) →
      b' (c.app ⊤ (g.pullbackSections A ⊤ s)) = y := by
  subst x
  intro K P hw
  exact (nativeSectionPair_eval h).elim fun t ht => (ht s).trans (hw d rfl (K T) rfl _ HEq.rfl _ HEq.rfl t).symm

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Compare after identifying the étale map as the adjoint of the given pullback map. -/
private theorem nativeSectionPair_adjoint {S T : Scheme.{u}} {g : S ⟶ T}
    {A : T.Modules} {B : S.Modules} {c : (Scheme.Modules.pullback g).obj A ⟶ B}
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))}
    (φ₀ : (modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).obj M ⟶ N)
    {b : Γ(A, ⊤) ≃+ M.val.obj (op (sectionK(T)))}
    {b' : Γ(B, ⊤) ≃+ N.val.obj (op (sectionK(S)))}
    (h : nativeSectionPair g A B c M N (nativeSectionPair_adjBridge g
      (modulePullbackDirectImageAdjunction.{u+1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))) φ₀) b b')
    (s : Γ(A, ⊤)) (x : M.val.obj (op (sectionK(T)))) (y : N.val.obj (op (sectionK(S))))
    (hx : x = b s) :
    let _K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let _P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    (∀ (T₁ : Scheme.{u}) (_eT : T₁ = T)
    (S₁ : Scheme.{u}) (_eS : S₁ = S)
    (hT : IsDeligneMumford (schemeStack T₁)) (hS : IsDeligneMumford (schemeStack S₁))
    (b : S₁ ⟶ T₁) (_eb : HEq b g)
    (P : (AlgebraicSpaceEtaleObject (schemeStack T₁).toSchPseudofunctor) ⥤
      Sheaf (etaleTopology (schemeStack S₁).toSchPseudofunctor) (Type (u + 1)))
    (_eP : P = sectionPairFunctor (schemeStackMap b) hT hS)
    (g : Sheaf.RingedToposMorphism (structureSheafCommRing (schemeStack T₁).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S₁).toSchPseudofunctor))
    (_eg : g = inducedEtaleRingedToposMorphism (schemeStackMap b) hT hS)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T₁).toSchPseudofunctor)))
    (_eA : HEq A M)
    (B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack S₁).toSchPseudofunctor)))
    (_eB : HEq B N)
    (V : AlgebraicSpaceEtaleObject (schemeStack T₁).toSchPseudofunctor) (_eV : HEq V (sectionK(T₁)))
    (V' : AlgebraicSpaceEtaleObject (schemeStack S₁).toSchPseudofunctor) (_eV' : HEq V' (sectionK(S₁)))
    (m : A.val.obj (op V)) (_em : HEq m x)
    (n : B.val.obj (op V')) (_en : HEq n y)
    (φ : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing (schemeStack T₁).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack S₁).toSchPseudofunctor) g).obj A ⟶ B)
    (_eφ : HEq φ φ₀)
    (d : A ⟶ (Sheaf.moduleDirectImage g).obj B)
    (_ed : d = (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing (schemeStack T₁).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S₁).toSchPseudofunctor) g).homEquiv A B φ)
    (w : P.obj V ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing (schemeStack S₁).toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology (schemeStack S₁).toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).obj B)
    (_ew : HEq w (d.val.app (op V) m))
    (t : (P.obj V).obj.obj (op V')), n = w.hom.app (op V') t) →
      b' (c.app ⊤ (g.pullbackSections A ⊤ s)) = y := by
  intro K P hw
  refine nativeSectionPair_compare h s x y hx ?_
  intro d' hd V hV m hm w ew t
  exact hw T rfl S rfl _ _ g HEq.rfl P rfl _ rfl M HEq.rfl N HEq.rfl
    V (heq_of_eq hV) (K S) HEq.rfl m hm y HEq.rfl φ₀ HEq.rfl d'
    (hd.trans (nativeSectionPair_adjEq g _ φ₀)) w ew t

attribute [local instance] CategoryTheory.uliftCategory

private def isInitial_cast_yoneda_elements {C : Type*} [Category C]
    {F : Cᵒᵖ ⥤ Type*} (X : C) (h : F = yoneda.obj X) :
    IsInitial (h.symm ▸ Functor.Elements.initialYonedaObj X) := by
  cases h
  exact Functor.Elements.isInitialYonedaObj X

/-- On a scheme chart, evaluation of a compatible family at the identity point, compared
with the chart restriction of the module, is additive, scalar-linear along the structure
sheafification map, bijective, and natural in the chart. -/
theorem chartEval_of_representModels {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (hM0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M0)
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (R : RepresentModels hX M0 hM0) :
    let obj := fun y : X.toSchPseudofunctor.CoGrothendieck =>
      (⟨R.F0 y, R.hF0 y⟩ : FiniteLocallyFreeSheaf y.base)
    let E := stackFiniteLocallyFree_ofTrans (Z := X) obj R.tr R.hid R.hcomp
    let J := etaleTopology X.toSchPseudofunctor
    let R₀ := structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}
    let Rsh := structureSheaf X.toSchPseudofunctor
    let α : R₀ ⟶ Rsh.obj := CategoryTheory.toSheafify J R₀
    ∃ e : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op (nativeTestSchemeChart x hx)) →
          L0.val.obj (op (nativeTestSchemeChart x hx)),
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (s t : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (s + t) = e x hx s + e x hx t) ∧
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (ρ : R₀.obj (op (nativeTestSchemeChart x hx)))
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (ρ • s) = ((α.app (op (nativeTestSchemeChart x hx))).hom ρ) • e x hx s) ∧
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        Function.Bijective (e x hx)) ∧
      (∀ {T' T : Scheme.{u}} (x' : StackInGroupoids.Hom (schemeStack T') X)
        (hx' : IsRepresentableWith (HoldsViaSome @Etale) x')
        (x : StackInGroupoids.Hom (schemeStack T) X)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x' hx' ⟶ nativeTestSchemeChart x hx)
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x' hx' ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) =
          L0.val.map f.op (e x hx s)) := by
  intro obj E J R₀ Rsh α
  let P := stackFiniteLocallyFree_etalePresheaf E.carrier
  refine (stackFiniteLocallyFree_etalePresheaf_initial (Z := X) obj R.tr R.hid R.hcomp).elim
    fun ev hev => ?_
  refine (represent_topSections_of_representModels hX L0 M0 hM0 θ R).elim fun b hb => ?_
  let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
  let M := fun y : X.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)
  choose C hC using fun (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) =>
    etalePostcompPullbackIso_exists_evalForm hX
      (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
      (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
      (etalePostcomp_isContinuous hX (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
  let e : ∀ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (j : U.V.obj.Elements),
      IsInitial j → (L0.val.obj (op U) ≃+
        (M (etaleElemToCoGroth U j)).val.obj (op (K (etaleElemToCoGroth U j).base))) :=
    fun U j i => initialSectionsEquivOf hX L0 U j i (C U j i)
  let ψ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) : P.obj (op U) ≃+ L0.val.obj (op U) :=
    ((ev U j i).trans (b (etaleElemToCoGroth U j))).trans (e U j i).symm
  have hψ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) (s : P.obj (op U)) :
      e U j i (ψ U j i s) = b (etaleElemToCoGroth U j) (ev U j i s) :=
    (e U j i).apply_symm_apply _
  have hsc (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) (ρ : R₀.obj (op U)) (s : P.obj (op U)) :
      ψ U j i (ρ • s) = (α.app (op U)).hom ρ • ψ U j i s := by
    apply (e U j i).injective
    refine (hψ U j i _).trans (Eq.trans ?_ (initialSectionsEquivOf_smul hX L0 U j i (C U j i) ρ (ψ U j i s)).symm)
    rw [hev.1 U j i ρ s, hψ U j i s]
    exact hb.1 (etaleElemToCoGroth U j) (etaleGlobalEval U j ρ) (ev U j i s)
  have hnat {W U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W ⟶ U)
      (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
      (s : P.obj (op U)) :
      ψ W k l (P.map f.op s) = L0.val.map f.op (ψ U j i s) := by
    let a := etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
    have ha : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (obj (etaleElemToCoGroth U j))).symm ≫ (R.tr a).hom.hom = R.phi a := by
      rw [R.htr a, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply (e W k l).injective
    refine (hψ W k l _).trans ?_
    have h := hev.2 f k l j i s
    dsimp only at h
    erw [h, ha]
    refine nativeSectionPair_adjoint (g := a.base)
      (M := M (etaleElemToCoGroth U j)) (N := M (etaleElemToCoGroth W k))
      (A := R.F0 (etaleElemToCoGroth U j)) (B := R.F0 (etaleElemToCoGroth W k))
      (c := R.phi a) (b := b (etaleElemToCoGroth U j)) (b' := b (etaleElemToCoGroth W k))
      (projectiveBundleEtaleBaseChange hX L0 a).inv (hb.2 a) (ev U j i s) _ _ (hψ U j i s) ?_
    exact initialSectionsEquivOf_restrict hX L0 f k l j i (C U j i) (C W k l)
      (hC U j i) (hC W k l) (ψ U j i s)
  have hV0 : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      (nativeTestSchemeChart x hx).V.obj = yoneda.obj T := by
    intro T x hx
    rw [nativeTestSchemeChart_eq]
    rfl
  let j0 : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      Functor.Elements ((nativeTestSchemeChart x hx).V.obj) :=
    fun {T} x hx => (hV0 x hx).symm ▸ Functor.Elements.initialYonedaObj T
  have hj0 : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      IsInitial (j0 x hx) := by
    intro T x hx
    exact isInitial_cast_yoneda_elements T (hV0 x hx)
  let φ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) X)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :=
    ψ (nativeTestSchemeChart x hx) (j0 x hx) (hj0 x hx)
  refine ⟨fun x hx => φ x hx, fun x hx s t => (φ x hx).map_add s t, ?_,
    fun x hx => (φ x hx).bijective, ?_⟩
  · intro T x hx ρ s
    exact hsc (nativeTestSchemeChart x hx) (j0 x hx) (hj0 x hx) ρ s
  intro T' T x' hx' x hx f s
  exact hnat f (j0 x' hx') (hj0 x' hx') (j0 x hx) (hj0 x hx) s

end HodgeAtoms.Stack
