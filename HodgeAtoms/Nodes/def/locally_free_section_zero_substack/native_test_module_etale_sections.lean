module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjNativeComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_etale_gluing
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_cover

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The compatible sections of the native test modules agree locally with the given module. -/
@[blueprint "native_test_module_etale_sections"]
theorem nativeTestModule_etaleSections
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {r : ℕ} (hL : EtaleModuleHasRank L r) :
    let obj := fun x : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestModule hY L hL (projectiveBundlePoint x)
    let tr : ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        (FiniteLocallyFreeSheaf.pullback a.base).obj (obj x) ≅ obj x' :=
      fun {_ _} a => stackProjNativeComparison Y hY L hL a
    ∀ (hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x))
      (hc : ∀ {x'' x' x : Y.toSchPseudofunctor.CoGrothendieck}
        (a : x'' ⟶ x') (b : x' ⟶ x), tr (a ≫ b) =
          ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj x) ≪≫
            (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a),
    let E := stackFiniteLocallyFree_ofTrans (Z := Y) obj tr hi hc
    let J := etaleTopology Y.toSchPseudofunctor
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}
    let R := structureSheaf Y.toSchPseudofunctor
    let α : R₀ ⟶ R.obj := CategoryTheory.toSheafify J R₀
    ∃ c : stackFiniteLocallyFree_etalePresheaf E.carrier ⟶
        (PresheafOfModules.restrictScalars α).obj L.val,
      Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map c) ∧
      Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map c) := by
  intro obj tr hi hc E J R₀ R α
  obtain ⟨e, he_add, he_smul, he_bij, he_nat⟩ := nativeTestModule_chartEval hY L hL hi hc
  have he_add' : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (s t : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
        (op (nativeTestSchemeChart x hx))),
      e x hx (s + t) = e x hx s + e x hx t := he_add
  have he_smul' : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (ρ : R₀.obj (op (nativeTestSchemeChart x hx)))
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
        (op (nativeTestSchemeChart x hx))),
      e x hx (ρ • s) = ((α.app (op (nativeTestSchemeChart x hx))).hom ρ) • e x hx s := he_smul
  have hglue : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)),
      ∃! ℓ : L.val.obj (op U), ∀ {T : Scheme.{u}}
        (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x hx ⟶ U),
        L.val.map f.op ℓ =
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) :=
    fun U s => nativeTestModule_etaleGluing hY L hL hi hc e he_add he_smul he_nat U s
  let cApp : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U) → L.val.obj (op U) :=
    fun U s => Classical.choose (hglue U s)
  have cApp_spec : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)) {T : Scheme.{u}}
      (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (f : nativeTestSchemeChart x hx ⟶ U),
      L.val.map f.op (cApp U s) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) :=
    fun U s => (Classical.choose_spec (hglue U s)).1
  have cApp_unique : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U))
      (ℓ : L.val.obj (op U)),
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x hx ⟶ U),
        L.val.map f.op ℓ =
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s)) →
      ℓ = cApp U s :=
    fun U s ℓ hℓ => (Classical.choose_spec (hglue U s)).2 ℓ hℓ
  have cApp_nat : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (g : W ⟶ U)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)),
      cApp W ((stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op s) =
        L.val.map g.op (cApp U s) := by
    intro W U g s
    refine (cApp_unique W ((stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op s)
      (L.val.map g.op (cApp U s)) ?_).symm
    intro T x hx f
    have eL : L.val.map f.op (L.val.map g.op (cApp U s)) =
        L.val.map (f ≫ g).op (cApp U s) := by
      rw [op_comp, PresheafOfModules.map_comp_apply]
    have eP : (stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op
        ((stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op s) =
        (stackFiniteLocallyFree_etalePresheaf E.carrier).map (f ≫ g).op s := by
      rw [op_comp, PresheafOfModules.map_comp_apply]
    rw [eL, cApp_spec, eP]
  have cApp_add : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s t : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)),
      cApp U (s + t) = cApp U s + cApp U t := by
    intro U s t
    refine (cApp_unique U (s + t) (cApp U s + cApp U t) ?_).symm
    intro T x hx f
    have step1 : L.val.map f.op (cApp U s + cApp U t) =
        L.val.map f.op (cApp U s) + L.val.map f.op (cApp U t) :=
      map_add ((L.val.map f.op).hom) (cApp U s) (cApp U t)
    have step2 : L.val.map f.op (cApp U s) + L.val.map f.op (cApp U t) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) +
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op t) :=
      congrArg₂ (· + ·) (cApp_spec U s x hx f) (cApp_spec U t x hx f)
    have step3 : e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) +
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op t) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s +
          (stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op t) :=
      (he_add' x hx _ _).symm
    have step4 : e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s +
          (stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op t) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op (s + t)) := by
      congr 1
      exact (map_add ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op).hom s t).symm
    exact step1.trans (step2.trans (step3.trans step4))
  have cApp_smul : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (ρ : R₀.obj (op U))
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)),
      cApp U (ρ • s) = ((α.app (op U)).hom ρ) • cApp U s := by
    intro U ρ s
    refine (cApp_unique U (ρ • s) (((α.app (op U)).hom ρ) • cApp U s) ?_).symm
    intro T x hx f
    have hα : (α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)
        = ((R.obj.map f.op).hom) ((α.app (op U)).hom ρ) := by
      have h := congrFun (congrArg (fun φ => φ.hom) (α.naturality f.op)) ρ
      simpa only [RingCat.hom_comp, RingHom.comp_apply] using h
    have step1 : L.val.map f.op (((α.app (op U)).hom ρ) • cApp U s) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          L.val.map f.op (cApp U s) := by
      rw [map_smul]
      show (((R.obj.map f.op).hom ((α.app (op U)).hom ρ)) •
          (L.val.map f.op (cApp U s))) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          (L.val.map f.op (cApp U s))
      rw [← hα]
    have step2 : ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          L.val.map f.op (cApp U s) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) :=
      congrArg (fun y => ((α.app (op (nativeTestSchemeChart x hx))).hom
        ((R₀.map f.op).hom ρ)) • y) (cApp_spec U s x hx f)
    have step3 : ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) =
        e x hx (((R₀.map f.op).hom ρ) •
          ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s)) :=
      (he_smul' x hx _ _).symm
    have step4 : e x hx (((R₀.map f.op).hom ρ) •
          ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s)) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op (ρ • s)) := by
      congr 1
      exact (((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op).hom.map_smul_of_tower
        (R := R₀.obj (op U)) ρ s).symm
    exact step1.trans (step2.trans (step3.trans step4))
  have cApp_chart : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
        (op (nativeTestSchemeChart x hx))),
      cApp (nativeTestSchemeChart x hx) s = e x hx s := by
    intro T x hx s
    refine (cApp_unique _ s (e x hx s) ?_).symm
    intro T' x' hx' f
    exact (he_nat x' hx' x hx f s).symm
  have he_zero : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      e x hx 0 = 0 := by
    intro T x hx
    have h := he_add' x hx (0 : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
      (op (nativeTestSchemeChart x hx))) 0
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  have cApp_zero : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor), cApp U 0 = 0 := by
    intro U
    refine (cApp_unique U 0 0 ?_).symm
    intro T x hx f
    rw [map_zero, map_zero]
    exact (he_zero x hx).symm
  let c : stackFiniteLocallyFree_etalePresheaf E.carrier ⟶
      (PresheafOfModules.restrictScalars α).obj L.val :=
    PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := cApp U.unop
            map_zero' := cApp_zero U.unop
            map_add' := fun s t => cApp_add U.unop s t }
        naturality := by
          intro U W f
          apply AddCommGrpCat.hom_ext
          ext s
          exact cApp_nat f.unop s }
      (fun U ρ s => cApp_smul U.unop ρ s)
  refine ⟨c, ?_, ?_⟩
  · constructor
    intro U a b hab
    have hab' : cApp U.unop a = cApp U.unop b := by
      change (c.app U) a = (c.app U) b at hab
      exact hab
    refine J.superset_covering ?_ (nativeTestModule_chartCover U.unop)
    intro W f hf
    rw [Sieve.generate_apply] at hf
    obtain ⟨Z, h, g, hg, rfl⟩ := hf
    rw [nativeTestChartPresieve_iff] at hg
    obtain ⟨T, x, hx, rfl⟩ := hg
    rw [Presheaf.equalizerSieve_apply]
    have eP : ∀ y : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U.unop),
        (stackFiniteLocallyFree_etalePresheaf E.carrier).map (h ≫ g).op y =
          (stackFiniteLocallyFree_etalePresheaf E.carrier).map h.op
            ((stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op y) := by
      intro y
      rw [op_comp, PresheafOfModules.map_comp_apply]
    have hg_eq : (stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op a =
        (stackFiniteLocallyFree_etalePresheaf E.carrier).map g.op b := by
      apply (he_bij x hx).1
      exact (cApp_chart x hx _).symm.trans ((cApp_nat g a).trans
        ((congrArg (L.val.map g.op) hab').trans
          ((cApp_nat g b).symm.trans (cApp_chart x hx _))))
    show (stackFiniteLocallyFree_etalePresheaf E.carrier).map (h ≫ g).op a =
      (stackFiniteLocallyFree_etalePresheaf E.carrier).map (h ≫ g).op b
    rw [eP a, eP b, hg_eq]
  · constructor
    intro U ℓ
    refine J.superset_covering ?_ (nativeTestModule_chartCover U)
    intro W f hf
    rw [Sieve.generate_apply] at hf
    obtain ⟨Z, h, g, hg, rfl⟩ := hf
    rw [nativeTestChartPresieve_iff] at hg
    obtain ⟨T, x, hx, rfl⟩ := hg
    obtain ⟨t, ht⟩ := (he_bij x hx).2 (L.val.map g.op ℓ)
    refine ⟨(stackFiniteLocallyFree_etalePresheaf E.carrier).map h.op t, ?_⟩
    show cApp W ((stackFiniteLocallyFree_etalePresheaf E.carrier).map h.op t) =
      L.val.map (h ≫ g).op ℓ
    rw [cApp_nat, cApp_chart, ht, op_comp]
    exact (PresheafOfModules.map_comp_apply L.val g.op h.op ℓ).symm

end HodgeAtoms.Stack
