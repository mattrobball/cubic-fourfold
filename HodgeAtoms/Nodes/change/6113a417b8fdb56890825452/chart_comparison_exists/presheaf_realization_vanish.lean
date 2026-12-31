module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.cocontinuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_vanishing
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
private lemma ordinaryChartDerivationValue_vanish_sectionwise
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : globalFunctions U.V.obj)
    (T : c.site)
    (q' : ((sectionPairFunctor f hY hX).obj U).obj.obj
      (op ((relativeChartSiteFunctor c.source.object).obj T))) :
    ordinaryChartDerivationValue c.source.chart c.schemeMap T
      (schemeChartToBase_etale c.source.chart T) (globalFunctionsMap q'.1.hom s) = 0 := by
  let _ : HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y hY
  let _ : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor f hY hX) :=
    sectionPairFunctor_preservesBinaryProducts f hY hX
  let F := relativeChartSiteFunctor c.source.object
  let uT : F.obj T ⟶ c.source.object := relativeChartToSource c.source.object T
  let qc : ((sectionPairFunctor f hY hX).obj c.target.object).obj.obj (op (F.obj T)) :=
    ((sectionPairFunctor f hY hX).obj c.target.object).obj.map uT.op c.square
  let PY : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := prod U c.target.object
  let π₁ : PY ⟶ U := prod.fst
  let π₂ : PY ⟶ c.target.object := prod.snd
  -- Lift the pair `(q', qc)` to a section pair into `PY = U × c.target.object`.
  let hlim := isLimitOfPreserves (sectionPairFunctor f hY hX) (prodIsProd U c.target.object)
  let hlimPres := isLimitOfPreserves
    (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) hlim
  let hlimEval := isLimitOfPreserves
    ((evaluation (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ (Type (u + 1))).obj
      (op (F.obj T))) hlimPres
  let myCone : Cone (((pair U c.target.object ⋙ sectionPairFunctor f hY hX) ⋙
      sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) ⋙
      (evaluation (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ (Type (u + 1))).obj
        (op (F.obj T))) :=
    { pt := PUnit.{u + 2}
      π :=
        { app := fun j => match j with
            | ⟨WalkingPair.left⟩ => TypeCat.ofHom (fun _ => q')
            | ⟨WalkingPair.right⟩ => TypeCat.ofHom (fun _ => qc)
          naturality := fun j₁ j₂ m => by
            rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
            obtain rfl : j₁ = j₂ := Discrete.eq_of_hom m
            obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.comp_id] } }
  let qprod : ((sectionPairFunctor f hY hX).obj PY).obj.obj (op (F.obj T)) :=
    hlimEval.lift myCone PUnit.unit
  have hq1 : ((sectionPairFunctor f hY hX).map π₁).hom.app (op (F.obj T)) qprod = q' :=
    congrArg (fun m => m PUnit.unit) (hlimEval.fac myCone ⟨WalkingPair.left⟩)
  have hq2 : ((sectionPairFunctor f hY hX).map π₂).hom.app (op (F.obj T)) qprod = qc :=
    congrArg (fun m => m PUnit.unit) (hlimEval.fac myCone ⟨WalkingPair.right⟩)
  have hq1φ : qprod.1 ≫ π₁.φ = q'.1 := congrArg Sigma.fst hq1
  have hq2φ : qprod.1 ≫ π₂.φ = uT.φ ≫ c.square.1 := congrArg Sigma.fst hq2
  -- Take an étale atlas `αW : W' → PY.V` and pull it back to `T.U`.
  obtain ⟨W', αW, hαW⟩ := PY.V.property.exists_etaleAtlas
  let φW : AlgSpace.ofScheme.obj W' ⟶ PY.V := ObjectProperty.homMk αW
  have hφW : IsEtaleSpaceHom φW := isEtaleSpaceHom_of_etaleAtlas φW hαW
  have hπ₂ : IsEtaleSpaceHom π₂.φ := etaleSiteHom_isEtale Y hY π₂
  have hcTgtIso : IsEtaleSpaceHom c.target.chart.hom := iso_isEtaleSpaceHom c.target.chart
  let j : W' ⟶ c.target.U := AlgSpace.ofScheme.preimage (φW ≫ π₂.φ ≫ c.target.chart.hom)
  have hj_map : AlgSpace.ofScheme.map j = φW ≫ π₂.φ ≫ c.target.chart.hom :=
    Functor.map_preimage _ _
  have : Etale j :=
    (schemeYoneda_morphism_isEtale_iff c.target.U W' j).2
      (hj_map ▸ isEtaleSpaceHom_comp _ _ hφW (isEtaleSpaceHom_comp _ _ hπ₂ hcTgtIso))
  let ψT : yoneda.obj T.U ⟶ PY.V.obj := T.chart.inv.hom ≫ qprod.1.hom
  let hr := hαW.relativelyRepresentable
  let Q : Scheme.{u} := hr.pullback ψT
  let πT : Q ⟶ T.U := hr.snd ψT
  let qW : Q ⟶ W' := hr.fst' ψT
  have hπT_et : Etale πT := hαW.etale_snd ψT
  have hπT_surj : Surjective πT := hαW.surjective_snd ψT
  have hPcomm : yoneda.map qW ≫ αW = yoneda.map πT ≫ ψT := (hr.isPullback' ψT).w
  -- Build a single-arrow étale cover `gQ : TQ ⟶ T` in `c.site`.
  have hTchart_inv_et : IsEtaleSpaceHom T.chart.inv := iso_isEtaleSpaceHom T.chart.symm
  let φQ : AlgSpace.ofScheme.obj Q ⟶ T.object.V := AlgSpace.ofScheme.map πT ≫ T.chart.inv
  have hφQ : IsEtaleSpaceHom φQ :=
    isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff T.U Q πT).1 hπT_et) hTchart_inv_et
  let A := (ofAlgSpace c.source.object.V).toSchPseudofunctor
  let Qobj : AlgebraicSpaceEtaleObject A :=
    ⟨AlgSpace.ofScheme.obj Q,
      (HodgeAtoms.Stack.ofPresheafHom φQ.hom).vcomp T.object.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φQ).1 hφQ) T.object.isEtale⟩
  let TQ : c.site := (⟨Qobj, Q, Iso.refl _⟩ : SchemeChartEtaleObjectData A)
  let gQ : TQ ⟶ T := InducedCategory.homMk (⟨φQ, Iso.refl _⟩ : EtaleSiteHom Qobj T.object)
  -- Check that `Sieve.generate (Presieve.singleton gQ)` covers `T` in `c.site`.
  have hcov : Sieve.generate (Presieve.singleton gQ) ∈ schemeObjectSite A T := by
    rw [schemeObjectSite]
    refine Precoverage.generate_mem_toGrothendieck (Precoverage.mem_comap_iff.mpr ?_)
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro Z m hm
      cases hm with
      | of h =>
        cases h
        exact hφQ
    · intro x
      have hTinv_iso : IsIso (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj) :=
        ⟨T.chart.hom.hom, congrArg InducedCategory.Hom.hom T.chart.inv_hom_id,
          congrArg InducedCategory.Hom.hom T.chart.hom_inv_id⟩
      have hsurj : Function.Surjective (Points.map φQ.hom) :=
        points_map_comp_etaleAtlas_surjective (yoneda.map πT)
          (by
            refine ⟨⟨Q, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
            change Surjective (yoneda.preimage (𝟙 _ ≫ yoneda.map πT))
            rw [Category.id_comp, Functor.preimage_map]
            exact hπT_surj)
          (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj)
          (@EtaleAtlas.of_isIso _ _ (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj) hTinv_iso)
      obtain ⟨y, hy⟩ := hsurj x
      exact ⟨Qobj, gQ.hom,
        @Presieve.map.of _ _ _ _
          (inducedFunctor (fun B : SchemeChartEtaleObjectData A => B.object)) _ _ TQ gQ
          (Presieve.singleton_self gQ), y, hy⟩
  -- Use separatedness of `c.ordinaryModule` on `Sieve.generate (Presieve.singleton gQ)`.
  have hvanish_of_cover :
      ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
        {R : Sheaf J RingCat.{u + 1}} (M : SheafOfModules.{u + 1} R)
        {T₀ Q₀ : C} (g₀ : Q₀ ⟶ T₀)
        (_ : Sieve.generate (Presieve.singleton g₀) ∈ J T₀)
        (x : M.val.obj (op T₀)),
        M.val.map g₀.op x = 0 → x = 0 := by
    intro C _ J R M T₀ Q₀ g₀ hcov₀ x hzero
    have hsh₀ : Presieve.IsSheaf J (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        ((sheafCompose J (forget AddCommGrpCat.{u + 1})).obj
          ⟨M.val.presheaf, M.isSheaf⟩).property
    refine (hsh₀.isSeparated _ hcov₀).ext fun B m hm => ?_
    obtain ⟨Z, u, g', hg', rfl⟩ := hm
    cases hg'
    change M.val.presheaf.map (u ≫ g₀).op x = M.val.presheaf.map (u ≫ g₀).op 0
    rw [map_zero, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    change M.val.presheaf.map u.op (M.val.map g₀.op x) = 0
    rw [hzero, map_zero]
  refine hvanish_of_cover c.ordinaryModule gQ hcov _ ?_
  rw [ordinaryChartDerivationValue_nat c gQ]
  -- Now prove `ordinaryChartDerivationValue` vanishes on `TQ` using `qW ≫ j = kTQ ≫ c.schemeMap`.
  let kTQ := schemeChartToBase TQ (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  have hkTQ_map : yoneda.map (kTQ ≫ c.schemeMap) = yoneda.map (qW ≫ j) := by
    have h1 : AlgSpace.ofScheme.preimage (TQ.chart.inv ≫ gQ.hom.φ ≫ T.chart.hom) = πT := by
      apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_preimage]
      dsimp only [TQ, gQ, φQ]
      rw [Iso.refl_inv, Category.id_comp]
      change (AlgSpace.ofScheme.map πT ≫ T.chart.inv) ≫ T.chart.hom = AlgSpace.ofScheme.map πT
      rw [Category.assoc, T.chart.inv_hom_id, Category.comp_id]
    have hbase : πT ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) =
        kTQ := by
      rw [← h1]
      exact chartRealizationRestrictionBaseCompatibility _ c.source.U (op T) (op TQ) gQ.op _
    rw [Functor.map_comp, Functor.map_comp, ← hbase, Functor.map_comp,
      schemeChartToBase_yonedaMap c.source T, relativeChartMap_yonedaMap]
    have hsrc : c.source.chart.hom.hom ≫ c.source.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom c.source.chart.hom_inv_id
    have hjy : yoneda.map j = αW ≫ π₂.φ.hom ≫ c.target.chart.hom.hom :=
      congrArg (fun m : AlgSpace.ofScheme.obj W' ⟶ AlgSpace.ofScheme.obj c.target.U => m.hom) hj_map
    have hq2y : qprod.1.hom ≫ π₂.φ.hom = uT.φ.hom ≫ c.square.1.hom :=
      congrArg InducedCategory.Hom.hom hq2φ
    rw [hjy, ← Category.assoc (yoneda.map qW) αW, hPcomm]
    dsimp only [ψT]
    simp only [Category.assoc]
    rw [← Category.assoc c.source.chart.hom.hom, hsrc, Category.id_comp,
      ← Category.assoc qprod.1.hom, hq2y, Category.assoc]
  have hkTQ : kTQ ≫ c.schemeMap = qW ≫ j := yoneda.map_injective hkTQ_map
  -- Express the section on `Q` as `qW.appTop b` for `b : Γ(W', ⊤)`.
  let b : Γ(W', ⊤) :=
    representedGlobalSectionsEvaluation W' (globalFunctionsMap (αW ≫ π₁.φ.hom) s)
  have ha'_eq : representedGlobalSectionsEvaluation TQ.U
      (globalFunctionsMap TQ.chart.inv.hom
        (globalFunctionsMap gQ.hom.φ.hom (globalFunctionsMap q'.1.hom s))) =
      qW.appTop b := by
    have hq1y : qprod.1.hom ≫ π₁.φ.hom = q'.1.hom := congrArg InducedCategory.Hom.hom hq1φ
    have hpath : yoneda.map qW ≫ (αW ≫ π₁.φ.hom) = φQ.hom ≫ q'.1.hom := by
      rw [← Category.assoc, hPcomm, Category.assoc, Category.assoc, hq1y]
      rfl
    have htr := congrArg (representedGlobalSectionsEvaluation Q)
      (representedGlobalSectionsEvaluation_transport W' Q qW b)
    erw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply] at htr
    refine Eq.trans ?_ htr
    change representedGlobalSectionsEvaluation Q
      (globalFunctionsMap (𝟙 _) (globalFunctionsMap φQ.hom (globalFunctionsMap q'.1.hom s))) =
      representedGlobalSectionsEvaluation Q
        (globalFunctionsMap (yoneda.map qW) (globalFunctionsMap (αW ≫ π₁.φ.hom) s))
    rw [globalFunctionsMap_id_apply]
    congr 1
    erw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply, hpath]
    rfl
  obtain ⟨eB, heB⟩ := schemeDifferentialPair_etaleBase_iso_top (kTQ ≫ c.schemeMap) qW j hkTQ
  have hd0 : (schemeDifferentialPair (kTQ ≫ c.schemeMap)).2.d (X := op ⊤) (qW.appTop b) = 0 := by
    have h1 := heB (qW.appTop b)
    rw [schemeDifferentialPair_d_pullback_zero qW b] at h1
    have hinj : Function.Injective (eB.hom.val.app (op ⊤)) :=
      (Stacks.SheafOfModules.bijective_app_of_isIso eB.hom (op ⊤)).1
    exact hinj (h1.trans (map_zero _).symm)
  rw [ordinaryChartDerivationValue_def]
  apply ULift.ext
  dsimp only
  rw [ha'_eq, hd0, map_zero]
  rfl

/-! ### Helper 5: vanishing on `α` -/

set_option backward.isDefEq.respectTransparency false in
lemma ordinaryChartDerivationValue_vanish_structureMap
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site)
    (s : ((Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism f hY hX)).obj
      (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj
        (op ((relativeChartSiteFunctor c.source.object).obj T))) :
    letI := isIso_toSheafify_structurePresheaf X
    let ηIso := asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
    ordinaryChartDerivationValue c.source.chart c.schemeMap T
      (schemeChartToBase_etale c.source.chart T)
      ((ηIso.inv.app (op ((relativeChartSiteFunctor c.source.object).obj T))).hom
        ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
          (op ((relativeChartSiteFunctor c.source.object).obj T)) s)) = 0 := by
  let _ := isIso_toSheafify_structurePresheaf X
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅ RX.obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  let F := relativeChartSiteFunctor c.source.object
  let JX := etaleTopology X.toSchPseudofunctor
  let JV := schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor
  let D (T₀ : c.site) (a : globalFunctions T₀.object.V.obj) : c.ordinaryModule.val.obj (op T₀) :=
    ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
      (schemeChartToBase_etale c.source.chart T₀) a
  have hD0 : ∀ T₀, D T₀ 0 = 0 := fun T₀ => by
    have h := ordinaryChartDerivationValue_add c T₀ 0 0
    rw [add_zero] at h
    exact (add_left_cancel ((add_zero (D T₀ 0)).trans h)).symm
  have hD1 : ∀ T₀, D T₀ 1 = 0 := fun T₀ => by
    have h := ordinaryChartDerivationValue_mul c T₀ 1 1
    rw [mul_one, one_smul] at h
    exact (add_left_cancel ((add_zero (D T₀ 1)).trans h)).symm
  have hDneg : ∀ T₀ a, D T₀ (-a) = -D T₀ a := fun T₀ a => by
    have h := ordinaryChartDerivationValue_add c T₀ a (-a)
    rw [add_neg_cancel] at h
    exact eq_neg_of_add_eq_zero_right (h.symm.trans (hD0 T₀))
  let Ksub (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) : Subring (RX.obj.obj (op Z)) :=
    { carrier := { a | ∀ (T₀ : c.site) (u : F.obj T₀ ⟶ Z),
        D T₀ ((ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op a)) = 0 }
      zero_mem' := fun T₀ u => by
        rw [map_zero, map_zero, hD0]
      one_mem' := fun T₀ u => by
        rw [map_one, map_one, hD1]
      add_mem' := fun {a₀ b₀} ha hb T₀ u => by
        have h1 : ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
            (schemeChartToBase_etale c.source.chart T₀)
            ((ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op a₀)) = 0 := ha T₀ u
        have h2 : ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
            (schemeChartToBase_etale c.source.chart T₀)
            ((ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op b₀)) = 0 := hb T₀ u
        rw [map_add, map_add]
        dsimp only [D]
        rw [ordinaryChartDerivationValue_add, h1, h2, add_zero]
      neg_mem' := fun ha T₀ u => by
        rw [map_neg, map_neg, hDneg, ha T₀ u, neg_zero]
      mul_mem' := fun {a₀ b₀} ha hb T₀ u => by
        let a' : ((chartRealizationStructureRingPresheaf
            (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj
            (op T₀)) := (ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op a₀)
        let b' : ((chartRealizationStructureRingPresheaf
            (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj
            (op T₀)) := (ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op b₀)
        have h1 : ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
            (schemeChartToBase_etale c.source.chart T₀) a' = 0 := ha T₀ u
        have h2 : ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
            (schemeChartToBase_etale c.source.chart T₀) b' = 0 := hb T₀ u
        rw [map_mul, map_mul]
        change ordinaryChartDerivationValue c.source.chart c.schemeMap T₀
            (schemeChartToBase_etale c.source.chart T₀) (a' * b') = 0
        rw [ordinaryChartDerivationValue_mul c T₀ a' b', h1, h2, smul_zero, smul_zero, add_zero] }
  have hKres : ∀ {Z₁ Z₂} (h : Z₂ ⟶ Z₁) {a : RX.obj.obj (op Z₁)},
      a ∈ Ksub Z₁ → RX.obj.map h.op a ∈ Ksub Z₂ := by
    intro Z₁ Z₂ h a ha T₀ u
    have hcomp : RX.obj.map u.op (RX.obj.map h.op a) = RX.obj.map (u ≫ h).op a := by
      change (RX.obj.map h.op ≫ RX.obj.map u.op) a = _
      rw [← RX.obj.map_comp, ← op_comp]
    rw [hcomp]
    exact ha T₀ (u ≫ h)
  have hKloc : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve Z),
      S ∈ JX Z → ∀ a : RX.obj.obj (op Z),
      (∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (h : W ⟶ Z),
        S.arrows h → RX.obj.map h.op a ∈ Ksub W) → a ∈ Ksub Z := by
    intro Z S hS a hcov T₀ u
    have : F.IsCocontinuous JV JX := relativeChartSiteFunctor_isCocontinuous hX c.source.object
    have hS' : (S.pullback u).functorPullback F ∈ JV T₀ :=
      F.cover_lift JV JX (JX.pullback_stable u hS)
    have hMsh : Presieve.IsSheaf JV
        (c.ordinaryModule.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        ((sheafCompose JV (forget AddCommGrpCat.{u + 1})).obj
          ⟨c.ordinaryModule.val.presheaf, c.ordinaryModule.isSheaf⟩).property
    refine (hMsh.isSeparated _ hS').ext fun T₁ g hg => ?_
    change c.ordinaryModule.val.map g.op _ = c.ordinaryModule.val.map g.op 0
    dsimp only [D]
    rw [map_zero, ordinaryChartDerivationValue_nat c g]
    have hnat_inv : globalFunctionsMap g.hom.φ.hom
          ((ηIso.inv.app (op (F.obj T₀))).hom (RX.obj.map u.op a)) =
        (ηIso.inv.app (op (F.obj T₁))).hom (RX.obj.map (F.map g ≫ u).op a) := by
      have h1 := ConcreteCategory.congr_hom (ηIso.inv.naturality (F.map g).op) (RX.obj.map u.op a)
      refine h1.symm.trans (congrArg (ηIso.inv.app (op (F.obj T₁))).hom ?_)
      change (RX.obj.map u.op ≫ RX.obj.map (F.map g).op) a = _
      rw [← RX.obj.map_comp, ← op_comp]
    rw [hnat_inv]
    have hmem := hcov (F.obj T₁) (F.map g ≫ u) hg T₁ (𝟙 (F.obj T₁))
    have hid : RX.obj.map (𝟙 (F.obj T₁)).op (RX.obj.map (F.map g ≫ u).op a) =
        RX.obj.map (F.map g ≫ u).op a := by
      rw [op_id, RX.obj.map_id]; rfl
    rwa [hid] at hmem
  let Ksheaf : Sheaf JX CommRingCat.{u + 1} :=
    ⟨_, EtaleDiffLF.isSheaf_subring_presheaf RX Ksub hKres hKloc⟩
  let ιK : Ksheaf ⟶ RX :=
    ⟨{ app := fun Z => CommRingCat.ofHom (Ksub Z.unop).subtype
       naturality := fun _ _ _ => by ext ⟨_, _⟩; rfl }⟩
  have hSecMem : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s₀ : globalFunctions U.V.obj)
      (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (q : ((sectionPairFunctor f hY hX).obj U).obj.obj (op Z)),
      ((sectionwiseValue f hY hX U s₀).hom.app (op Z) q) ∈ Ksub Z := by
    intro U s₀ Z q T₀ u
    have hnat : RX.obj.map u.op ((sectionwiseValue f hY hX U s₀).hom.app (op Z) q) =
        (sectionwiseValue f hY hX U s₀).hom.app (op (F.obj T₀))
          (((sectionPairFunctor f hY hX).obj U).obj.map u.op q) :=
      sectionwiseNaturality f hY hX U u s₀ q
    rw [hnat]
    have hcancel : (ηIso.inv.app (op (F.obj T₀))).hom
          ((sectionwiseValue f hY hX U s₀).hom.app (op (F.obj T₀))
            (((sectionPairFunctor f hY hX).obj U).obj.map u.op q)) =
        globalFunctionsMap (((sectionPairFunctor f hY hX).obj U).obj.map u.op q).1.hom s₀ :=
      congrArg (fun m => (m.app (op (F.obj T₀))).hom
        (globalFunctionsMap (((sectionPairFunctor f hY hX).obj U).obj.map u.op q).1.hom s₀))
        ηIso.hom_inv_id
    rw [hcancel]
    exact ordinaryChartDerivationValue_vanish_sectionwise c U s₀ T₀ _
  obtain ⟨k, hk⟩ := EtaleDiffLF.factor_inducedEtale_structureMap_of_sectionwise f hY hX Ksheaf ιK
    (fun _ => Subtype.val_injective)
    (fun U s₀ =>
      ⟨⟨{ app := fun Z => TypeCat.ofHom fun q =>
            ⟨(sectionwiseValue f hY hX U s₀).hom.app Z q, hSecMem U s₀ Z.unop q⟩
          naturality := fun Z₁ Z₂ g => by
            ext q
            apply Subtype.ext
            exact (sectionwiseNaturality f hY hX U g.unop s₀ q).symm }⟩,
        by ext Z q; rfl⟩)
    (F.obj T) s
  rw [← hk]
  have hmem := k.2 T (𝟙 (F.obj T))
  have hid : RX.obj.map (𝟙 (F.obj T)).op k.1 = k.1 := by rw [op_id, RX.obj.map_id]; rfl
  rwa [hid] at hmem

/-! ### Helper 6: Forward presheaf morphism `P ⟶ c.ordinaryModule.val` -/

end HodgeAtoms.Stack
