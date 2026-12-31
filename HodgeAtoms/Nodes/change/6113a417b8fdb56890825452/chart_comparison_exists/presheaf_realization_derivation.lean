module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Helper 1: Structure presheaf is already a sheaf -/

lemma isIso_toSheafify_structurePresheaf (X : StackInGroupoids.{u}) :
    IsIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)) := by
  have hsh : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    (Presheaf.isSheaf_iff_isSheaf_forget
      (J := etaleTopology X.toSchPseudofunctor)
      (P' := structurePresheaf X.toSchPseudofunctor)
      (s := (forget₂ CommRingCat RingCat) ⋙ forget RingCat)).2
      ((Presheaf.isSheaf_iff_isSheaf_forget
        (J := etaleTopology X.toSchPseudofunctor)
        (P' := structurePresheaf X.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)
        (s := forget RingCat)).1 (structurePresheaf_isSheaf X))
  exact CategoryTheory.isIso_toSheafify _ hsh

/-! ### Helper 2: Scheme-level étale comparison naturality and vanishing -/

set_option backward.isDefEq.respectTransparency false in
private lemma schemeDifferentialPair_etaleComparison_comp
    {V W T T' : Scheme.{u}} (p : V ⟶ W) (k : T ⟶ V) (k' : T' ⟶ V) (h : T' ⟶ T)
    [Etale k] [Etale k'] [Etale h] (hbase : h ≫ k = k') (x : Γ(T, ⊤)) :
    let eT := (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
      (Category.comp_id _).symm).exists.choose
    let eT' := (schemeDifferentialPair_etaleComparison p (k' ≫ p) k' (𝟙 W)
      (Category.comp_id _).symm).exists.choose
    let comparison : (Scheme.Modules.pullback h).obj
        ((Scheme.Modules.pullback k).obj (schemeDifferentialPair p).1) ≅
        (Scheme.Modules.pullback k').obj (schemeDifferentialPair p).1 :=
      (Scheme.Modules.pullbackComp h k).app _ ≪≫ (Scheme.Modules.pullbackCongr hbase).app _
    let adjMap := (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
        ((Scheme.Modules.pullback k).obj (schemeDifferentialPair p).1) ≫
      (Scheme.Modules.pushforward h).map comparison.hom
    (adjMap.val.app (op ⊤)) ((eT.inv.app ⊤) ((schemeDifferentialPair (k ≫ p)).2.d x)) =
      (eT'.inv.app ⊤) ((schemeDifferentialPair (k' ≫ p)).2.d (h.appTop x)) := by
  subst hbase
  intro eT eT' comparison adjMap
  have heT : ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
      (((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _ eT.hom).app U)
          ((schemeDifferentialPair p).2.d a) =
        (schemeDifferentialPair (k ≫ p)).2.d (k.c.app (op U) a) :=
    (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
      (Category.comp_id _).symm).exists.choose_spec
  have heT'_spec := (schemeDifferentialPair_etaleComparison p ((h ≫ k) ≫ p) (h ≫ k) (𝟙 W)
    (Category.comp_id _).symm).exists.choose_spec
  have hcomm : h ≫ (k ≫ p) = ((h ≫ k) ≫ p) ≫ 𝟙 W := by
    rw [Category.comp_id, Category.assoc]
  let eh := (schemeDifferentialPair_etaleComparison (k ≫ p) ((h ≫ k) ≫ p) h (𝟙 W)
    hcomm).exists.choose
  have heh : ∀ (U : T.Opens) (a : T.sheaf.obj.obj (op U)),
      (((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom).app U)
          ((schemeDifferentialPair (k ≫ p)).2.d a) =
        (schemeDifferentialPair ((h ≫ k) ≫ p)).2.d (h.c.app (op U) a) :=
    (schemeDifferentialPair_etaleComparison (k ≫ p) ((h ≫ k) ≫ p) h (𝟙 W)
      hcomm).exists.choose_spec
  let Ωp : V.Modules := (schemeDifferentialPair p).1
  let compIso : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback k).obj Ωp) ≅
      (Scheme.Modules.pullback (h ≫ k)).obj Ωp :=
    (Scheme.Modules.pullbackComp h k).app Ωp
  let ecand : (Scheme.Modules.pullback (h ≫ k)).obj Ωp ≅
      (schemeDifferentialPair ((h ≫ k) ≫ p)).1 :=
    compIso.symm ≪≫ (Scheme.Modules.pullback h).mapIso eT ≪≫ eh
  have hecand_eq : ecand = eT' := by
    apply (schemeDifferentialPair_etaleComparison p ((h ≫ k) ≫ p) (h ≫ k) (𝟙 W)
      (Category.comp_id _).symm).unique ?_ heT'_spec
    intro U a
    have hconj :
        ((Scheme.Modules.pullbackPushforwardAdjunction (h ≫ k)).homEquiv Ωp _ ecand.hom) =
        (((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv Ωp _ eT.hom) ≫
          (Scheme.Modules.pushforward k).map
            ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom)) ≫
          (Scheme.Modules.pushforwardComp h k).hom.app _ := by
      have hunit := unit_conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction k).comp
          (Scheme.Modules.pullbackPushforwardAdjunction h))
        (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ k))
        (Scheme.Modules.pullbackComp h k).inv Ωp
      rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hunit
      rw [Adjunction.homEquiv_unit]
      change (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ k)).unit.app Ωp ≫
          (Scheme.Modules.pushforward (h ≫ k)).map
            ((Scheme.Modules.pullbackComp h k).inv.app Ωp ≫
              (Scheme.Modules.pullback h).map eT.hom ≫ eh.hom) = _
      rw [Functor.map_comp, ← Category.assoc, ← hunit]
      refine (Category.assoc _ _ _).trans ?_
      have hnat := (Scheme.Modules.pushforwardComp h k).hom.naturality
        ((Scheme.Modules.pullback h).map eT.hom ≫ eh.hom)
      erw [← hnat]
      rw [← Category.assoc]
      congr 1
      change ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app Ωp ≫
          (Scheme.Modules.pushforward k).map
            ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
              ((Scheme.Modules.pullback k).obj Ωp))) ≫
          (Scheme.Modules.pushforward k).map
            ((Scheme.Modules.pushforward h).map
              ((Scheme.Modules.pullback h).map eT.hom ≫ eh.hom)) = _
      refine (Category.assoc _ _ _).trans ?_
      rw [← Functor.map_comp (Scheme.Modules.pushforward k)]
      rw [Functor.map_comp (Scheme.Modules.pushforward h), ← Category.assoc]
      erw [← (Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality eT.hom]
      have hinner : ((𝟭 T.Modules).map eT.hom ≫
            (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
              (schemeDifferentialPair (k ≫ p)).1) ≫
            (Scheme.Modules.pushforward h).map eh.hom =
          eT.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom) := by
        rw [Adjunction.homEquiv_unit]
        exact Category.assoc eT.hom _ _
      rw [hinner, Functor.map_comp (Scheme.Modules.pushforward k), ← Category.assoc]
      exact congrArg (· ≫ _)
        ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv_unit Ωp _ eT.hom).symm
    rw [hconj]
    change ((Scheme.Modules.pushforwardComp h k).hom.app _).app U
      (((Scheme.Modules.pushforward k).map
        ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom)).app U
          ((((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv Ωp _ eT.hom).app U)
            ((schemeDifferentialPair p).2.d a))) = _
    rw [heT U a, Scheme.Modules.pushforward_map_app]
    erw [heh (k ⁻¹ᵁ U) (k.c.app (op U) a)]
    rfl
  have hcomp_eq : comparison = compIso := by
    apply Iso.ext
    dsimp only [comparison, compIso, Scheme.Modules.pullbackCongr]
    exact Category.comp_id _
  have hrel : (Scheme.Modules.pullback h).map eT.inv ≫ compIso.hom = eh.hom ≫ eT'.inv := by
    have h1 : compIso.inv ≫ (Scheme.Modules.pullback h).map eT.hom ≫ eh.hom = eT'.hom :=
      congrArg Iso.hom hecand_eq
    have h2 : (Scheme.Modules.pullback h).map eT.hom ≫ eh.hom = compIso.hom ≫ eT'.hom := by
      rw [← h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have h3 : (Scheme.Modules.pullback h).map eT.inv ≫
        ((Scheme.Modules.pullback h).map eT.hom ≫ eh.hom) =
        (Scheme.Modules.pullback h).map eT.inv ≫ (compIso.hom ≫ eT'.hom) :=
      congrArg ((Scheme.Modules.pullback h).map eT.inv ≫ ·) h2
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at h3
    rw [← Category.assoc] at h3
    have h4 := congrArg (· ≫ eT'.inv) h3
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h4
    exact h4.symm
  have hmor : eT.inv ≫ adjMap =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom) ≫
        (Scheme.Modules.pushforward h).map eT'.inv := by
    dsimp only [adjMap]
    rw [hcomp_eq, ← Category.assoc]
    erw [(Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality eT.inv]
    refine (Category.assoc _ _ _).trans ?_
    rw [Functor.comp_map, ← Functor.map_comp, hrel, Functor.map_comp, ← Category.assoc,
      ← Adjunction.homEquiv_unit]
  have happ := congrArg (fun m => (m.app ⊤) ((schemeDifferentialPair (k ≫ p)).2.d x)) hmor
  refine happ.trans ?_
  change ((Scheme.Modules.pushforward h).map eT'.inv).app ⊤
    ((((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ eh.hom).app ⊤)
      ((schemeDifferentialPair (k ≫ p)).2.d x)) = _
  rw [heh ⊤ x, Scheme.Modules.pushforward_map_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma schemeDifferentialPair_etaleBase_iso_top
    {T W W' : Scheme.{u}} (p : T ⟶ W) (q : T ⟶ W') (j : W' ⟶ W) [Etale j]
    (hcomm : p = q ≫ j) :
    ∃ e : (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair q).1,
      ∀ (a : Γ(T, ⊤)),
        (e.hom.val.app (op ⊤)) ((schemeDifferentialPair p).2.d a) = (schemeDifferentialPair q).2.d a := by
  have hcomm' : 𝟙 T ≫ p = q ≫ j := by rw [Category.id_comp, hcomm]
  obtain ⟨e₀, he₀⟩ := (schemeDifferentialPair_etaleComparison p q (𝟙 T) j hcomm').exists
  let e : (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair q).1 :=
    (Scheme.Modules.pullbackId T).symm.app (schemeDifferentialPair p).1 ≪≫ e₀
  refine ⟨e, ?_⟩
  intro a
  have hunit := unit_conjugateEquiv .id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T))
    (Scheme.Modules.pullbackId T).hom (schemeDifferentialPair p).1
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hunit
  have hadj : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)).homEquiv _ _ e₀.hom =
      (Scheme.Modules.pushforwardId T).inv.app (schemeDifferentialPair p).1 ≫
        (Scheme.Modules.pushforward (𝟙 T)).map e.hom := by
    rw [Adjunction.homEquiv_unit]
    have he_hom : e.hom =
        ((Scheme.Modules.pullbackId T).inv.app (schemeDifferentialPair p).1) ≫ e₀.hom := rfl
    rw [he_hom, Functor.map_comp, ← Category.assoc]
    have h1 : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)).unit.app
          (schemeDifferentialPair p).1 =
        (Scheme.Modules.pushforwardId T).inv.app (schemeDifferentialPair p).1 ≫
          (Scheme.Modules.pushforward (𝟙 T)).map
            ((Scheme.Modules.pullbackId T).inv.app (schemeDifferentialPair p).1) := by
      have h2 := congrArg (· ≫ (Scheme.Modules.pushforward (𝟙 T)).map
        ((Scheme.Modules.pullbackId T).inv.app (schemeDifferentialPair p).1)) hunit
      have hcancel : (Scheme.Modules.pullbackId T).hom.app (schemeDifferentialPair p).1 ≫
          (Scheme.Modules.pullbackId T).inv.app (schemeDifferentialPair p).1 = 𝟙 _ :=
        Iso.hom_inv_id ((Scheme.Modules.pullbackId T).app (schemeDifferentialPair p).1)
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hcancel,
        CategoryTheory.Functor.map_id] at h2
      erw [Category.comp_id] at h2
      change _ = (𝟙 _ ≫ (Scheme.Modules.pushforwardId T).inv.app (schemeDifferentialPair p).1) ≫
        (Scheme.Modules.pushforward (𝟙 T)).map
          ((Scheme.Modules.pullbackId T).inv.app (schemeDifferentialPair p).1) at h2
      rw [Category.id_comp] at h2
      exact h2.symm
    rw [h1]
  have h0 := he₀ ⊤ a
  rw [hadj] at h0
  exact h0

set_option backward.isDefEq.respectTransparency false in
lemma schemeDifferentialPair_d_pullback_zero
    {T W' : Scheme.{u}} (q : T ⟶ W') (b : Γ(W', ⊤)) :
    (schemeDifferentialPair q).2.d (X := op ⊤) (q.appTop b) = 0 := by
  let invMap : ((TopCat.Sheaf.pullback CommRingCat.{u} q.base).obj W'.sheaf) ⟶ T.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).homEquiv
      W'.sheaf T.sheaf).symm ⟨q.c⟩
  have hunit : invMap.hom.app (op (q ⁻¹ᵁ ⊤))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).unit.app
        W'.sheaf).hom.app (op ⊤) b) = q.app ⊤ b := by
    have h := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).homEquiv_unit
      (X := W'.sheaf) (Y := T.sheaf) invMap
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg (fun f => f.hom.app (op ⊤) b) h).symm
  change (schemeDifferentialPair q).2.d (X := op ⊤) (q.app ⊤ b) = 0
  rw [← hunit]
  exact (schemeDifferentialPair q).2.d_app (X := op ⊤) _

/-! ### Helper 3: Derivation laws and naturality of `ordinaryChartDerivationValue` -/

set_option backward.isDefEq.respectTransparency false in
lemma ordinaryChartDerivationValue_add
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site) (a b : globalFunctions T.object.V.obj) :
    ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) (a + b) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) a +
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) b := by
  rw [ordinaryChartDerivationValue_def, ordinaryChartDerivationValue_def,
    ordinaryChartDerivationValue_def]
  apply ULift.ext
  dsimp only
  change _ = _ + _
  rw [map_add, map_add, map_add, map_add]

set_option backward.isDefEq.respectTransparency false in
lemma ordinaryChartDerivationValue_mul
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site)
    (a b : ((chartRealizationStructureRingPresheaf
      (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj (op T))) :
    ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) (a * b) =
      a • (show c.ordinaryModule.val.obj (op T) from
        ordinaryChartDerivationValue c.source.chart c.schemeMap T
          (schemeChartToBase_etale c.source.chart T) b) +
      b • (show c.ordinaryModule.val.obj (op T) from
        ordinaryChartDerivationValue c.source.chart c.schemeMap T
          (schemeChartToBase_etale c.source.chart T) a) := by
  rw [ordinaryChartDerivationValue_def, ordinaryChartDerivationValue_def,
    ordinaryChartDerivationValue_def]
  apply ULift.ext
  dsimp only
  let k := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  have : Etale k := schemeChartToBase_etale c.source.chart T
  let e := (schemeDifferentialPair_etaleComparison c.schemeMap (k ≫ c.schemeMap) k
    (𝟙 c.target.U) (Category.comp_id _).symm).exists.choose
  let a' : Γ(T.U, ⊤) := representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a)
  let b' : Γ(T.U, ⊤) := representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom b)
  have hmul : representedGlobalSectionsEvaluation T.U
      (globalFunctionsMap T.chart.inv.hom (a * b)) = a' * b' := by
    rw [map_mul, map_mul]
  change (e.inv.val.app (op ⊤)) ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d
      (representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom (a * b)))) =
    a' • ((e.inv.val.app (op ⊤)) ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d b')) +
    b' • ((e.inv.val.app (op ⊤)) ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d a'))
  rw [hmul, (schemeDifferentialPair (k ≫ c.schemeMap)).2.d_mul, map_add]
  exact congrArg₂ (· + ·) ((e.inv.val.app (op ⊤)).hom.map_smul a' _)
    ((e.inv.val.app (op ⊤)).hom.map_smul b' _)

set_option backward.isDefEq.respectTransparency false in
lemma ordinaryChartDerivationValue_nat
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    {T' T : c.site} (g : T' ⟶ T) (a : globalFunctions T.object.V.obj) :
    c.ordinaryModule.val.map g.op
        (ordinaryChartDerivationValue c.source.chart c.schemeMap T
          (schemeChartToBase_etale c.source.chart T) a) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T'
        (schemeChartToBase_etale c.source.chart T') (globalFunctionsMap g.hom.φ.hom a) := by
  let gT : (ofAlgSpace c.source.object.V).toSchPseudofunctor.StrongTrans
      (schemeStack c.source.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom
  let h : T'.U ⟶ T.U := AlgSpace.ofScheme.preimage (T'.chart.inv ≫ g.hom.φ ≫ T.chart.hom)
  let kT := schemeChartToBase T gT
  let kT' := schemeChartToBase T' gT
  have hbase : h ≫ kT = kT' :=
    chartRealizationRestrictionBaseCompatibility _ c.source.U (op T) (op T') g.op gT
  have : Etale kT := schemeChartToBase_etale c.source.chart T
  have : Etale kT' := schemeChartToBase_etale c.source.chart T'
  have : Etale h := by
    have : Etale (h ≫ kT) := hbase ▸ inferInstance
    exact AlgebraicGeometry.Etale.of_comp h kT
  have hscalar : h.appTop
      (representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a)) =
      representedGlobalSectionsEvaluation T'.U
        (globalFunctionsMap T'.chart.inv.hom (globalFunctionsMap g.hom.φ.hom a)) := by
    have hmap : yoneda.map h ≫ T.chart.inv.hom = T'.chart.inv.hom ≫ g.hom.φ.hom := by
      have h1 : AlgSpace.ofScheme.map h = T'.chart.inv ≫ g.hom.φ ≫ T.chart.hom :=
        Functor.map_preimage _ _
      have h2 := congrArg (fun m => m.hom ≫ T.chart.inv.hom) h1
      have h3 : T.chart.hom.hom ≫ T.chart.inv.hom = 𝟙 _ :=
        congrArg InducedCategory.Hom.hom T.chart.hom_inv_id
      change yoneda.map h ≫ T.chart.inv.hom =
        (T'.chart.inv.hom ≫ g.hom.φ.hom ≫ T.chart.hom.hom) ≫ T.chart.inv.hom at h2
      simpa only [Category.assoc, h3, Category.comp_id] using h2
    have heval := congrArg (representedGlobalSectionsEvaluation T'.U)
      (representedGlobalSectionsEvaluation_transport T.U T'.U h
        (representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a)))
    erw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply] at heval
    refine heval.symm.trans (congrArg (representedGlobalSectionsEvaluation T'.U) ?_)
    erw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply, hmap]
    rfl
  rw [ordinaryChartDerivationValue_def, ordinaryChartDerivationValue_def]
  apply ULift.ext
  change (chartRealizationRestriction c.source.object.V c.source.U c.source.chart.hom
      (schemeDifferentialPair c.schemeMap).1 (schemeDifferentialPair_isQuasicoherent c.schemeMap)
      (op T) (op T') g.op).hom _ = _
  rw [← hscalar]
  exact schemeDifferentialPair_etaleComparison_comp c.schemeMap kT kT' h hbase
    (representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a))

/-! ### Helper 4: Canonical chart-to-source morphism and sectionwise vanishing -/

def relativeChartToSource {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)) :
    (relativeChartSiteFunctor V).obj T ⟶ V :=
  ⟨ObjectProperty.homMk (homOfStrongTrans T.object.v),
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Iso.symm (mapNatTransHomOfStrongTransIso T.object.v)) V.v⟩

set_option backward.isDefEq.respectTransparency false in
lemma schemeChartToBase_yonedaMap {X : StackInGroupoids.{u}}
    (V : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.object.V).toSchPseudofunctor => A.object)) :
    yoneda.map (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom V.chart.hom.hom)) =
      (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj) ≫
        (relativeChartToSource V.object T).φ.hom ≫ V.chart.hom.hom := by
  dsimp only [schemeChartToBase, relativeChartToSource]
  rw [yoneda.map_preimage]
  have hcomp : ∀ {A B C : Scheme.{u}ᵒᵖ ⥤ Type u}
      (f : (Pseudofunctor.ofPresheaf.{u + 1} A : SchPseudofunctor.{u}) ⟶
        Pseudofunctor.ofPresheaf.{u + 1} B)
      (g : (Pseudofunctor.ofPresheaf.{u + 1} B : SchPseudofunctor.{u}) ⟶
        Pseudofunctor.ofPresheaf.{u + 1} C),
      homOfStrongTrans (f ≫ g) = homOfStrongTrans f ≫ homOfStrongTrans g :=
    fun f g => (homOfStrongTrans_functorial (C := Scheme.{u})).2.1 f g
  change homOfStrongTrans ((HodgeAtoms.Stack.ofPresheafHom T.chart.inv.hom ≫ T.object.v) ≫
      HodgeAtoms.Stack.ofPresheafHom V.chart.hom.hom) = _
  rw [hcomp, hcomp]
  rfl

end HodgeAtoms.Stack
