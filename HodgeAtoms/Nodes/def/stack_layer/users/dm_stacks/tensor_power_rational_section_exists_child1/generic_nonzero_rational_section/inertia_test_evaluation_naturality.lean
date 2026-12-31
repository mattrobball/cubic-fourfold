module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api

/-!
# Naturality package for field-point evaluation of the transition unit

The evaluation of `D0 = d π1 π2` at field-valued points of the overlap `R = U ×_X U` is
defined by pullback of global functions. This file proves the clauses that are pure
naturality: the defining formula, compatibility with field maps, projections of
base-changed and diagonal points, the value `1` on diagonal points, and the evaluation on
integral affine tests. Composition of points and the inertia power law are handled in the companion children
`inertia_test_evaluation_iso_comp` and `generic_chart_point_aut_pow_eq_one`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Field-point evaluation of the transition unit: pullback of global functions, compatible
with field maps and base change, `1` on diagonal points, and computing the cocycle on
integral affine tests by naturality. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation_naturality"]
theorem poweredValue_inertia_testEvaluation_naturality {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [AlgebraicGeometry.IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (d : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
      (↑(((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor)).obj.obj (op T)))ˣ)
    (hnatd : ∀ {S T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (φ : S ⟶ T)
      (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
      Units.map (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor)).obj.map φ.op).hom (d p q) =
        d (φ ≫ p) (φ ≫ q))
    (hcocd : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (p q r : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
      d p q * d q r = d p r) :
    let J := etaleTopology X.X.toSchPseudofunctor
    let F := structurePresheaf X.X.toSchPseudofunctor
    letI : IsIso (toSheafify J F) :=
      isIso_toSheafify J
        (EtaleDiffLF.structurePresheaf_isSheaf_commRing X.X hX.isDeligneMumford)
    let R : Sheaf J CommRingCat.{u + 1} := (presheafToSheaf J CommRingCat.{u + 1}).obj F
    let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U, t, ht⟩
    let hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
      chartFibrePresheaf_isAlgebraicSpace X.X hX.isDeligneMumford Uobj Uobj
    let hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
    let Robj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      chartFibreObject hW hv
    let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
    let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
    let D0 : (↑(R.obj.obj (op Robj)))ˣ := d π1 π2
    ∃ (eval : ∀ {L : Type u} [Field L],
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V) → Lˣ)
      (diag : ∀ {L : Type u} [Field L], (Spec (CommRingCat.of L) ⟶ U) →
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
      (∀ {L : Type u} [Field L]
        (α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        (eval α : L) =
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom
            (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
              (globalFunctionsMap α.hom
                (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj))))))) ∧
      (∀ {L M : Type u} [Field L] [Field M] (ψ : L →+* M)
        (α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        eval (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α) =
          Units.map ψ.toMonoidHom (eval α)) ∧
      (∀ {L M : Type u} [Field L] [Field M] (ψ : L →+* M)
        (α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α).hom ≫
              (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom ψ) ≫
            yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom)) ∧
      (∀ {L M : Type u} [Field L] [Field M] (ψ : L →+* M)
        (α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α).hom ≫
              (EtaleSiteHom.φ π2).hom) =
          Spec.map (CommRingCat.ofHom ψ) ≫
            yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom)) ∧
      (∀ {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ U),
        yoneda.preimage ((diag a).hom ≫ (EtaleSiteHom.φ π1).hom) = a) ∧
      (∀ {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ U),
        yoneda.preimage ((diag a).hom ≫ (EtaleSiteHom.φ π2).hom) = a) ∧
      (∀ {L : Type u} [Field L] (a : Spec (CommRingCat.of L) ⟶ U),
        eval (diag a) = 1) ∧
      ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
        (tD : StackInGroupoids.Hom (schemeStack D) X.X)
        (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
        (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Uobj)
        (f g : D ⟶ U) [IsDominant f] [IsDominant g],
        EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
        EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
        ∀ {Ω' : Type u} [Field Ω'] (φD : D.functionField →+* Ω'),
        ∃ α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω')) ⟶ Robj.V),
          α = AlgSpace.ofScheme.map
              (Spec.map (CommRingCat.ofHom φD) ≫
                TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
            EtaleSiteHom.φ (chartFibreLift hW hv p q) ∧
          yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
            Spec.map (CommRingCat.ofHom
                (φD.comp
                  (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom)) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
          yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
            Spec.map (CommRingCat.ofHom
                (φD.comp
                  (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
          eval α =
            Units.map
              (φD.comp
                ((D.germToFunctionField ⊤).hom.comp
                  ((representedGlobalSectionsEvaluation D).toRingHom.comp
                    (((inv (toSheafify J F)).app
                      (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom)))).toMonoidHom
              (d p q) := by
  intro J F R Uobj hW hv Robj π1 π2 D0
  haveI : IsIso (toSheafify J F) :=
    isIso_toSheafify J
      (EtaleDiffLF.structurePresheaf_isSheaf_commRing X.X hX.isDeligneMumford)
  have htrans : ∀ {S T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor} (φ : S ⟶ T)
      (x : ↑(R.obj.obj (op T))),
      globalFunctionsMap (EtaleSiteHom.φ φ).hom
          (((inv (toSheafify J F)).app (op T)).hom x) =
        (((inv (toSheafify J F)).app (op S)).hom ((R.obj.map φ.op).hom x)) := by
    intro S T φ x
    have h := CategoryTheory.NatTrans.naturality_apply (inv (toSheafify J F)) φ.op x
    change (((inv (toSheafify J F)).app (op S)).hom ((R.obj.map φ.op).hom x)) =
      ((F.map φ.op).hom (((inv (toSheafify J F)).app (op T)).hom x)) at h
    rw [show (F.map φ.op).hom = globalFunctionsMap (EtaleSiteHom.φ φ).hom from
      structurePresheaf_map_hom _ _ _] at h
    exact h.symm
  have hd1 : d (𝟙 Uobj) (𝟙 Uobj) = 1 :=
    mul_eq_left.mp (hcocd (𝟙 Uobj) (𝟙 Uobj) (𝟙 Uobj))
  have hpull : ∀ {S : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor} (φ : S ⟶ Robj),
      Units.map (R.obj.map φ.op).hom D0 = d (φ ≫ π1) (φ ≫ π2) :=
    fun φ => hnatd φ π1 π2
  refine ⟨fun {L} _ α => Units.map
      (((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))).toRingHom).comp
        ((globalFunctionsMap α.hom).comp
          (((inv (toSheafify J F)).app (op Robj)).hom))).toMonoidHom D0,
    fun {L} _ a => AlgSpace.ofScheme.map a ≫
      EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ α
    rfl
  · intro L M _ _ ψ α
    apply Units.ext
    show (Scheme.ΓSpecIso (CommRingCat.of M)).hom
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of M))
          (globalFunctionsMap
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α).hom)
            (((inv (toSheafify J F)).app (op Robj)).hom
              (D0 : ↑(R.obj.obj (op Robj)))))) =
      ψ ((Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
          (globalFunctionsMap α.hom
            (((inv (toSheafify J F)).app (op Robj)).hom
              (D0 : ↑(R.obj.obj (op Robj)))))))
    have hcomp : globalFunctionsMap
        ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α).hom)
        (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
      globalFunctionsMap (yoneda.map (Spec.map (CommRingCat.ofHom ψ)))
        (globalFunctionsMap α.hom
          (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj))))) :=
      (globalFunctionsMap_comp_apply _ _ _).symm
    rw [hcomp]
    have ht2 : globalFunctionsMap (yoneda.map (Spec.map (CommRingCat.ofHom ψ)))
        (globalFunctionsMap α.hom
          (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj))))) =
      (representedGlobalSectionsEvaluation (Spec (CommRingCat.of M))).symm
        ((Spec.map (CommRingCat.ofHom ψ)).appTop
          (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
            (globalFunctionsMap α.hom
              (((inv (toSheafify J F)).app (op Robj)).hom
                (D0 : ↑(R.obj.obj (op Robj))))))) := by
      have ht := representedGlobalSectionsEvaluation_transport
        (Spec (CommRingCat.of L)) (Spec (CommRingCat.of M))
        (Spec.map (CommRingCat.ofHom ψ))
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
          (globalFunctionsMap α.hom
            (((inv (toSheafify J F)).app (op Robj)).hom
              (D0 : ↑(R.obj.obj (op Robj))))))
      exact (congrArg _ (RingEquiv.symm_apply_apply _ _).symm).trans ht
    rw [ht2, RingEquiv.apply_symm_apply]
    exact CategoryTheory.ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ)) _
  · intro L M _ _ ψ α
    show yoneda.preimage
        ((yoneda.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α.hom) ≫
          (EtaleSiteHom.φ π1).hom) = _
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_preimage, Functor.map_comp]
    exact Category.assoc _ _ _
  · intro L M _ _ ψ α
    show yoneda.preimage
        ((yoneda.map (Spec.map (CommRingCat.ofHom ψ)) ≫ α.hom) ≫
          (EtaleSiteHom.φ π2).hom) = _
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_preimage, Functor.map_comp]
    exact Category.assoc _ _ _
  · intro L _ a
    show yoneda.preimage
        ((yoneda.map a ≫
          (EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom) ≫
          (EtaleSiteHom.φ π1).hom) = a
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_preimage]
    have hφ : (EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom ≫
        (EtaleSiteHom.φ π1).hom = 𝟙 _ := by
      show ((EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj)) ≫
        EtaleSiteHom.φ π1).hom) = 𝟙 _
      rw [← EtaleSiteHom.comp_φ, chartFibreLift_fst]
      rfl
    exact ((Category.assoc _ _ _).trans (congrArg _ hφ)).trans (Category.comp_id _)
  · intro L _ a
    show yoneda.preimage
        ((yoneda.map a ≫
          (EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom) ≫
          (EtaleSiteHom.φ π2).hom) = a
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_preimage]
    have hφ : (EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom ≫
        (EtaleSiteHom.φ π2).hom = 𝟙 _ := by
      show ((EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj)) ≫
        EtaleSiteHom.φ π2).hom) = 𝟙 _
      rw [← EtaleSiteHom.comp_φ, chartFibreLift_snd]
      rfl
    exact ((Category.assoc _ _ _).trans (congrArg _ hφ)).trans (Category.comp_id _)
  · intro L _ a
    apply Units.ext
    show (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
          (globalFunctionsMap
            ((AlgSpace.ofScheme.map a ≫
              EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom)
            (((inv (toSheafify J F)).app (op Robj)).hom
              (D0 : ↑(R.obj.obj (op Robj)))))) = 1
    have hcomp : globalFunctionsMap
        ((AlgSpace.ofScheme.map a ≫
          EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom)
        (((inv (toSheafify J F)).app (op Robj)).hom (D0 : ↑(R.obj.obj (op Robj)))) =
      globalFunctionsMap (yoneda.map a)
        (globalFunctionsMap
          (EtaleSiteHom.φ (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))).hom
          (((inv (toSheafify J F)).app (op Robj)).hom
            (D0 : ↑(R.obj.obj (op Robj))))) :=
      (globalFunctionsMap_comp_apply _ _ _).symm
    have hdiag : (R.obj.map (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj)).op).hom
        (D0 : ↑(R.obj.obj (op Robj))) = 1 := by
      have h := hpull (chartFibreLift hW hv (𝟙 Uobj) (𝟙 Uobj))
      rw [chartFibreLift_fst, chartFibreLift_snd, hd1] at h
      have hv := congrArg Units.val h
      simpa using hv
    rw [hcomp, htrans, hdiag,
      map_one (((inv (toSheafify J F)).app (op Uobj)).hom)]
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (representedGlobalSectionsEvaluation (Spec (CommRingCat.of L))
        (globalFunctionsMap (yoneda.map a) (1 : globalFunctions (yoneda.obj U)))) = 1
    simp only [map_one]
  · intro D _ _ _ tD htD p q f g _ _ hp hq Ω' _ φD
    have hval : ∀ {X : Scheme.{u}} [IrreducibleSpace X] (p : Spec X.functionField),
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X p = genericPoint X := by
      intro X _ p
      have hdense : Dense ({TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X p} :
          Set X) := by
        rw [dense_iff_inter_open]
        intro V hVopen hVne
        obtain ⟨x, hx⟩ := hVne
        haveI : Nonempty (⟨V, hVopen⟩ : X.Opens) := ⟨⟨x, hx⟩⟩
        have hpre := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage
          (X := X) (⟨V, hVopen⟩ : X.Opens)
        have hmem : p ∈ (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X) ⁻¹ᵁ
            (⟨V, hVopen⟩ : X.Opens) := by
          rw [hpre]
          exact trivial
        exact ⟨_, hmem, Set.mem_singleton _⟩
      exact ((genericPoint_spec X).eq hdense.closure_eq).symm
    have hbridge : ∀ {X : Scheme.{u}} [IrreducibleSpace X],
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X =
          X.fromSpecStalk (genericPoint X) := by
      intro X _
      have hbase : (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X).base =
          (X.fromSpecStalk (genericPoint X)).base := by
        ext p
        show TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X p =
          X.fromSpecStalk (genericPoint X) p
        rw [hval p, Subsingleton.elim p (IsLocalRing.closedPoint X.functionField),
          AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint]
      refine AlgebraicGeometry.Scheme.Hom.ext hbase ?_
      intro V
      by_cases hV : Nonempty V
      · haveI := hV
        rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app,
          AlgebraicGeometry.Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)]
        have htail : (Spec X.functionField).presheaf.map (homOfLE le_top).op ≫
            (Spec X.functionField).presheaf.map
              (eqToHom (congrArg (fun φ => (TopologicalSpace.Opens.map φ).obj V) hbase.symm)).op =
            (Spec X.functionField).presheaf.map (homOfLE le_top).op := by
          rw [← CategoryTheory.Functor.map_comp]
          congr 1
        simp only [Category.assoc]
        rw [htail]
      · have hVbot : V = ⊥ := by
          ext x
          constructor
          · intro hx
            exact (hV ⟨⟨x, hx⟩⟩).elim
          · intro hx
            simp at hx
        subst hVbot
        haveI : Subsingleton ((Spec X.functionField).presheaf.obj
            (op ((TopologicalSpace.Opens.map (X.fromSpecStalk (genericPoint X)).base).obj ⊥))) :=
          inferInstanceAs (Subsingleton ((Spec X.functionField).presheaf.obj
            (op (⊥ : (Spec X.functionField).Opens))))
        apply CategoryTheory.ConcreteCategory.hom_ext
        intro s
        exact Subsingleton.elim _ _
    have hnatFF : TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ f =
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      rw [hbridge, hbridge]
      exact (AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk f).symm
    have hnatFG : TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ g =
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      rw [hbridge, hbridge]
      exact (AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g).symm
    have hspecf : Spec.map (CommRingCat.ofHom φD) ≫
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) =
        Spec.map (CommRingCat.ofHom (φD.comp
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom)) := by
      rw [← AlgebraicGeometry.Spec.map_comp]
      congr 1
    have hspecg : Spec.map (CommRingCat.ofHom φD) ≫
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) =
        Spec.map (CommRingCat.ofHom (φD.comp
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)) := by
      rw [← AlgebraicGeometry.Spec.map_comp]
      congr 1
    have hcf : (Spec.map (CommRingCat.ofHom φD) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫ f =
        Spec.map (CommRingCat.ofHom (φD.comp
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom)) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      calc (Spec.map (CommRingCat.ofHom φD) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫ f
          = Spec.map (CommRingCat.ofHom φD) ≫
            (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ f) :=
            Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom φD) ≫
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) :=
            congrArg _ hnatFF
        _ = (Spec.map (CommRingCat.ofHom φD) ≫
            Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
            (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom (φD.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
            congrArg (· ≫ TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) hspecf
    have hcg : (Spec.map (CommRingCat.ofHom φD) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫ g =
        Spec.map (CommRingCat.ofHom (φD.comp
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      calc (Spec.map (CommRingCat.ofHom φD) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫ g
          = Spec.map (CommRingCat.ofHom φD) ≫
            (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ g) :=
            Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom φD) ≫
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) :=
            congrArg _ hnatFG
        _ = (Spec.map (CommRingCat.ofHom φD) ≫
            Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
            (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom (φD.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
            congrArg (· ≫ TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) hspecg
    refine ⟨AlgSpace.ofScheme.map
        (Spec.map (CommRingCat.ofHom φD) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
        EtaleSiteHom.φ (chartFibreLift hW hv p q), rfl, ?_, ?_, ?_⟩
    · show yoneda.preimage
          ((yoneda.map (Spec.map (CommRingCat.ofHom φD) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
            (EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom) ≫
            (EtaleSiteHom.φ π1).hom) = _
      apply yoneda.map_injective
      simp only [CategoryTheory.Functor.map_preimage]
      have hφ : (EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom ≫
          (EtaleSiteHom.φ π1).hom = yoneda.map f := by
        show ((EtaleSiteHom.φ (chartFibreLift hW hv p q) ≫
          EtaleSiteHom.φ π1).hom) = yoneda.map f
        rw [← EtaleSiteHom.comp_φ, chartFibreLift_fst, hp]
        exact rfl
      exact ((Category.assoc _ _ _).trans (congrArg _ hφ)).trans
        ((Functor.map_comp yoneda _ _).symm.trans
          (congrArg (CategoryTheory.Functor.map yoneda) hcf))
    · show yoneda.preimage
          ((yoneda.map (Spec.map (CommRingCat.ofHom φD) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
            (EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom) ≫
            (EtaleSiteHom.φ π2).hom) = _
      apply yoneda.map_injective
      simp only [CategoryTheory.Functor.map_preimage]
      have hφ : (EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom ≫
          (EtaleSiteHom.φ π2).hom = yoneda.map g := by
        show ((EtaleSiteHom.φ (chartFibreLift hW hv p q) ≫
          EtaleSiteHom.φ π2).hom) = yoneda.map g
        rw [← EtaleSiteHom.comp_φ, chartFibreLift_snd, hq]
        exact rfl
      exact ((Category.assoc _ _ _).trans (congrArg _ hφ)).trans
        ((Functor.map_comp yoneda _ _).symm.trans
          (congrArg (CategoryTheory.Functor.map yoneda) hcg))
    · apply Units.ext
      show (Scheme.ΓSpecIso (CommRingCat.of Ω')).hom
          (representedGlobalSectionsEvaluation (Spec (CommRingCat.of Ω'))
            (globalFunctionsMap
              ((AlgSpace.ofScheme.map
                (Spec.map (CommRingCat.ofHom φD) ≫
                  TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
                EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom)
              (((inv (toSheafify J F)).app (op Robj)).hom
                (D0 : ↑(R.obj.obj (op Robj)))))) =
        φD ((D.germToFunctionField ⊤).hom
          ((representedGlobalSectionsEvaluation D)
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
              ((d p q) : ↑(R.obj.obj
                (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                  AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))))))
      set s0 : globalFunctions ((AlgSpace.ofScheme.obj D).obj) :=
        (((inv (toSheafify J F)).app
          (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
          ((d p q) : ↑(R.obj.obj
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))))) with hs0
      have hcomp : globalFunctionsMap
          ((AlgSpace.ofScheme.map
            (Spec.map (CommRingCat.ofHom φD) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
            EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom)
          (((inv (toSheafify J F)).app (op Robj)).hom
            (D0 : ↑(R.obj.obj (op Robj)))) =
        globalFunctionsMap
          (yoneda.map (Spec.map (CommRingCat.ofHom φD) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D))
          (globalFunctionsMap (EtaleSiteHom.φ (chartFibreLift hW hv p q)).hom
            (((inv (toSheafify J F)).app (op Robj)).hom
              (D0 : ↑(R.obj.obj (op Robj))))) :=
        (globalFunctionsMap_comp_apply _ _ _).symm
      have hpq : (R.obj.map (chartFibreLift hW hv p q).op).hom
          (D0 : ↑(R.obj.obj (op Robj))) =
          ((d p q) : ↑(R.obj.obj
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))) := by
        have h := hpull (chartFibreLift hW hv p q)
        rw [chartFibreLift_fst, chartFibreLift_snd] at h
        have hv2 := congrArg Units.val h
        simpa using hv2
      have ht1 : globalFunctionsMap
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D)) s0 =
        (representedGlobalSectionsEvaluation (Spec D.functionField)).symm
          ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
            ((representedGlobalSectionsEvaluation D) s0)) :=
        (congrArg _ (RingEquiv.symm_apply_apply _ _).symm).trans
          (representedGlobalSectionsEvaluation_transport _ _ _ _)
      have ht2 : globalFunctionsMap (yoneda.map (Spec.map (CommRingCat.ofHom φD)))
          ((representedGlobalSectionsEvaluation (Spec D.functionField)).symm
            ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
              ((representedGlobalSectionsEvaluation D) s0))) =
        (representedGlobalSectionsEvaluation (Spec (CommRingCat.of Ω'))).symm
          ((Spec.map (CommRingCat.ofHom φD)).appTop
            ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
              ((representedGlobalSectionsEvaluation D) s0))) :=
        representedGlobalSectionsEvaluation_transport _ _ _ _
      have hΓ : (Scheme.ΓSpecIso (CommRingCat.of Ω')).hom
          ((Spec.map (CommRingCat.ofHom φD)).appTop
            ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
              ((representedGlobalSectionsEvaluation D) s0))) =
        φD ((Scheme.ΓSpecIso D.functionField).hom
          ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
            ((representedGlobalSectionsEvaluation D) s0))) :=
        CategoryTheory.ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φD)) _
      have hu : (Scheme.ΓSpecIso D.functionField).hom
          ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).appTop
            ((representedGlobalSectionsEvaluation D) s0)) =
        (D.germToFunctionField ⊤).hom
          ((representedGlobalSectionsEvaluation D) s0) := by
        have happ := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app
          (X := D) ⊤
        have h2 := CategoryTheory.ConcreteCategory.congr_hom happ
          ((representedGlobalSectionsEvaluation D) s0)
        have e : (homOfLE (le_top :
            ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ⁻¹ᵁ
              (⊤ : D.Opens)) ≤ ⊤)).op =
            𝟙 (op (⊤ : (Spec D.functionField).Opens)) := Subsingleton.elim _ _
        show (Scheme.ΓSpecIso D.functionField).hom
          ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D).app ⊤
            ((representedGlobalSectionsEvaluation D) s0)) = _
        rw [h2, e]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        exact (congrArg (fun g : (Spec D.functionField).presheaf.obj
            (op (⊤ : (Spec D.functionField).Opens)) ⟶
            (Spec D.functionField).presheaf.obj (op (⊤ : (Spec D.functionField).Opens)) =>
          (Scheme.ΓSpecIso D.functionField).hom
          (g ((Scheme.ΓSpecIso D.functionField).inv
            ((D.germToFunctionField ⊤).hom
              ((representedGlobalSectionsEvaluation D) s0)))))
          ((Spec D.functionField).presheaf.map_id
            (op (⊤ : (Spec D.functionField).Opens)))).trans
          (CategoryTheory.Iso.inv_hom_id_apply _ _)
      have hcomp2 : globalFunctionsMap
          (yoneda.map (Spec.map (CommRingCat.ofHom φD) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D)) s0 =
        globalFunctionsMap (yoneda.map (Spec.map (CommRingCat.ofHom φD)))
          (globalFunctionsMap
            (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D))
            s0) := by
        rw [Functor.map_comp]
        exact (globalFunctionsMap_comp_apply _ _ _).symm
      rw [hcomp, htrans, hpq, hcomp2, ht1, ht2]
      exact (congrArg _ (RingEquiv.apply_symm_apply _ _)).trans
        (hΓ.trans (congrArg _ hu))

end HodgeAtoms.Stack
