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
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation_iso_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_chart_point_aut_pow_eq_one

/-!
# Inertia kills the powered transition unit, and test evaluation

Evaluation step of `generic_nonzero_rational_section`: for a natural unit cocycle `d` on
pairs of site arrows into a nonempty integral affine chart `U`, the value `D0 = d π1 π2` on
the overlap `R = U ×_X U` evaluates at field-valued points of `R`. Two such points with
the same source and target projections to `U` have the same value of the `N`-th power,
where `N` is the generic stabilizer order: their quotient lies in the inertia at the
generic point, which has order `N`. Evaluation is compatible with field maps, with
composition of points, is `1` on diagonal points, and at the point coming from an integral
affine test determines the evaluated powered cocycle by pure naturality. No Galois
extension and no orbit combinatorics occur here.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Field-point evaluation of the powered transition unit on the overlap: there is an
evaluation of units on field-valued points of the overlap, given by pullback of global
functions, compatible with field maps and composition, equal to `1` on diagonal points,
with the `N`-th power independent of the point given fixed source and target projections,
and computing the cocycle on integral affine tests by naturality. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation"]
theorem poweredValue_inertia_testEvaluation {B : Scheme.{u}} (X : StackOver B)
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
    let N : ℕ := IntegralSubstack.genericStabilizerOrder X hX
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
      (∀ {L : Type u} [Field L]
        (α β : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
          yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π1).hom) →
        ∃ γ : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V),
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
            yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) ∧
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
            yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom) ∧
          eval γ = eval α * eval β) ∧
      (∀ {L : Type u} [Field L] (η : U.functionField →+* L)
        (α β : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
        yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom η) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
        yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom η) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
        yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
          yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom) →
        (eval α) ^ N = (eval β) ^ N) ∧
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
  intro N J F R Uobj hW hv Robj π1 π2 D0
  obtain ⟨eval, diag, hformula, hfield, hproj1, hproj2, hdproj1, hdproj2, hdiag1, htest⟩ :=
    poweredValue_inertia_testEvaluation_naturality X hX _hall t ht d hnatd hcocd
  have hisoComp := fun {L : Type u} [Field L] =>
    poweredValue_inertia_testEvaluation_iso_comp X.X hX.isDeligneMumford t ht d hnatd hcocd
      eval hformula (L := L)
  have hπ1 : ∀ {L : Type u} [Field L]
      (α : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V),
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
        (α.hom.app (op (Spec (CommRingCat.of L))) (𝟙 _)).fst.as := by
    intro L _ α
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_preimage]
    apply yonedaEquiv.injective
    erw [yonedaEquiv_yoneda_map]
    rfl
  have hπ2 : ∀ {L : Type u} [Field L]
      (α : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V),
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
        (α.hom.app (op (Spec (CommRingCat.of L))) (𝟙 _)).snd.as := by
    intro L _ α
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_preimage]
    apply yonedaEquiv.injective
    erw [yonedaEquiv_yoneda_map]
    rfl
  have hpt_eq : ∀ {L : Type u} [Field L]
      (α : AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)
      (a b : Spec (CommRingCat.of L) ⟶ U),
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) = a →
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) = b →
      ∃ e : (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk a)) ≅
        (Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (ULift.up (Discrete.mk b)),
        α = ObjectProperty.homMk (yonedaEquiv.symm
          (⟨Discrete.mk a, Discrete.mk b, e⟩ :
            Robj.V.obj.obj (op (Spec (CommRingCat.of L))))) := by
    intro L _ α a b ha hb
    rw [hπ1 α] at ha
    rw [hπ2 α] at hb
    subst ha
    subst hb
    refine ⟨(α.hom.app (op (Spec (CommRingCat.of L))) (𝟙 _)).iso, ?_⟩
    apply ObjectProperty.hom_ext
    apply yonedaEquiv.injective
    erw [Equiv.apply_symm_apply]
    change α.hom.app (op (Spec (CommRingCat.of L))) (𝟙 _) = _
    cases α.hom.app (op (Spec (CommRingCat.of L))) (𝟙 _) with
    | mk fst snd iso =>
      cases fst
      cases snd
      rfl
  have hcomp : ∀ {L : Type u} [Field L]
      (α β : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
        yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π1).hom) →
      ∃ γ : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V),
        yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
          yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) ∧
        yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
          yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom) ∧
        eval γ = eval α * eval β := by
    intro L _ α β hαβ
    set a := yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom)
    set b := yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom)
    set c := yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom)
    obtain ⟨e₁, hα⟩ := hpt_eq α a b rfl rfl
    obtain ⟨e₂, hβ⟩ := hpt_eq β b c hαβ.symm rfl
    refine ⟨ObjectProperty.homMk (yonedaEquiv.symm
        (⟨Discrete.mk a, Discrete.mk c, e₁ ≪≫ e₂⟩ :
          Robj.V.obj.obj (op (Spec (CommRingCat.of L))))), ?_, ?_, ?_⟩
    · rw [hπ1]
      exact congrArg (fun p : Robj.V.obj.obj (op (Spec (CommRingCat.of L))) => p.fst.as)
        (Equiv.apply_symm_apply yonedaEquiv _)
    · rw [hπ2]
      exact congrArg (fun p : Robj.V.obj.obj (op (Spec (CommRingCat.of L))) => p.snd.as)
        (Equiv.apply_symm_apply yonedaEquiv _)
    · rw [hα, hβ]
      exact hisoComp a b c e₁ e₂
  have hinertia : ∀ {L : Type u} [Field L] (η : U.functionField →+* L)
      (α β : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of L)) ⟶ Robj.V)),
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
        Spec.map (CommRingCat.ofHom η) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
      yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π1).hom) =
        Spec.map (CommRingCat.ofHom η) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
        yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom) →
      (eval α) ^ N = (eval β) ^ N := by
    intro L _ η α β hα1 hβ1 hαβ2
    set x := Spec.map (CommRingCat.ofHom η) ≫
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U
    set y := yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π2).hom)
    obtain ⟨eα, hαeq⟩ := hpt_eq α x y hα1 hαβ2
    obtain ⟨eβ, hβeq⟩ := hpt_eq β x y hβ1 rfl
    let Φ : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) →* Lˣ :=
      { toFun := fun g => eval (ObjectProperty.homMk (yonedaEquiv.symm
          (⟨Discrete.mk x, Discrete.mk x, g.asIso⟩ :
            Robj.V.obj.obj (op (Spec (CommRingCat.of L))))))
        map_mul' := fun g₁ g₂ => by
          change eval (ObjectProperty.homMk (yonedaEquiv.symm
            (⟨Discrete.mk x, Discrete.mk x, (g₁ * g₂).asIso⟩ :
              Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) = _
          rw [Aut.mul_asIso, hisoComp x x x g₂.asIso g₁.asIso, mul_comm]
        map_one' := by
          have h1 : (1 : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)))).asIso ≪≫
              (1 : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)))).asIso =
              (1 : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)))).asIso := by
            apply Iso.ext
            simp
          have h11 := hisoComp x x x
            (1 : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)))).asIso
            (1 : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)))).asIso
          rw [h1] at h11
          exact mul_eq_left.mp h11.symm }
    let g : Aut ((Uobj.v.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) := Aut.of (eα ≪≫ eβ.symm)
    have heq : g.asIso ≪≫ eβ = eα := by
      apply Iso.ext
      simp [g]
    have hmul : eval (ObjectProperty.homMk (yonedaEquiv.symm
        (⟨Discrete.mk x, Discrete.mk y, eα⟩ :
          Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) =
      Φ g * eval (ObjectProperty.homMk (yonedaEquiv.symm
        (⟨Discrete.mk x, Discrete.mk y, eβ⟩ :
          Robj.V.obj.obj (op (Spec (CommRingCat.of L)))))) := by
      rw [← heq]
      exact hisoComp x x y g.asIso eβ
    have hpow : g ^ N = 1 :=
      genericChartPoint_aut_pow_eq_one X hX _hall t ht η g
    rw [hαeq, hβeq, hmul, mul_pow, ← map_pow, hpow, map_one, one_mul]
  exact ⟨eval, diag, hformula, hfield, hproj1, hproj2, hdproj1, hdproj2, hdiag1, hcomp,
    hinertia, htest⟩

end HodgeAtoms.Stack
