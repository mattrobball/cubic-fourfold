module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.structure_sheaf_detection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Spread the cocycle equality to every test over a prescribed chart open. -/
@[blueprint "spread_cocycle_solution"]
theorem spreadCocycleSolution
    {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [AlgebraicGeometry.IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    [IsIso (toSheafify (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor))] :
    let J := etaleTopology X.X.toSchPseudofunctor
    let F := structurePresheaf X.X.toSchPseudofunctor
    let R : Sheaf J CommRingCat.{u + 1} := (presheafToSheaf J CommRingCat.{u + 1}).obj F
    ∀ (n : ℕ)
      (d : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (_p _q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        (↑(R.obj.obj (op T)))ˣ),
      (∀ {S T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (φ : S ⟶ T)
        (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        Units.map (R.obj.map φ.op).hom (d p q) = d (φ ≫ p) (φ ≫ q)) →
      ∀ (h : U.functionField),
      (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
          (tD : StackInGroupoids.Hom (schemeStack D) X.X)
          (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
          (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶
            (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))
          (f g : D ⟶ U) [IsDominant f] [IsDominant g],
          EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
          EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) h =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) h *
              D.germToFunctionField ⊤
                (representedGlobalSectionsEvaluation D
                  (((inv (toSheafify J F)).app
                    (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                    (↑(d p q) ^ n)))) →
      ∀ (Vopen : U.Opens) (_ : Nonempty Vopen)
        (htV : IsRepresentableWith (HoldsViaSome @Etale)
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Vopen.ι)).vcomp t))
        (aΓ : (Γ(Vopen.toScheme, ⊤))ˣ),
        (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p q : D ⟶ Vopen.toScheme)
          [IsDominant p] [IsDominant q] (c : Γ(D, ⊤)),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (q ≫ Vopen.ι)) h =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ Vopen.ι)) h *
              D.germToFunctionField ⊤ c →
          q.appTop aΓ.val = p.appTop aΓ.val * c) →
        let V := Vopen.toScheme
        let tV := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Vopen.ι)).vcomp t
        ∃ (j : (⟨AlgSpace.ofScheme.obj V, tV, htV⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶
            (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))
        (a : (↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj V, tV, htV⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))))ˣ),
        ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
          (p q : T ⟶ (⟨AlgSpace.ofScheme.obj V, tV, htV⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
          (R.obj.map q.op).hom
              (a : ↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj V, tV, htV⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))) =
            (R.obj.map p.op).hom
              (a : ↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj V, tV, htV⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))) *
              (↑(d (p ≫ j) (q ≫ j)) ^ n) := by
  intro J F R n d hnat h hhid Vopen hVne htV aΓ hform2
  dsimp only
  have hVne' : Nonempty Vopen.toScheme := by
    obtain ⟨⟨x, hx⟩⟩ := hVne
    exact ⟨⟨x, hx⟩⟩
  have : Nonempty Vopen.toScheme := hVne'
  let Vobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Vopen.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Vopen.ι)).vcomp t, htV⟩
  let j : Vobj ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) :=
    ⟨AlgSpace.ofScheme.map Vopen.ι, Iso.refl _⟩
  have hjφ : EtaleSiteHom.φ j = AlgSpace.ofScheme.map Vopen.ι := rfl
  let aF : (↑(F.obj (op Vobj)))ˣ :=
    Units.map
      (representedGlobalSectionsEvaluation Vopen.toScheme).symm.toRingHom.toMonoidHom
      aΓ
  let a : (↑(R.obj.obj (op Vobj)))ˣ :=
    Units.map ((toSheafify J F).app (op Vobj)).hom.toMonoidHom aF
  have haF : (aF : ↑(F.obj (op Vobj))) =
      (representedGlobalSectionsEvaluation Vopen.toScheme).symm
        (aΓ : Γ(Vopen.toScheme, ⊤)) := rfl
  have ha : (a : ↑(R.obj.obj (op Vobj))) =
      ((toSheafify J F).app (op Vobj)).hom (aF : ↑(F.obj (op Vobj))) := rfl
  -- Evaluation of a restriction of `a` along a scheme chart is the scheme pullback.
  have hev : ∀ {D : Scheme.{u}}
      (tD : StackInGroupoids.Hom (schemeStack D) X.X)
      (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
      (s : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Vobj)
      (fs : D ⟶ Vopen.toScheme),
      EtaleSiteHom.φ s = AlgSpace.ofScheme.map fs →
      representedGlobalSectionsEvaluation D
          (((inv (toSheafify J F)).app
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
            ((R.obj.map s.op).hom (a : ↑(R.obj.obj (op Vobj))))) =
        fs.appTop (aΓ : Γ(Vopen.toScheme, ⊤)) := by
    intro D tD htD s fs hfs
    have hnat1 : (R.obj.map s.op).hom (a : ↑(R.obj.obj (op Vobj))) =
        ((toSheafify J F).app (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
          ((F.map s.op).hom (aF : ↑(F.obj (op Vobj)))) := by
      have h1 := congrArg (fun g => g.hom (aF : ↑(F.obj (op Vobj))))
        ((toSheafify J F).naturality s.op)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      rw [ha]
      exact h1.symm
    have hmapF : (F.map s.op).hom (aF : ↑(F.obj (op Vobj))) =
        globalFunctionsMap (yoneda.map fs)
          ((representedGlobalSectionsEvaluation Vopen.toScheme).symm
            (aΓ : Γ(Vopen.toScheme, ⊤))) := by
      rw [haF, structurePresheaf_map_hom]
      show globalFunctionsMap (EtaleSiteHom.φ s).hom
          ((representedGlobalSectionsEvaluation Vopen.toScheme).symm
            (aΓ : Γ(Vopen.toScheme, ⊤))) = _
      rw [hfs, AlgSpace.ofScheme_map_hom]
      rfl
    have hinv : ∀ x : ↑(F.obj (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))),
        (((inv (toSheafify J F)).app
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
          (((toSheafify J F).app
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom x)) = x := by
      intro x
      simp
    calc representedGlobalSectionsEvaluation D
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
              ((R.obj.map s.op).hom (a : ↑(R.obj.obj (op Vobj)))))
        = representedGlobalSectionsEvaluation D
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
              (((toSheafify J F).app
                (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                  AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                ((F.map s.op).hom (aF : ↑(F.obj (op Vobj)))))) := by
          rw [hnat1]
      _ = representedGlobalSectionsEvaluation D
            ((F.map s.op).hom (aF : ↑(F.obj (op Vobj)))) := by
          rw [hinv]
      _ = representedGlobalSectionsEvaluation D
            (globalFunctionsMap (yoneda.map fs)
              ((representedGlobalSectionsEvaluation Vopen.toScheme).symm
                (aΓ : Γ(Vopen.toScheme, ⊤)))) := by
          rw [hmapF]
      _ = fs.appTop (aΓ : Γ(Vopen.toScheme, ⊤)) := by
          rw [representedGlobalSectionsEvaluation_transport,
            RingEquiv.apply_symm_apply]
  -- The evaluation map at a scheme chart is injective.
  have hinj : ∀ {D : Scheme.{u}}
      (tD : StackInGroupoids.Hom (schemeStack D) X.X)
      (htD : IsRepresentableWith (HoldsViaSome @Etale) tD),
      Function.Injective
        (fun x : ↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))) =>
          representedGlobalSectionsEvaluation D
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom x)) := by
    intro D tD htD
    apply Function.Injective.comp
      (representedGlobalSectionsEvaluation D).injective
    apply Function.LeftInverse.injective
      (g := ((toSheafify J F).app
        (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom)
    intro x
    simp
  refine ⟨j, a, ?_⟩
  intro T p q
  apply structureSheaf_eq_of_forall_integralChart_restrict X hX _hall
  intro D hDaff hDint hDne tD htD r
  have : IsAffine D := hDaff
  have : AlgebraicGeometry.IsIntegral D := hDint
  have : Nonempty D := hDne
  let fp : D ⟶ Vopen.toScheme :=
    yoneda.preimage (EtaleSiteHom.φ (r ≫ p)).hom
  let fq : D ⟶ Vopen.toScheme :=
    yoneda.preimage (EtaleSiteHom.φ (r ≫ q)).hom
  have hφp : EtaleSiteHom.φ (r ≫ p) = AlgSpace.ofScheme.map fp := by
    apply ObjectProperty.hom_ext
    show (EtaleSiteHom.φ (r ≫ p)).hom = (AlgSpace.ofScheme.map fp).hom
    rw [AlgSpace.ofScheme_map_hom]
    exact (yoneda.map_preimage _).symm
  have hφq : EtaleSiteHom.φ (r ≫ q) = AlgSpace.ofScheme.map fq := by
    apply ObjectProperty.hom_ext
    show (EtaleSiteHom.φ (r ≫ q)).hom = (AlgSpace.ofScheme.map fq).hom
    rw [AlgSpace.ofScheme_map_hom]
    exact (yoneda.map_preimage _).symm
  have hfp_et : Etale fp := by
    apply (schemeYoneda_morphism_isEtale_iff Vopen.toScheme D fp).mpr
    rw [← hφp]
    exact etaleSiteHom_isEtale X.X hX.isDeligneMumford (r ≫ p)
  have hfq_et : Etale fq := by
    apply (schemeYoneda_morphism_isEtale_iff Vopen.toScheme D fq).mpr
    rw [← hφq]
    exact etaleSiteHom_isEtale X.X hX.isDeligneMumford (r ≫ q)
  have : Etale fp := hfp_et
  have : Etale fq := hfq_et
  have : IsDominant fp :=
    AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenMap fp
      (Stacks.AlgebraicGeometry.isOpenMap_of_etale fp hfp_et)
  have : IsDominant fq :=
    AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenMap fq
      (Stacks.AlgebraicGeometry.isOpenMap_of_etale fq hfq_et)
  have : IsDominant Vopen.ι :=
    AlgebraicGeometry.Opens.isDominant_ι
      (Vopen.isOpen.dense (Set.nonempty_coe_sort.mp hVne))
  have : IsDominant (fp ≫ Vopen.ι) := inferInstance
  have : IsDominant (fq ≫ Vopen.ι) := inferInstance
  have hφpj : EtaleSiteHom.φ ((r ≫ p) ≫ j) =
      AlgSpace.ofScheme.map (fp ≫ Vopen.ι) := by
    rw [EtaleSiteHom.comp_φ, hφp, hjφ]
    exact (AlgSpace.ofScheme.map_comp fp Vopen.ι).symm
  have hφqj : EtaleSiteHom.φ ((r ≫ q) ≫ j) =
      AlgSpace.ofScheme.map (fq ≫ Vopen.ι) := by
    rw [EtaleSiteHom.comp_φ, hφq, hjφ]
    exact (AlgSpace.ofScheme.map_comp fq Vopen.ι).symm
  have hbig := hhid tD htD ((r ≫ p) ≫ j) ((r ≫ q) ≫ j)
    (fp ≫ Vopen.ι) (fq ≫ Vopen.ι) hφpj hφqj
  set cΓ : Γ(D, ⊤) := representedGlobalSectionsEvaluation D
    (((inv (toSheafify J F)).app
      (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
      (↑(d ((r ≫ p) ≫ j) ((r ≫ q) ≫ j)) ^ n)) with hcΓ
  have hsec := hform2 fp fq cΓ hbig
  have hcomp : ∀ {S : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (u : S ⟶ T) (w : T ⟶ Vobj),
      (R.obj.map u.op).hom ((R.obj.map w.op).hom (a : ↑(R.obj.obj (op Vobj)))) =
        (R.obj.map (u ≫ w).op).hom (a : ↑(R.obj.obj (op Vobj))) := by
    intro S u w
    simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp,
      RingHom.comp_apply]
  have hcoef : (R.obj.map r.op).hom
        (↑(d (p ≫ j) (q ≫ j)) : ↑(R.obj.obj (op T))) =
      (↑(d ((r ≫ p) ≫ j) ((r ≫ q) ≫ j)) :
        ↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))) := by
    have h1 := hnat r (p ≫ j) (q ≫ j)
    rw [← Category.assoc r p j, ← Category.assoc r q j] at h1
    exact congrArg Units.val h1
  change (R.obj.map r.op).hom ((R.obj.map q.op).hom (a : ↑(R.obj.obj (op Vobj)))) =
    (R.obj.map r.op).hom ((R.obj.map p.op).hom (a : ↑(R.obj.obj (op Vobj))) *
      (↑(d (p ≫ j) (q ≫ j)) ^ n))
  rw [hcomp r q, map_mul, map_pow, hcomp r p, hcoef]
  apply hinj tD htD
  dsimp only
  have hsplit : ∀ x y : ↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))),
      representedGlobalSectionsEvaluation D
          (((inv (toSheafify J F)).app
            (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom (x * y)) =
        representedGlobalSectionsEvaluation D
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom x) *
          representedGlobalSectionsEvaluation D
            (((inv (toSheafify J F)).app
              (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom y) := by
    intro x y
    rw [map_mul]
    exact map_mul _ _ _
  rw [hev tD htD (r ≫ q) fq hφq, hsplit, hev tD htD (r ≫ p) fp hφp]
  rw [hcΓ] at hsec
  exact hsec

end HodgeAtoms.Stack
