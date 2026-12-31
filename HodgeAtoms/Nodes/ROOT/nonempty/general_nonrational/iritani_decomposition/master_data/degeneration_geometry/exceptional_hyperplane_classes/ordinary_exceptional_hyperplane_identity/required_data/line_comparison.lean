module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import StacksFrontier.RingTheory.TensorProduct.IsBaseChangeSpan
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison.degree_correction
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso.api

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

private theorem pulledIdealInclusion_smul_comm
    {X B : Scheme.{u}} (b : B ⟶ X) (I : X.IdealSheafData)
    (hIqc : I.toModules.IsQuasicoherent)
    (U : X.affineOpens) (V : B.affineOpens) (hVU : V.val ≤ b ⁻¹ᵁ U.val)
    (x y : Γ((Scheme.Modules.pullback b).obj I.toModules, V.val)) :
    (show Γ(B, V.val) from
      ((((Scheme.Modules.pullback b).map
          ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom).app V.val) x)) • y =
    (show Γ(B, V.val) from
      ((((Scheme.Modules.pullback b).map
          ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom).app V.val) y)) • x := by
  letI := hIqc
  set idealIncl : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι with hidealIncl
  set lam : (Scheme.Modules.pullback b).obj I.toModules ⟶
      SheafOfModules.unit B.ringCatSheaf :=
    (Scheme.Modules.pullback b).map idealIncl ≫
      (Scheme.Modules.pullbackObjUnitIso b).hom with hlam
  let lamS : Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) →
      Γ(B, V.val) := fun z ↦ lam.app V.val z
  let idealS : Γ(I.toModules, U.val) → Γ(X, U.val) :=
    fun s ↦ idealIncl.app U.val s
  have hlamS_smul : ∀ (c : Γ(B, V.val))
      (a : Γ((Scheme.Modules.pullback b).obj I.toModules, V.val)),
      lamS (c • a) = c • lamS a := fun c a ↦ lam.app_smul c a
  have hlamS_add : ∀ (a₁ a₂ : Γ((Scheme.Modules.pullback b).obj I.toModules, V.val)),
      lamS (a₁ + a₂) = lamS a₁ + lamS a₂ := fun a₁ a₂ ↦ map_add _ _ _
  have hlamS_zero : lamS 0 = 0 := map_zero _
  letI : Algebra Γ(X, U.val) Γ(B, V.val) :=
    (b.appLE U.val V.val hVU).hom.toAlgebra
  letI : Module Γ(X, U.val) Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) :=
    Module.compHom _ (algebraMap Γ(X, U.val) Γ(B, V.val))
  haveI : IsScalarTower Γ(X, U.val) Γ(B, V.val)
      Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) :=
    IsScalarTower.of_compHom _ _ _
  let φlin : Γ(I.toModules, U.val) →ₗ[Γ(X, U.val)]
      Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) :=
    { toFun := b.pullbackSectionsLE I.toModules U.val V.val hVU
      map_add' := map_add _
      map_smul' := fun r s ↦
        (b.pullbackSectionsLE I.toModules U.val V.val hVU).map_smulₛₗ r s }
  have hBC : IsBaseChange Γ(B, V.val) φlin :=
    b.isBaseChange_pullbackSectionsLE I.toModules U.property V.property hVU
      (fun _ ↦ rfl) φlin (fun _ ↦ rfl)
  have hspan := (Stacks.IsBaseChange.span_range_eq_top hBC)
  have hunit : ∀ r : Γ(X, U.val),
      (Scheme.Modules.pullbackObjUnitIso b).hom.app V.val
          (b.pullbackSectionsLE (SheafOfModules.unit X.ringCatSheaf) U.val V.val hVU
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r)) =
        b.appLE U.val V.val hVU r := by
    intro r
    have happly : b.pullbackSectionsLE (SheafOfModules.unit X.ringCatSheaf) U.val V.val
          hVU
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r) =
        ((Scheme.Modules.pullback b).obj
            (SheafOfModules.unit X.ringCatSheaf)).presheaf.map (homOfLE hVU).op
          (b.pullbackSections (SheafOfModules.unit X.ringCatSheaf) U.val
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r)) :=
      Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _
    have hnat : (MonoidalCategoryStruct.tensorUnit B.Modules).presheaf.map
          (homOfLE hVU).op
          ((Scheme.Modules.pullbackObjUnitIso b).hom.app (b ⁻¹ᵁ U.val)
            (b.pullbackSections (SheafOfModules.unit X.ringCatSheaf) U.val
              (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r))) =
        (Scheme.Modules.pullbackObjUnitIso b).hom.app V.val
          (((Scheme.Modules.pullback b).obj
              (SheafOfModules.unit X.ringCatSheaf)).presheaf.map (homOfLE hVU).op
            (b.pullbackSections (SheafOfModules.unit X.ringCatSheaf) U.val
              (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r))) := by
      have h := (Scheme.Modules.pullbackObjUnitIso b).hom.mapPresheaf.naturality_apply
        (homOfLE hVU).op
        (b.pullbackSections (SheafOfModules.unit X.ringCatSheaf) U.val
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r))
      simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at h
      exact h.symm
    have hεapp : (Scheme.Modules.pullbackObjUnitIso b).hom.app (b ⁻¹ᵁ U.val)
          (b.pullbackSections (SheafOfModules.unit X.ringCatSheaf) U.val
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) r)) =
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (b ⁻¹ᵁ U.val))
          (b.app U.val r) :=
      Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε b U.val r
    rw [happly, ← hnat, hεapp, Scheme.Modules.sectionsFunctor_ε]
    rfl
  have hlam_pb : ∀ s : Γ(I.toModules, U.val),
      lamS (b.pullbackSectionsLE I.toModules U.val V.val hVU s) =
        b.appLE U.val V.val hVU (idealS s) := by
    intro s
    have step1 : ((Scheme.Modules.pullback b).map idealIncl).app V.val
          (b.pullbackSectionsLE I.toModules U.val V.val hVU s) =
        b.pullbackSectionsLE (SheafOfModules.unit X.ringCatSheaf) U.val V.val hVU
          (idealIncl.app U.val s) :=
      b.pullbackSectionsLE_naturality I.toModules U.val V.val hVU idealIncl s
    have hε : idealIncl.app U.val s =
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val) (idealS s) := by
      show idealIncl.app U.val s =
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val)
          (idealIncl.app U.val s)
      rw [Scheme.Modules.sectionsFunctor_ε]
      rfl
    show lam.app V.val (b.pullbackSectionsLE I.toModules U.val V.val hVU s) =
      b.appLE U.val V.val hVU (idealS s)
    have e1 : lam.app V.val (b.pullbackSectionsLE I.toModules U.val V.val hVU s) =
        (Scheme.Modules.pullbackObjUnitIso b).hom.app V.val
          (((Scheme.Modules.pullback b).map idealIncl).app V.val
            (b.pullbackSectionsLE I.toModules U.val V.val hVU s)) := rfl
    have e2 : (Scheme.Modules.pullbackObjUnitIso b).hom.app V.val
          (((Scheme.Modules.pullback b).map idealIncl).app V.val
            (b.pullbackSectionsLE I.toModules U.val V.val hVU s)) =
        (Scheme.Modules.pullbackObjUnitIso b).hom.app V.val
          (b.pullbackSectionsLE (SheafOfModules.unit X.ringCatSheaf) U.val V.val hVU
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.val)
              (idealS s))) := by rw [step1, hε]
    exact e1.trans (e2.trans (hunit (idealS s)))
  have hsymm : ∀ s t : Γ(I.toModules, U.val),
      (idealS s) • t = (idealS t) • s := by
    intro s t
    have hsval : idealS s =
        ((I.toModulesSectionsEquiv U s : I.ideal U) : Γ(X, U.val)) := by
      rw [I.coe_toModulesSectionsEquiv]
      rfl
    have htval : idealS t =
        ((I.toModulesSectionsEquiv U t : I.ideal U) : Γ(X, U.val)) := by
      rw [I.coe_toModulesSectionsEquiv]
      rfl
    apply (I.toModulesSectionsEquiv U).injective
    rw [map_smul, map_smul]
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul, ← hsval, ← htval]
    exact mul_comm _ _
  have hgen : ∀ s t : Γ(I.toModules, U.val),
      lamS (b.pullbackSectionsLE I.toModules U.val V.val hVU s) •
          b.pullbackSectionsLE I.toModules U.val V.val hVU t =
        lamS (b.pullbackSectionsLE I.toModules U.val V.val hVU t) •
          b.pullbackSectionsLE I.toModules U.val V.val hVU s := by
    intro s t
    have e₁ : (b.appLE U.val V.val hVU (idealS s)) •
          b.pullbackSectionsLE I.toModules U.val V.val hVU t =
        b.pullbackSectionsLE I.toModules U.val V.val hVU ((idealS s) • t) :=
      ((b.pullbackSectionsLE I.toModules U.val V.val hVU).map_smulₛₗ
        (idealS s) t).symm
    have e₂ : (b.appLE U.val V.val hVU (idealS t)) •
          b.pullbackSectionsLE I.toModules U.val V.val hVU s =
        b.pullbackSectionsLE I.toModules U.val V.val hVU ((idealS t) • s) :=
      ((b.pullbackSectionsLE I.toModules U.val V.val hVU).map_smulₛₗ
        (idealS t) s).symm
    rw [hlam_pb s, hlam_pb t, e₁, e₂, hsymm s t]
  let T : Submodule Γ(B, V.val)
      Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) :=
    { carrier := {z | ∀ w, lamS z • w = lamS w • z}
      add_mem' := by
        intro a₁ a₂ ha₁ ha₂ w
        rw [hlamS_add, add_smul, ha₁ w, ha₂ w, smul_add]
      zero_mem' := by
        intro w
        simp [hlamS_zero]
      smul_mem' := by
        intro c a ha w
        have h := congrArg (fun z ↦ c • z) (ha w)
        rw [hlamS_smul]
        refine (by rw [smul_eq_mul, mul_smul] :
          (c • lamS a) • w = c • (lamS a • w)).trans (h.trans ?_)
        exact smul_comm c (lamS w) a }
  have hpb_mem : ∀ s : Γ(I.toModules, U.val),
      b.pullbackSectionsLE I.toModules U.val V.val hVU s ∈ T := by
    intro s w
    let Ts : Submodule Γ(B, V.val)
        Γ((Scheme.Modules.pullback b).obj I.toModules, V.val) :=
      { carrier := {w | lamS
              (b.pullbackSectionsLE I.toModules U.val V.val hVU s) • w =
          lamS w •
            b.pullbackSectionsLE I.toModules U.val V.val hVU s}
        add_mem' := by
          intro w₁ w₂ hw₁ hw₂
          show lamS
              (b.pullbackSectionsLE I.toModules U.val V.val hVU s) • (w₁ + w₂) =
            lamS (w₁ + w₂) •
              b.pullbackSectionsLE I.toModules U.val V.val hVU s
          rw [hlamS_add, smul_add, hw₁, hw₂, add_smul]
        zero_mem' := by simp [hlamS_zero]
        smul_mem' := by
          intro c w hw
          have h := congrArg (fun z ↦ c • z) hw
          show lamS
              (b.pullbackSectionsLE I.toModules U.val V.val hVU s) • (c • w) =
            lamS (c • w) •
              b.pullbackSectionsLE I.toModules U.val V.val hVU s
          rw [hlamS_smul]
          refine (smul_comm c _ w).symm.trans (h.trans ?_)
          rw [smul_eq_mul, mul_smul] }
    have hsub : Set.range φlin ⊆ Ts := by
      rintro _ ⟨t, rfl⟩
      exact hgen s t
    have hwmem : w ∈ Submodule.span Γ(B, V.val) (Set.range φlin) := by
      rw [hspan]
      exact Submodule.mem_top
    exact Submodule.span_le.mpr hsub hwmem
  have hsubT : Set.range φlin ⊆ T := by
    rintro _ ⟨s, rfl⟩
    exact hpb_mem s
  have hxmem : x ∈ Submodule.span Γ(B, V.val) (Set.range φlin) := by
    rw [hspan]
    exact Submodule.mem_top
  exact Submodule.span_le.mpr hsubT hxmem y

-- Generic strengthening of `moduleQuotient_square_transport`: the solution is an isomorphism.
private theorem ordinaryExceptionalAlpha_transport : ∀ {X X' Y Y' S S' : Scheme.{u}}
    (f : X' ⟶ X) (k : Y' ⟶ Y) (g : S' ⟶ S)
    (a : X ⟶ Y) (b : X' ⟶ Y') (r : Y ⟶ S) (s : Y' ⟶ S')
    (p : X ⟶ S) (t : X' ⟶ S')
    (ha : a ≫ r = p) (hb : b ≫ s = t)
    (hf : f ≫ a = b ≫ k) (hk : k ≫ r = s ≫ g) (hw : f ≫ p = t ≫ g)
    {M : Scheme.Modules S} {N : Scheme.Modules S'}
    (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    {L : Scheme.Modules Y} {L' : Scheme.Modules Y'}
    {K : Scheme.Modules X} {K' : Scheme.Modules X'}
    (u : (Scheme.Modules.pullback r).obj M ⟶ L)
    (v : (Scheme.Modules.pullback s).obj N ⟶ L')
    (q : (Scheme.Modules.pullback p).obj M ⟶ K)
    (q' : (Scheme.Modules.pullback t).obj N ⟶ K')
    (i : K ≅ (Scheme.Modules.pullback a).obj L)
    (j : K' ≅ (Scheme.Modules.pullback b).obj L')
    (hi : q = (Scheme.Modules.pullbackCongr ha.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp a r).inv.app M ≫
        (Scheme.Modules.pullback a).map u ≫ i.inv)
    (hj : q' = (Scheme.Modules.pullbackCongr hb.symm).hom.app N ≫
      (Scheme.Modules.pullbackComp b s).inv.app N ≫
        (Scheme.Modules.pullback b).map v ≫ j.inv)
    (ψ : (Scheme.Modules.pullback k).obj L ⟶ L')
    (hψ : (Scheme.Modules.pullbackComp s g).hom.app M ≫
      (Scheme.Modules.pullbackCongr hk.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp k r).inv.app M ≫
          (Scheme.Modules.pullback k).map u ≫ ψ =
      (Scheme.Modules.pullback s).map e ≫ v)
    (hψiso : IsIso ψ),
    ∃ θ : (Scheme.Modules.pullback f).obj K ≅ K',
      (Scheme.Modules.pullbackComp t g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hw.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp f p).inv.app M ≫
            (Scheme.Modules.pullback f).map q ≫ θ.hom =
      (Scheme.Modules.pullback t).map e ≫ q' := by
  intro X X' Y Y' S S' f k g a b r s p t ha hb hf hk hw M N e L L' K K'
    u v q q' i j hi hj ψ hψ hψiso
  classical
  let c := Scheme.Modules.pullbackCompIsoOfCommSq
    (show CommSq f b a k from ⟨hf⟩)
  let θ : (Scheme.Modules.pullback f).obj K ⟶ K' :=
    (Scheme.Modules.pullback f).map i.hom ≫ c.hom.app L ≫
      (Scheme.Modules.pullback b).map ψ ≫ j.inv
  have hθ : (Scheme.Modules.pullbackComp t g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hw.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp f p).inv.app M ≫
            (Scheme.Modules.pullback f).map q ≫ θ =
      (Scheme.Modules.pullback t).map e ≫ q' := by
    have hi' : q ≫ i.hom = (Scheme.Modules.pullbackCongr ha.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp a r).inv.app M ≫
          (Scheme.Modules.pullback a).map u := by
      rw [hi]
      simp only [Category.assoc, i.inv_hom_id, Category.comp_id]
    have hj' : q' ≫ j.hom = (Scheme.Modules.pullbackCongr hb.symm).hom.app N ≫
        (Scheme.Modules.pullbackComp b s).inv.app N ≫
          (Scheme.Modules.pullback b).map v := by
      rw [hj]
      simp only [Category.assoc, j.inv_hom_id, Category.comp_id]
    clear hi hj
    subst p t
    simp [Scheme.Modules.pullbackCongr] at hi' hj'
    apply (cancel_mono j.hom).mp
    dsimp only [θ]
    simp only [Category.assoc, j.inv_hom_id, Category.comp_id, hj']
    have hn := c.hom.naturality_assoc u ((Scheme.Modules.pullback b).map ψ)
    simp only [Functor.comp_map] at hn
    rw [← Functor.map_comp_assoc, hi', Functor.map_comp,
      Category.assoc ((Scheme.Modules.pullback f).map _), hn,
      ← Functor.map_comp, (Scheme.Modules.pullbackComp b s).inv.naturality_assoc e,
      Functor.comp_map, ← Functor.map_comp _ ((Scheme.Modules.pullback s).map e), ← hψ]
    have hcast : ∀ {d d' : X' ⟶ Y} (h : d = d'),
        (Scheme.Modules.pullbackComp d r).inv.app M ≫
          (Scheme.Modules.pullbackCongr h).hom.app ((Scheme.Modules.pullback r).obj M) =
        eqToHom (by rw [h]) ≫ (Scheme.Modules.pullbackComp d' r).inv.app M := by
      intro d d' h
      subst d'
      simp [Scheme.Modules.pullbackCongr]
    dsimp only [c]
    rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp only [Functor.map_comp, Category.assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
      Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (f ≫ a) r).inv.app M), hcast]
    simp [Scheme.Modules.pullbackCongr]
  haveI : IsIso ψ := hψiso
  haveI : IsIso θ := by
    dsimp only [θ]
    haveI hi_iso : IsIso ((Scheme.Modules.pullback f).map i.hom) :=
      Functor.map_isIso _ i.hom
    haveI hc_iso : IsIso (c.hom.app L) := by
      infer_instance
    haveI hb_iso : IsIso ((Scheme.Modules.pullback b).map ψ) :=
      Functor.map_isIso _ ψ
    haveI hj_iso : IsIso j.inv := Iso.isIso_inv j
    infer_instance
  exact ⟨asIso θ, by simpa using hθ⟩

private theorem ordinaryExceptionalAlpha_phi_chart_eq {Z : Scheme.{u}}
    (C D : Z.Modules) [hC : C.IsQuasicoherent] [hD : D.IsQuasicoherent]
    (eBidual : C ≅ D)
    (φ : C.projectiveBundle ≅ D.projectiveBundle)
    (hchart : ∀ U : Z.affineOpens,
      let fU : Γ(D, (U : Z.Opens)) →ₗ[Γ(Z, (U : Z.Opens))] Γ(C, (U : Z.Opens)) :=
        (eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom
      ∃ hq : Submodule.span Γ(Z, U) (Set.range fU) = ⊤,
        colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
          affineProjectiveBundle.map (RingHom.id Γ(Z, U)) fU hq ≫
            colimit.ι (projectiveBundleGluingData D).functor U) :
    φ.hom =
      @Scheme.Modules.projectiveBundleMap.{u} Z Z (𝟙 Z) D C hD hC
        ((Scheme.Modules.pullbackId Z).app D ≪≫ eBidual.symm).hom
        (IsIso.epi_of_iso ((Scheme.Modules.pullbackId Z).app D ≪≫ eBidual.symm).hom) := by
  classical
  let eDD : (Scheme.Modules.pullback (𝟙 Z)).obj D ≅ C :=
    (Scheme.Modules.pullbackId Z).app D ≪≫ eBidual.symm
  let P0 : C.projectiveBundle ⟶ D.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} Z Z (𝟙 Z) D C hD hC eDD.hom
      (IsIso.epi_of_iso eDD.hom)
  change φ.hom = P0
  haveI hEpiDD' : Epi (eDD.hom : (Scheme.Modules.pullback (𝟙 Z)).obj D ⟶ C) :=
    IsIso.epi_of_iso eDD.hom
  have hcov : ∀ U : Z.affineOpens,
      colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
      colimit.ι (projectiveBundleGluingData C).functor U ≫ P0 := by
    intro U
    let fU : Γ(D, (U : Z.Opens)) →ₗ[Γ(Z, (U : Z.Opens))]
        Γ(C, (U : Z.Opens)) :=
      (eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom
    obtain ⟨hq, hφU⟩ := hchart U
    obtain ⟨m, hm, hs, hchartU⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 Z) D C eDD.hom U U le_rfl
    have hσ : (Z.presheaf.map
        (homOfLE (le_rfl : (U : Z.Opens) ≤
          (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ
            (U : Z.Opens))).op).hom.comp
        (Scheme.Hom.app (𝟙 Z) (U : Z.Opens)).hom =
        RingHom.id Γ(Z, (U : Z.Opens)) := by
      have hpre : Z.presheaf.map
          (homOfLE (le_rfl : (U : Z.Opens) ≤
            (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ
              (U : Z.Opens))).op = 𝟙 _ := by
        have hmorph : (homOfLE (le_rfl : (U : Z.Opens) ≤
            (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ
              (U : Z.Opens))).op = 𝟙 _ := Subsingleton.elim _ _
        rw [hmorph]
        exact CategoryTheory.Functor.map_id _ _
      rw [hpre, Scheme.Hom.id_app, CommRingCat.hom_id]
      ext x
      rfl
    have hpoint : ∀ s : Γ(D, (U : Z.Opens)),
        m s = fU s := by
      intro s
      have hle : Scheme.Hom.pullbackSectionsLE (𝟙 Z) D
            (U : Z.Opens) (U : Z.Opens) le_rfl s =
          Scheme.Hom.pullbackSections (𝟙 Z) D
            (U : Z.Opens) s :=
        Scheme.Hom.pullbackSectionsLE_self (𝟙 Z) D
          (U : Z.Opens) s
      rw [hm s, hle]
      change (((Scheme.Modules.pullbackId Z).hom.app D ≫
          eBidual.inv).app (U : Z.Opens))
          (Scheme.Hom.pullbackSections (𝟙 Z) D
            (U : Z.Opens) s) = fU s
      have happ : Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackId Z).hom.app D ≫ eBidual.inv)
            (U : Z.Opens) =
          Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app D)
              (U : Z.Opens) ≫
            Scheme.Modules.Hom.app eBidual.inv (U : Z.Opens) :=
        Scheme.Modules.Hom.comp_app _ _
      rw [happ]
      have hcomp : (ConcreteCategory.hom
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId Z).hom.app D)
                (U : Z.Opens) ≫
              Scheme.Modules.Hom.app eBidual.inv (U : Z.Opens)))
            (Scheme.Hom.pullbackSections (𝟙 Z) D
              (U : Z.Opens) s) =
          (ConcreteCategory.hom
              (Scheme.Modules.Hom.app eBidual.inv (U : Z.Opens)))
            ((ConcreteCategory.hom
                (Scheme.Modules.Hom.app
                  ((Scheme.Modules.pullbackId Z).hom.app D)
                    (U : Z.Opens)))
              (Scheme.Hom.pullbackSections (𝟙 Z) D
                (U : Z.Opens) s)) :=
        ConcreteCategory.comp_apply _ _ _
      rw [hcomp, Scheme.Hom.pullbackSections_id]
      rfl
    have hq' : Submodule.span Γ(Z, (U : Z.Opens))
        (Set.range ((eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom)) = ⊤ := by
      have hfun : (⇑((eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom) :
          Γ(D, (U : Z.Opens)) → Γ(C, (U : Z.Opens))) = ⇑m := by
        funext s
        exact (hpoint s).symm
      rw [hfun]
      exact hs
    have hmap : ∀ (σ : Γ(Z, (U : Z.Opens)) →+*
          Γ(Z, (U : Z.Opens)))
        (hσ' : σ = RingHom.id Γ(Z, (U : Z.Opens)))
        (m' : Γ(D, (U : Z.Opens)) →ₛₗ[σ] Γ(C, (U : Z.Opens)))
        (hm' : ∀ s, m' s =
          ((eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom) s)
        (hs' : Submodule.span Γ(Z, (U : Z.Opens)) (Set.range m') = ⊤),
        affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m' hs' =
          affineProjectiveBundle.map (RingHom.id Γ(Z, (U : Z.Opens)))
            (((eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom)) hq' := by
      intro σ hσ' m' hm' hs'
      subst hσ'
      have hEq : m' = ((eBidual.inv.val.app (Opposite.op (U : Z.Opens))).hom) := by
        ext s
        exact hm' s
      subst hEq
      rfl
    rw [hφU, hchartU]
    congr 1
    exact (hmap _ hσ m hpoint hs).symm
  have hcover : ∀ U : Z.affineOpens,
      (projectiveBundleGluingData C).cover.f U ≫ φ.hom =
      (projectiveBundleGluingData C).cover.f U ≫ P0 := by
    intro U
    have hf : (projectiveBundleGluingData C).cover.f U =
        colimit.ι (projectiveBundleGluingData C).functor U :=
      Scheme.Cover.RelativeGluingData.cover_f (projectiveBundleGluingData C) U
    rw [hf]
    exact hcov U
  exact Scheme.Cover.hom_ext (projectiveBundleGluingData C).cover φ.hom P0 hcover

private theorem ordinaryExceptionalAlpha_phiF
    {X Z : Scheme.{u}} (i : Z ⟶ X)
    (E : Scheme.Modules X) [hE : E.IsQuasicoherent]
    (C D : Scheme.Modules Z) [hC : C.IsQuasicoherent] [hD : D.IsQuasicoherent]
    (ψ : (Scheme.Modules.pullback i).obj E ≅ C)
    (eBidual : C ≅ D)
    (δ : (Scheme.Modules.pullback i).obj E ≅ D)
    (eDD : (Scheme.Modules.pullback (𝟙 Z)).obj D ≅ C)
    (hδ : δ.hom = ψ.hom ≫ eBidual.hom)
    (heDD : eDD.hom = (Scheme.Modules.pullbackId Z).hom.app D ≫ eBidual.inv)
    (φ : C.projectiveBundle ≅ D.projectiveBundle)
    (hφeq : φ.hom =
      @Scheme.Modules.projectiveBundleMap.{u} Z Z (𝟙 Z) D C hD hC eDD.hom
        (IsIso.epi_of_iso eDD.hom)) :
    φ.hom ≫ @Scheme.Modules.projectiveBundleMap.{u} X Z i E D hE hD δ.hom
        (IsIso.epi_of_iso δ.hom) =
      @Scheme.Modules.projectiveBundleMap.{u} X Z i E C hE hC ψ.hom
        (IsIso.epi_of_iso ψ.hom) := by
  classical
  haveI : IsIso δ.hom := ⟨δ.inv, δ.hom_inv_id, δ.inv_hom_id⟩
  haveI : IsIso eDD.hom := ⟨eDD.inv, eDD.hom_inv_id, eDD.inv_hom_id⟩
  haveI : IsIso ψ.hom := ⟨ψ.inv, ψ.hom_inv_id, ψ.inv_hom_id⟩
  let F : D.projectiveBundle ⟶ E.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} X Z i E D hE hD δ.hom
      (IsIso.epi_of_iso δ.hom)
  let Fψ : C.projectiveBundle ⟶ E.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} X Z i E C hE hC ψ.hom
      (IsIso.epi_of_iso ψ.hom)
  let P0 : C.projectiveBundle ⟶ D.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} Z Z (𝟙 Z) D C hD hC eDD.hom
      (IsIso.epi_of_iso eDD.hom)
  change φ.hom ≫ F = Fψ
  let χ : (Scheme.Modules.pullback (𝟙 Z ≫ i)).obj E ⟶ C :=
    (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
      (Scheme.Modules.pullback (𝟙 Z)).map δ.hom ≫ eDD.hom
  have hχ : (Scheme.Modules.pullbackCongr (Category.id_comp i)).hom.app E ≫
      ψ.hom = χ := by
    have hnat_e : (Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom ≫
        (Scheme.Modules.pullbackId Z).hom.app D =
        (Scheme.Modules.pullbackId Z).hom.app C ≫ eBidual.hom :=
      (Scheme.Modules.pullbackId Z).hom.naturality eBidual.hom
    have hnat_ψ : (Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
        (Scheme.Modules.pullbackId Z).hom.app C =
        (Scheme.Modules.pullbackId Z).hom.app
            ((Scheme.Modules.pullback i).obj E) ≫ ψ.hom :=
      (Scheme.Modules.pullbackId Z).hom.naturality ψ.hom
    have hcancel : (Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom ≫
        (Scheme.Modules.pullbackId Z).hom.app D ≫ eBidual.inv =
        (Scheme.Modules.pullbackId Z).hom.app C := by
      calc (Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom ≫
            (Scheme.Modules.pullbackId Z).hom.app D ≫ eBidual.inv
          = ((Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom ≫
              (Scheme.Modules.pullbackId Z).hom.app D) ≫ eBidual.inv :=
              (Category.assoc _ _ _).symm
        _ = ((Scheme.Modules.pullbackId Z).hom.app C ≫ eBidual.hom) ≫
              eBidual.inv :=
              congrArg (fun m => m ≫ eBidual.inv) hnat_e
        _ = (Scheme.Modules.pullbackId Z).hom.app C ≫
              (eBidual.hom ≫ eBidual.inv) := Category.assoc _ _ _
        _ = (Scheme.Modules.pullbackId Z).hom.app C := by
              rw [eBidual.hom_inv_id]
              exact Category.comp_id _
    have hmap_comp :
        (Scheme.Modules.pullback (𝟙 Z)).map (ψ.hom ≫ eBidual.hom) =
        (Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
          (Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom :=
      (Scheme.Modules.pullback (𝟙 Z)).map_comp ψ.hom eBidual.hom
    set_option backward.isDefEq.respectTransparency false in
    have hcc : χ = (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app
        E ≫
        (Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
          (Scheme.Modules.pullbackId Z).hom.app C := by
      dsimp only [χ]
      rw [hδ]
      rw [heDD]
      rw [hmap_comp]
      calc (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
            ((Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
              (Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom) ≫
            (Scheme.Modules.pullbackId Z).hom.app D ≫ eBidual.inv
          = (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
              ((Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
                ((Scheme.Modules.pullback (𝟙 Z)).map eBidual.hom ≫
                  (Scheme.Modules.pullbackId Z).hom.app D ≫
                    eBidual.inv)) := by simp only [Category.assoc]
        _ = (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
              ((Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
                (Scheme.Modules.pullbackId Z).hom.app C) := by rw [hcancel]
    have hright :
        (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
          (Scheme.Modules.pullbackId Z).hom.app
            ((Scheme.Modules.pullback i).obj E) =
        eqToHom (by simp) :=
      Scheme.Modules.pseudofunctor_right_unitality_app i E
    have hcongr_eq :
        (Scheme.Modules.pullbackCongr (Category.id_comp i)).hom.app E =
        eqToHom (by simp) := by
      simp [Scheme.Modules.pullbackCongr]
    calc (Scheme.Modules.pullbackCongr (Category.id_comp i)).hom.app E ≫
          ψ.hom
        = eqToHom (by simp) ≫ ψ.hom := by rw [hcongr_eq]
      _ = ((Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
            (Scheme.Modules.pullbackId Z).hom.app
              ((Scheme.Modules.pullback i).obj E)) ≫ ψ.hom :=
            by rw [hright]
      _ = (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
            ((Scheme.Modules.pullbackId Z).hom.app
              ((Scheme.Modules.pullback i).obj E) ≫ ψ.hom) := by
            rw [Category.assoc]
      _ = (Scheme.Modules.pullbackComp (𝟙 Z) i).inv.app E ≫
            ((Scheme.Modules.pullback (𝟙 Z)).map ψ.hom ≫
              (Scheme.Modules.pullbackId Z).hom.app C) := by rw [← hnat_ψ]
      _ = χ := by rw [hcc]
  haveI : Epi χ := by
    rw [← hχ]
    haveI h1 : Epi ((Scheme.Modules.pullbackCongr
        (Category.id_comp i)).hom.app E) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom
        ((Scheme.Modules.pullbackCongr (Category.id_comp i)).app E))
    haveI h2 : Epi ψ.hom := IsIso.epi_of_iso ψ.hom
    infer_instance
  have hcomp := HodgeAtoms.projectiveBundleMap_comp_pullback_universe
    (g := (𝟙 Z : Z ⟶ Z)) (f := i)
    (E := E) (F := D) (H := C)
    (φ := δ.hom) (ψ := eDD.hom)
  have hbig : Fψ = Scheme.Modules.projectiveBundleMap
      ((𝟙 Z ≫ i)) E C χ :=
    HodgeAtoms.projectiveBundleMap_congr_pullback_universe
      (Category.id_comp i) (φ := ψ.hom) (ψ := χ) hχ
  calc φ.hom ≫ F = P0 ≫ F := congrArg (fun m => m ≫ F) hφeq
    _ = Scheme.Modules.projectiveBundleMap
          ((𝟙 Z ≫ i)) E C χ := hcomp
    _ = Fψ := hbig.symm


private theorem ordinaryExceptionalAlpha_final
    {X B Z Dsub PQDD : Scheme.{u}}
    (i : Z ⟶ X) (j : Dsub ⟶ B) (bπ : B ⟶ X) (πD : Dsub ⟶ Z)
    (t : Dsub ⟶ PQDD) (πDD : PQDD ⟶ Z)
    (E : Scheme.Modules X) (C : Scheme.Modules Z) (Dmod : Scheme.Modules Z)
    (K : Scheme.Modules B)
    (O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf PQDD)
    (Jinv : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
    (ψ : (Scheme.Modules.pullback i).obj E ≅ C)
    (eBidual : C ≅ Dmod)
    (δ : (Scheme.Modules.pullback i).obj E ≅ Dmod)
    (qI : (Scheme.Modules.pullback bπ).obj E ⟶ K)
    (hJ : Jinv.obj = K)
    (hδeq : ψ.hom ≫ eBidual.hom = δ.hom)
    (hsq : j ≫ bπ = πD ≫ i)
    (hφD : t ≫ πDD = πD)
    (qdeg : (Scheme.Modules.pullback πDD).obj Dmod ⟶ O1.obj)
    (q' : (Scheme.Modules.pullback πD).obj Dmod ⟶ (Scheme.Modules.pullback t).obj O1.obj)
    (hq' : q' = (Scheme.Modules.pullbackCongr hφD.symm).hom.app Dmod ≫
      (Scheme.Modules.pullbackComp t πDD).inv.app Dmod ≫
        (Scheme.Modules.pullback t).map qdeg)
    (θIso : (Scheme.Modules.pullback j).obj K ≅ (Scheme.Modules.pullback t).obj O1.obj)
    (hθeq :
      (Scheme.Modules.pullbackComp πD i).hom.app E ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
        (Scheme.Modules.pullback j).map qI ≫ θIso.hom =
      (Scheme.Modules.pullback πD).map δ.hom ≫ q') :
    ∃ α : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj Jinv ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback t).obj O1,
      ∃ (hsq' : j ≫ bπ = πD ≫ i) (hπ' : t ≫ πDD = πD),
        (Scheme.Modules.pullback πD).map ψ.inv ≫
          (Scheme.Modules.pullbackComp πD i).hom.app E ≫
          (Scheme.Modules.pullbackCongr hsq'.symm).hom.app E ≫
          (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
          (Scheme.Modules.pullback j).map qI ≫
          eqToHom ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj j
            Jinv).trans
            (congrArg (Scheme.Modules.pullback j).obj hJ)).symm ≫
          α.hom.hom ≫
          eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj t O1) =
        (Scheme.Modules.pullback πD).map eBidual.hom ≫
          (Scheme.Modules.pullbackCongr hπ'.symm).hom.app Dmod ≫
          (Scheme.Modules.pullbackComp t πDD).inv.app Dmod ≫
          (Scheme.Modules.pullback t).map qdeg := by
  let K' : Scheme.Modules Dsub := (Scheme.Modules.pullback t).obj O1.obj
  let hStart :
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
        Jinv).obj =
      (Scheme.Modules.pullback j).obj K :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj j
        Jinv).trans
      (congrArg (Scheme.Modules.pullback j).obj hJ)
  let hEnd :
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        t).obj O1).obj =
      K' :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj t O1
  let αMod :
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
        Jinv).obj ≅
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        t).obj O1).obj :=
    eqToIso hStart ≪≫ θIso ≪≫ eqToIso hEnd.symm
  let α : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
        Jinv ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        t).obj O1 :=
    ObjectProperty.isoMk
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Dsub) αMod
  have hαhom : α.hom.hom = αMod.hom := by
    simp only [α, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  refine ⟨α, hsq, hφD, ?_⟩
  apply (cancel_epi ((Scheme.Modules.pullback πD).map ψ.hom)).mp
  have hcancelψ :
      (Scheme.Modules.pullback πD).map ψ.hom ≫
        (Scheme.Modules.pullback πD).map ψ.inv = 𝟙 _ := by
    rw [← (Scheme.Modules.pullback πD).map_comp, ψ.hom_inv_id]
    exact (Scheme.Modules.pullback πD).map_id _
  have hLHS :
      (Scheme.Modules.pullback πD).map ψ.hom ≫
        ((Scheme.Modules.pullback πD).map ψ.inv ≫
          (Scheme.Modules.pullbackComp πD i).hom.app E ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E ≫
          (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
          (Scheme.Modules.pullback j).map qI ≫
          eqToHom ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj j
            Jinv).trans
            (congrArg (Scheme.Modules.pullback j).obj hJ)).symm ≫
          α.hom.hom ≫
          eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
            t O1)) =
      (Scheme.Modules.pullbackComp πD i).hom.app E ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
        (Scheme.Modules.pullback j).map qI ≫ θIso.hom := by
    rw [← Category.assoc, hcancelψ, Category.id_comp]
    rw [hαhom]
    dsimp only [αMod]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    simp only [eqToHom_trans]
    simp
  have hRHS :
      (Scheme.Modules.pullback πD).map ψ.hom ≫
        ((Scheme.Modules.pullback πD).map eBidual.hom ≫
          (Scheme.Modules.pullbackCongr hφD.symm).hom.app Dmod ≫
          (Scheme.Modules.pullbackComp t
            πDD).inv.app Dmod ≫
          (Scheme.Modules.pullback t).map qdeg) =
      (Scheme.Modules.pullback πD).map δ.hom ≫ q' := by
    rw [← Category.assoc, ← Functor.map_comp, hδeq, hq']
  calc (Scheme.Modules.pullback πD).map ψ.hom ≫
        ((Scheme.Modules.pullback πD).map ψ.inv ≫
          (Scheme.Modules.pullbackComp πD i).hom.app E ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E ≫
          (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
          (Scheme.Modules.pullback j).map qI ≫
          eqToHom ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj j
            Jinv).trans
            (congrArg (Scheme.Modules.pullback j).obj hJ)).symm ≫
          α.hom.hom ≫
          eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
            t O1)) =
        (Scheme.Modules.pullbackComp πD i).hom.app E ≫
          (Scheme.Modules.pullbackCongr hsq.symm).hom.app E ≫
          (Scheme.Modules.pullbackComp j bπ).inv.app E ≫
          (Scheme.Modules.pullback j).map qI ≫ θIso.hom := hLHS
    _ = (Scheme.Modules.pullback πD).map δ.hom ≫ q' := hθeq
    _ = (Scheme.Modules.pullback πD).map ψ.hom ≫
        ((Scheme.Modules.pullback πD).map eBidual.hom ≫
          (Scheme.Modules.pullbackCongr hφD.symm).hom.app Dmod ≫
          (Scheme.Modules.pullbackComp t πDD).inv.app Dmod ≫
          (Scheme.Modules.pullback t).map qdeg) := hRHS.symm

/-- The quotient from the pullback of an ideal sheaf to the inverse-image ideal sheaf,
compatible with the inclusions into the structure sheaves, is an epimorphism. -/
theorem HodgeAtoms.pullbackIdealQuotientEpi
    {X B : Scheme.{u}} (b : B ⟶ X) (I : X.IdealSheafData)
    (qI : (Scheme.Modules.pullback b).obj I.toModules ⟶ (I.comap b).sheaf)
    (hqI : qI ≫ (I.comap b).sheafι =
      (Scheme.Modules.pullback b).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom) :
    Epi qI := by
  have hcompat : (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι =
      (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
        I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
    calc (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι
        = (HodgeAtoms.sheafToModulesIso I).inv ≫
            ((HodgeAtoms.sheafToModulesIso I).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
                I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) :=
          congrArg ((HodgeAtoms.sheafToModulesIso I).inv ≫ ·)
            (HodgeAtoms.sheafToModulesIso_hom_idealIncl I).symm
      _ = ((HodgeAtoms.sheafToModulesIso I).inv ≫ (HodgeAtoms.sheafToModulesIso I).hom) ≫
            (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
              I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
          (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
          (congrArg (· ≫ _)
            (HodgeAtoms.sheafToModulesIso I).inv_hom_id).trans (Category.id_comp _)
  have hqeq : qI = (Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫
      I.pullbackSheafHom b := by
    refine (cancel_mono (I.comap b).sheafι).mp ?_
    calc qI ≫ (I.comap b).sheafι
        = (Scheme.Modules.pullback b).map
              (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
                I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) ≫
            (Scheme.Modules.pullbackObjUnitIso b).hom := hqI
      _ = ((Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫
              (Scheme.Modules.pullback b).map I.sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso b).hom :=
          congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso b).hom)
            ((congrArg (Scheme.Modules.pullback b).map hcompat).symm.trans
              ((Scheme.Modules.pullback b).map_comp _ _))
      _ = (Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            ((Scheme.Modules.pullback b).map I.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso b).hom) :=
          Category.assoc _ _ _
      _ = (Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            (I.pullbackSheafHom b ≫ (I.comap b).sheafι) :=
          congrArg ((Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫ ·)
            (I.pullbackSheafHom_sheafι b).symm
      _ = ((Scheme.Modules.pullback b).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            I.pullbackSheafHom b) ≫ (I.comap b).sheafι :=
          (Category.assoc _ _ _).symm
  rw [hqeq]
  exact epi_comp _ _

private theorem mapToInvertibleSheaf_kills_kernel_pullbackIdealQuotient
    {X B : Scheme.{u}} (b : B ⟶ X) (I : X.IdealSheafData)
    (hIqc : I.toModules.IsQuasicoherent)
    (hCart : (I.comap b).IsEffectiveCartier)
    (qI : (Scheme.Modules.pullback b).obj I.toModules ⟶ (I.comap b).sheaf)
    (hqI : qI ≫ (I.comap b).sheafι =
      (Scheme.Modules.pullback b).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom)
    (L : B.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B L]
    (f : (Scheme.Modules.pullback b).obj I.toModules ⟶ L) :
    kernel.ι qI ≫ f = 0 := by
  letI := hIqc
  haveI : Epi qI := HodgeAtoms.pullbackIdealQuotientEpi b I qI hqI
  have hstalk : ∀ (ξ : B)
      (x : ((Scheme.Modules.pullback b).obj I.toModules).presheaf.stalk ξ),
      qI.stalkₗ ξ x = 0 → f.stalkₗ ξ x = 0 := by
    intro ξ x hxker
    let OY : B.Modules := SheafOfModules.unit B.ringCatSheaf
    let lam : (Scheme.Modules.pullback b).obj I.toModules ⟶ OY :=
      (Scheme.Modules.pullback b).map
          ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom
    have hlam : lam = qI ≫ (I.comap b).sheafι := hqI.symm
    let c : OY.presheaf.stalk ξ ≅ AddCommGrpCat.of (B.presheaf.stalk ξ) :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion ξ).op ⋙ B.presheaf)).symm
    have hc (U : B.Opens) (hx : ξ ∈ U) (r : Γ(B, U)) :
        c.hom (OY.presheaf.germ U ξ hx r) = B.presheaf.germ U ξ hx r := by
      change (colimit.ι (((TopologicalSpace.OpenNhds.inclusion ξ).op ⋙ B.presheaf) ⋙
          forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          (Opposite.op ⟨U, hx⟩) ≫
          (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
            ((TopologicalSpace.OpenNhds.inclusion ξ).op ⋙ B.presheaf)).inv) r = _
      rw [ι_preservesColimitIso_inv]
      rfl
    let lamξ : ((Scheme.Modules.pullback b).obj I.toModules).presheaf.stalk ξ →
        B.presheaf.stalk ξ := fun m ↦ c.hom (lam.stalkₗ ξ m)
    have hsymmStalk : ∀ x y :
        ((Scheme.Modules.pullback b).obj I.toModules).presheaf.stalk ξ,
        lamξ x • y = lamξ y • x := by
      intro x y
      obtain ⟨Wx, hxWx, xs, rfl⟩ :=
        ((Scheme.Modules.pullback b).obj I.toModules).presheaf.exists_germ_eq x
      obtain ⟨Wy, hyWy, ys, rfl⟩ :=
        ((Scheme.Modules.pullback b).obj I.toModules).presheaf.exists_germ_eq y
      obtain ⟨Ux0, hUxAff, hbUx, -⟩ :=
        exists_isAffineOpen_mem_and_subset (X := X)
          (TopologicalSpace.Opens.mem_top (b ξ))
      have hxW0 : ξ ∈ Wx ⊓ Wy ⊓ b ⁻¹ᵁ Ux0 := ⟨⟨hxWx, hyWy⟩, hbUx⟩
      obtain ⟨V0, hVaff, hξV, hVsub⟩ :=
        exists_isAffineOpen_mem_and_subset (X := B) hxW0
      let V : B.affineOpens := ⟨V0, hVaff⟩
      let U : X.affineOpens := ⟨Ux0, hUxAff⟩
      have hVWx : V.val ≤ Wx := fun z hz ↦ ((hVsub hz).1).1
      have hVWy : V.val ≤ Wy := fun z hz ↦ ((hVsub hz).1).2
      have hVU : V.val ≤ b ⁻¹ᵁ U.val := fun z hz ↦ (hVsub hz).2
      set xv := ((Scheme.Modules.pullback b).obj I.toModules).presheaf.map
        (homOfLE hVWx).op xs with hxv
      set yv := ((Scheme.Modules.pullback b).obj I.toModules).presheaf.map
        (homOfLE hVWy).op ys with hyv
      have hgxv : ((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
            V.val ξ hξV xv =
          ((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ Wx ξ hxWx xs :=
        TopCat.Presheaf.germ_res_apply _ (homOfLE hVWx) ξ hξV xs
      have hgyv : ((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
            V.val ξ hξV yv =
          ((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ Wy ξ hyWy ys :=
        TopCat.Presheaf.germ_res_apply _ (homOfLE hVWy) ξ hξV ys
      have hkey : ∀ a b' : Γ(((Scheme.Modules.pullback b).obj I.toModules), V.val),
          lamξ (((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
              V.val ξ hξV a) •
            (((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
              V.val ξ hξV b') =
          ((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
            V.val ξ hξV ((show Γ(B, V.val) from lam.app V.val a) • b') := by
        intro a b'
        have e1 : lamξ (((Scheme.Modules.pullback b).obj I.toModules).presheaf.germ
              V.val ξ hξV a) =
            B.presheaf.germ V.val ξ hξV (show Γ(B, V.val) from lam.app V.val a) := by
          show c.hom (lam.stalkₗ ξ _) = _
          rw [Scheme.Modules.Hom.stalkₗ_germ]
          exact hc V.val hξV _
        have e2 := AlgebraicGeometry.Scheme.Modules.germ_smul
          ((Scheme.Modules.pullback b).obj I.toModules) ξ V.val hξV
          (show Γ(B, V.val) from lam.app V.val a) b'
        rw [e1, ← e2]
      have hsymm := pulledIdealInclusion_smul_comm b I hIqc U V hVU xv yv
      rw [← hgxv, ← hgyv, hkey xv yv, hkey yv xv]
      exact congrArg _ hsymm
    obtain ⟨Uξ, -, hxUξ, a0, ha0, hUξspan⟩ :=
      hCart.exists_eq_span_singleton_le (⊤ : B.Opens)
        (TopologicalSpace.Opens.mem_top ξ)
    have haReg : IsSMulRegular (B.presheaf.stalk ξ)
        (B.presheaf.germ Uξ.val ξ hxUξ a0) := by
      let _ := TopCat.Presheaf.algebra_section_stalk B.presheaf ⟨ξ, hxUξ⟩
      haveI := Uξ.property.isLocalization_stalk ⟨ξ, hxUξ⟩
      haveI := IsLocalization.flat (B.presheaf.stalk ξ)
        (Uξ.property.primeIdealOf ⟨ξ, hxUξ⟩).asIdeal.primeCompl
      have hg : algebraMap Γ(B, Uξ.val) (B.presheaf.stalk ξ) a0 =
          B.presheaf.germ Uξ.val ξ hxUξ a0 :=
        congrFun (congrArg DFunLike.coe
          (B.presheaf.stalk_open_algebraMap ⟨ξ, hxUξ⟩)) a0
      rw [← hg]
      exact ha0.of_flat
    have ha0mem : a0 ∈ (I.comap b).sections Uξ.val := by
      rw [(I.comap b).sections_eq_ideal Uξ, hUξspan]
      exact Ideal.mem_span_singleton_self a0
    have hw : c.hom ((I.comap b).sheafι.stalkₗ ξ
          ((I.comap b).sheaf.presheaf.germ Uξ.val ξ hxUξ
            ((I.comap b).sectionMk a0 ha0mem))) =
        B.presheaf.germ Uξ.val ξ hxUξ a0 := by
      have e1 : (I.comap b).sheafι.stalkₗ ξ
            ((I.comap b).sheaf.presheaf.germ Uξ.val ξ hxUξ
              ((I.comap b).sectionMk a0 ha0mem)) =
          OY.presheaf.germ Uξ.val ξ hxUξ a0 := by
        have e := Scheme.Modules.Hom.stalkₗ_germ (I.comap b).sheafι Uξ.val ξ hxUξ
          ((I.comap b).sectionMk a0 ha0mem)
        rw [Scheme.IdealSheafData.sheafι_app_sectionMk] at e
        exact e
      exact (congrArg (ConcreteCategory.hom c.hom) e1).trans (hc Uξ.val hxUξ a0)
    obtain ⟨y, hy⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi qI ξ
      ((I.comap b).sheaf.presheaf.germ Uξ.val ξ hxUξ
        ((I.comap b).sectionMk a0 ha0mem))
    have hlam_stalk : ∀ z :
        ((Scheme.Modules.pullback b).obj I.toModules).presheaf.stalk ξ,
        lam.stalkₗ ξ z = (I.comap b).sheafι.stalkₗ ξ (qI.stalkₗ ξ z) := by
      intro z
      rw [hlam, Scheme.Modules.Hom.stalkₗ_comp]
      rfl
    have hlamy : lamξ y = B.presheaf.germ Uξ.val ξ hxUξ a0 := by
      show c.hom (lam.stalkₗ ξ y) = _
      rw [hlam_stalk y, hy]
      exact hw
    have hlamx : lamξ x = 0 := by
      show c.hom (lam.stalkₗ ξ x) = 0
      rw [hlam_stalk x, hxker]
      simp
    have hax : (B.presheaf.germ Uξ.val ξ hxUξ a0) • x = 0 := by
      have h := hsymmStalk x y
      rw [hlamx, hlamy, zero_smul] at h
      exact h.symm
    have haf : (B.presheaf.germ Uξ.val ξ hxUξ a0) • (f.stalkₗ ξ x) = 0 := by
      rw [← (f.stalkₗ ξ).map_smul _ x, hax]
      simp
    obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L ξ
    have hkey : (B.presheaf.germ Uξ.val ξ hxUξ a0) *
        (e.symm (f.stalkₗ ξ x)) = 0 := by
      have h1 : e ((B.presheaf.germ Uξ.val ξ hxUξ a0) •
          (e.symm (f.stalkₗ ξ x))) = 0 := by
        rw [map_smul, LinearEquiv.apply_symm_apply]
        exact haf
      have h2 : (B.presheaf.germ Uξ.val ξ hxUξ a0) •
          (e.symm (f.stalkₗ ξ x)) = 0 := by
        have h3 := congrArg (fun t ↦ e.symm t) h1
        simpa using h3
      rwa [smul_eq_mul] at h2
    have hr : e.symm (f.stalkₗ ξ x) = 0 := by
      have h3 : (B.presheaf.germ Uξ.val ξ hxUξ a0) *
            (e.symm (f.stalkₗ ξ x)) =
          (B.presheaf.germ Uξ.val ξ hxUξ a0) * 0 := by
        rw [hkey, mul_zero]
      exact haReg.isLeftRegular h3
    have hz : f.stalkₗ ξ x = e (e.symm (f.stalkₗ ξ x)) :=
      (LinearEquiv.apply_symm_apply e _).symm
    rw [hz, hr]
    simp
  ext U s
  simp only [Scheme.Modules.Hom.zero_app]
  apply TopCat.Presheaf.section_ext (F := ⟨L.presheaf, L.isSheaf⟩) U
  intro ξ hxU
  have hg : L.presheaf.germ U ξ hxU ((kernel.ι qI ≫ f).app U s) =
      (kernel.ι qI ≫ f).stalkₗ ξ ((kernel qI).presheaf.germ U ξ hxU s) :=
    (Scheme.Modules.Hom.stalkₗ_germ _ U ξ hxU s).symm
  rw [hg]
  have ht : qI.stalkₗ ξ ((kernel.ι qI).stalkₗ ξ
      ((kernel qI).presheaf.germ U ξ hxU s)) = 0 := by
    have hcomp : (kernel.ι qI ≫ qI).stalkₗ ξ
        ((kernel qI).presheaf.germ U ξ hxU s) = 0 := by
      rw [kernel.condition]
      simp [Scheme.Modules.Hom.stalkₗ_zero]
    rw [Scheme.Modules.Hom.stalkₗ_comp] at hcomp
    exact hcomp
  have hf0 := hstalk ξ ((kernel.ι qI).stalkₗ ξ
    ((kernel qI).presheaf.germ U ξ hxU s)) ht
  rw [Scheme.Modules.Hom.stalkₗ_comp]
  simpa using hf0

private theorem existsPullbackIdealQuotientIsoOfEpi
    {X B : Scheme.{u}} (b : B ⟶ X) (I : X.IdealSheafData)
    (hIqc : I.toModules.IsQuasicoherent)
    (hCart : (I.comap b).IsEffectiveCartier)
    (qI : (Scheme.Modules.pullback b).obj I.toModules ⟶ (I.comap b).sheaf)
    (hqI : qI ≫ (I.comap b).sheafι =
      (Scheme.Modules.pullback b).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom)
    (L : B.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B L]
    (f : (Scheme.Modules.pullback b).obj I.toModules ⟶ L) [Epi f] :
    ∃ β : (I.comap b).sheaf ≅ L, qI ≫ β.hom = f := by
  haveI : Epi qI := HodgeAtoms.pullbackIdealQuotientEpi b I qI hqI
  have hk : kernel.ι qI ≫ f = 0 :=
    mapToInvertibleSheaf_kills_kernel_pullbackIdealQuotient b I hIqc hCart qI hqI L f
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B (I.comap b).sheaf :=
    hCart.isInvertible_sheaf
  let g : (I.comap b).sheaf ⟶ L := Abelian.epiDesc qI f hk
  have hg : qI ≫ g = f := Abelian.comp_epiDesc qI f hk
  haveI : Epi g := epi_of_epi_fac hg
  haveI : IsIso g := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible g
  exact ⟨asIso g, hg⟩

private theorem ordinaryExceptionalAlpha_BDescent
    {X : Scheme.{u}} (I : X.IdealSheafData)
    [hIqc : I.toModules.IsQuasicoherent]
    (hCart : (I.comap I.blowUpπ).IsEffectiveCartier)
    (qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
      (I.comap I.blowUpπ).sheaf)
    (hqI : qI ≫ (I.comap I.blowUpπ).sheafι =
      (Scheme.Modules.pullback I.blowUpπ).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) :
    ∃ β : (I.comap I.blowUpπ).sheaf ≅
        (Scheme.Modules.pullback I.blowUpToProjectiveBundle).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 ⟨I.toModules, hIqc⟩).obj,
      qI = (Scheme.Modules.pullbackCongr I.blowUpToProjectiveBundle_π.symm).hom.app
            I.toModules ≫
          (Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
            I.toModules.projectiveBundleπ).inv.app I.toModules ≫
            (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
              (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
                ⟨I.toModules, hIqc⟩) ≫ β.inv := by
  classical
  have hLh : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.blowUp
      ((Scheme.Modules.pullback I.blowUpToProjectiveBundle).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨I.toModules, hIqc⟩).obj) :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback _ _
      I.blowUpToProjectiveBundle _
      (HodgeAtoms.Stack.schemeTautologicalO1 ⟨I.toModules, hIqc⟩).property
  have hqIdeg_epi : Epi
      (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
        ⟨I.toModules, hIqc⟩) :=
    HodgeAtoms.Stack.schemeTautologicalQuotient_epi ⟨I.toModules, hIqc⟩
  have h1epi : Epi ((Scheme.Modules.pullbackCongr
      I.blowUpToProjectiveBundle_π.symm).hom.app I.toModules) :=
    inferInstance
  have h2epi : Epi ((Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
      I.toModules.projectiveBundleπ).inv.app I.toModules) :=
    inferInstance
  have h3epi : Epi ((Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
      (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
        ⟨I.toModules, hIqc⟩)) :=
    @HodgeAtoms.Stack.schemeModulesPullback_map_epi _ _
      I.blowUpToProjectiveBundle _ _
      (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
        ⟨I.toModules, hIqc⟩) hqIdeg_epi
  have epi3 : ∀ {A B D E : I.blowUp.Modules} (f : A ⟶ B) (g : B ⟶ D)
      (h : D ⟶ E), Epi f → Epi g → Epi h → Epi (f ≫ g ≫ h) := by
    intro A B D E f g h hf hg hh
    exact epi_comp' hf (epi_comp' hg hh)
  have hfepi : Epi ((Scheme.Modules.pullbackCongr
        I.blowUpToProjectiveBundle_π.symm).hom.app I.toModules ≫
      (Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
        I.toModules.projectiveBundleπ).inv.app I.toModules ≫
        (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
          (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
            ⟨I.toModules, hIqc⟩)) :=
    epi3 _ _ _ h1epi h2epi h3epi
  obtain ⟨β, hβ⟩ :=
    @existsPullbackIdealQuotientIsoOfEpi _ _ I.blowUpπ I hIqc hCart qI hqI
      ((Scheme.Modules.pullback I.blowUpToProjectiveBundle).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨I.toModules, hIqc⟩).obj) hLh
      ((Scheme.Modules.pullbackCongr I.blowUpToProjectiveBundle_π.symm).hom.app
          I.toModules ≫
        (Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
          I.toModules.projectiveBundleπ).inv.app I.toModules ≫
          (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
            (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
              ⟨I.toModules, hIqc⟩)) hfepi
  refine ⟨β, ?_⟩
  calc qI = qI ≫ 𝟙 (I.comap I.blowUpπ).sheaf := (Category.comp_id _).symm
    _ = qI ≫ (β.hom ≫ β.inv) :=
        congrArg (CategoryStruct.comp qI) β.hom_inv_id.symm
    _ = (qI ≫ β.hom) ≫ β.inv := (Category.assoc _ _ _).symm
    _ = ((Scheme.Modules.pullbackCongr I.blowUpToProjectiveBundle_π.symm).hom.app
          I.toModules ≫
        (Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
          I.toModules.projectiveBundleπ).inv.app I.toModules ≫
          (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
            (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
              ⟨I.toModules, hIqc⟩)) ≫ β.inv :=
        congrArg (· ≫ β.inv) hβ
    _ = (Scheme.Modules.pullbackCongr I.blowUpToProjectiveBundle_π.symm).hom.app
          I.toModules ≫
        ((Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
            I.toModules.projectiveBundleπ).inv.app I.toModules ≫
          (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
            (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
              ⟨I.toModules, hIqc⟩) ≫ β.inv) :=
        Category.assoc _ _ _
    _ = (Scheme.Modules.pullbackCongr I.blowUpToProjectiveBundle_π.symm).hom.app
          I.toModules ≫
        (Scheme.Modules.pullbackComp I.blowUpToProjectiveBundle
          I.toModules.projectiveBundleπ).inv.app I.toModules ≫
          (Scheme.Modules.pullback I.blowUpToProjectiveBundle).map
            (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient
              ⟨I.toModules, hIqc⟩) ≫ β.inv :=
        congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)

/-- On the blowup of `X` along a quasi-coherent ideal sheaf `I` whose inverse-image ideal is
effective Cartier, the inverse-image ideal sheaf is isomorphic to the pullback of the
tautological `𝒪(1)` of the projective bundle `ℙ(I)` along the canonical map from the blowup. -/
theorem HodgeAtoms.blowUpExceptionalIdealIsoTautologicalO1
    {X : Scheme.{u}} (I : X.IdealSheafData)
    [hIqc : I.toModules.IsQuasicoherent]
    (hCart : (I.comap I.blowUpπ).IsEffectiveCartier) :
    Nonempty ((I.comap I.blowUpπ).sheaf ≅
        (Scheme.Modules.pullback I.blowUpToProjectiveBundle).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 ⟨I.toModules, hIqc⟩).obj) := by
  have hinv : (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι =
      (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
        I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
    calc (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι
        = (HodgeAtoms.sheafToModulesIso I).inv ≫
            ((HodgeAtoms.sheafToModulesIso I).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
                I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) :=
          congrArg ((HodgeAtoms.sheafToModulesIso I).inv ≫ ·)
            (HodgeAtoms.sheafToModulesIso_hom_idealIncl I).symm
      _ = ((HodgeAtoms.sheafToModulesIso I).inv ≫ (HodgeAtoms.sheafToModulesIso I).hom) ≫
            (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
              I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
          (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) :=
          (congrArg (· ≫ _)
            (HodgeAtoms.sheafToModulesIso I).inv_hom_id).trans (Category.id_comp _)
  let qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
      (I.comap I.blowUpπ).sheaf :=
    (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
      I.pullbackSheafHom I.blowUpπ
  have hqI : qI ≫ (I.comap I.blowUpπ).sheafι =
      (Scheme.Modules.pullback I.blowUpπ).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
    calc qI ≫ (I.comap I.blowUpπ).sheafι
        = (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            (I.pullbackSheafHom I.blowUpπ ≫ (I.comap I.blowUpπ).sheafι) :=
          Category.assoc _ _ _
      _ = (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            ((Scheme.Modules.pullback I.blowUpπ).map I.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) :=
          congrArg ((Scheme.Modules.pullback I.blowUpπ).map
            (HodgeAtoms.sheafToModulesIso I).inv ≫ ·)
            (Scheme.IdealSheafData.pullbackSheafHom_sheafι I I.blowUpπ)
      _ = ((Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
            (Scheme.Modules.pullback I.blowUpπ).map I.sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
          (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullback I.blowUpπ).map
            ((HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
          congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom)
            ((Scheme.Modules.pullback I.blowUpπ).map_comp _ _).symm
      _ = (Scheme.Modules.pullback I.blowUpπ).map
            (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
              I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
          congrArg (fun f => (Scheme.Modules.pullback I.blowUpπ).map f ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) hinv
  obtain ⟨β, -⟩ := ordinaryExceptionalAlpha_BDescent I hCart qI hqI
  exact ⟨β⟩

private theorem ordinaryExceptionalLineComparisonAlpha
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    let Eideal := I.comap I.blowUpπ
    let j : I.exceptionalDivisor.subscheme ⟶ I.blowUp :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι
    let πD : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let C : Scheme.Modules _ := (Scheme.Hom.conormal I.subschemeι).obj
    let idealIncl : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    ∀ hCart : Eideal.IsEffectiveCartier,
      let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hCart.toInvertibleSheaf
      j = I.exceptionalDivisor.subschemeι →
      I.exceptionalDivisor = Eideal →
      ∀ hIqc : I.toModules.IsQuasicoherent,
        letI := hIqc
        ∀ hC : C.IsQuasicoherent,
          letI := hC
          ∀ eK : kernel ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
              (SheafOfModules.unit X.ringCatSheaf)) ≅ I.toModules,
            eK.hom ≫ idealIncl =
              kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
                (SheafOfModules.unit X.ringCatSheaf)) →
            let ψ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅ C :=
              ((Scheme.Modules.pullback I.subschemeι).mapIso eK).symm ≪≫
                (HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι).symm
            ∀ e : I.exceptionalDivisor.subscheme ≅ C.projectiveBundle,
              e.hom ≫ C.projectiveBundleπ = πD →
              e.hom ≫
                @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules C hIqc hC
                  ψ.hom (IsIso.epi_of_iso ψ.hom) =
                j ≫ I.blowUpToProjectiveBundle →
              ∀ _hCflf : Scheme.Modules.isFiniteLocallyFree I.subscheme C,
                ∀ eBidual : C ≅ SheafOfModules.dual.{u}
                    (SheafOfModules.dual.{u} C),
                  eBidual.hom = TauCeti.doubleDualMap C →
                  (let N : I.subscheme.Modules := SheafOfModules.dual.{u} C
                   ∀ hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N,
                     let E_N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme :=
                       ⟨N, hN⟩
                     let O1 := HodgeAtoms.Stack.schemeTautologicalO1
                       (HodgeAtoms.Stack.dualQuasicoherent E_N)
                     let DD : I.subscheme.Modules := SheafOfModules.dual.{u} N
                     ∀ hDD : DD.IsQuasicoherent,
                       letI := hDD
                       ∀ φ : C.projectiveBundle ≅ DD.projectiveBundle,
                         φ.hom ≫ DD.projectiveBundleπ = C.projectiveBundleπ →
                         (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD →
                         (∀ U : I.subscheme.affineOpens,
                           let fU : Γ(DD, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(C, U.1) :=
                             (eBidual.inv.val.app (Opposite.op U.1)).hom
                           ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range fU) = ⊤,
                             colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
                               affineProjectiveBundle.map
                                 (RingHom.id Γ(I.subscheme, U)) fU hq ≫
                                 colimit.ι (projectiveBundleGluingData DD).functor U) →
                         ∀ qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
                             Eideal.sheaf,
                           qI ≫ Eideal.sheafι =
                             (Scheme.Modules.pullback I.blowUpπ).map idealIncl ≫
                               (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom →
                           ∃ α : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
                                 hCart.toInvertibleSheaf ≅
                               (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                 (e.hom ≫ φ.hom)).obj O1,
                             ∃ (hsq : j ≫ I.blowUpπ = πD ≫ I.subschemeι)
                               (hπ : (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD),
                               (Scheme.Modules.pullback πD).map ψ.inv ≫
                                 (Scheme.Modules.pullbackComp πD I.subschemeι).hom.app I.toModules ≫
                                 (Scheme.Modules.pullbackCongr hsq.symm).hom.app I.toModules ≫
                                 (Scheme.Modules.pullbackComp j I.blowUpπ).inv.app I.toModules ≫
                                 (Scheme.Modules.pullback j).map qI ≫
                                 eqToHom
                                   ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                     j hCart.toInvertibleSheaf).trans
                                     (congrArg (Scheme.Modules.pullback j).obj
                                       hCart.toInvertibleSheaf_obj)).symm ≫
                                 α.hom.hom ≫
                                 eqToHom
                                   (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                     (e.hom ≫ φ.hom) O1) =
                               (Scheme.Modules.pullback πD).map eBidual.hom ≫
                                 (Scheme.Modules.pullbackCongr hπ.symm).hom.app DD ≫
                                 (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
                                   DD.projectiveBundleπ).inv.app DD ≫
                                 (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map
                                 (HodgeAtoms.Stack.schemeDegreeOneQuotient E_N)) := by
  intros Eideal j πD C idealIncl hCart OD hj hE hIqc hC eK heK ψ e heπ heMap
    hCflf eBidual heBidual N hN E_N O1 DD hDD φ hφBase hφD hchart qI hqI
  classical
  letI := hIqc
  letI := hC
  letI := hDD
  let QI : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X := ⟨I.toModules, hIqc⟩
  let QDD : TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme :=
    HodgeAtoms.Stack.dualQuasicoherent E_N
  let OI : TauCeti.AlgebraicGeometry.InvertibleSheaf I.toModules.projectiveBundle :=
    HodgeAtoms.Stack.schemeTautologicalO1 QI
  let πDDq : Scheme.Modules.projectiveBundle QDD.obj ⟶ I.subscheme :=
    Scheme.Modules.projectiveBundleπ QDD.obj
  let δ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅ QDD.obj :=
    ψ ≪≫ eBidual
  let eDD : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj DD ≅ C :=
    (Scheme.Modules.pullbackId I.subscheme).app DD ≪≫ eBidual.symm
  let F : Scheme.Modules.projectiveBundle QDD.obj ⟶ I.toModules.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} X I.subscheme I.subschemeι
      I.toModules QDD.obj hIqc QDD.property δ.hom
      (@IsIso.epi_of_iso _ _ _ _ δ.hom (Iso.isIso_hom δ))
  let Fψ : C.projectiveBundle ⟶ I.toModules.projectiveBundle :=
    @Scheme.Modules.projectiveBundleMap.{u} X I.subscheme I.subschemeι
      I.toModules C hIqc hC ψ.hom (IsIso.epi_of_iso ψ.hom)
  have hfI : IsIso δ.hom := ⟨δ.inv, δ.hom_inv_id, δ.inv_hom_id⟩
  have hφeq : φ.hom =
      @Scheme.Modules.projectiveBundleMap.{u} I.subscheme I.subscheme (𝟙 I.subscheme)
        DD C hDD hC eDD.hom (IsIso.epi_of_iso eDD.hom) :=
    ordinaryExceptionalAlpha_phi_chart_eq C DD eBidual φ hchart
  have hφF : φ.hom ≫ F = Fψ :=
    ordinaryExceptionalAlpha_phiF (i := I.subschemeι) (E := I.toModules)
      (C := C) (D := DD) ψ eBidual δ eDD
      (by rfl : δ.hom = ψ.hom ≫ eBidual.hom)
      (by rfl : eDD.hom =
        (Scheme.Modules.pullbackId I.subscheme).hom.app DD ≫ eBidual.inv)
      φ hφeq
  have hsq : j ≫ I.blowUpπ = πD ≫ I.subschemeι := by
    change ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι) ≫
        I.blowUpπ =
      ((I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι) ≫
        I.subschemeι
    rw [Category.assoc, Category.assoc, pullback.condition]
  have htF : (e.hom ≫ φ.hom) ≫ F = j ≫ I.blowUpToProjectiveBundle := by
    calc (e.hom ≫ φ.hom) ≫ F = e.hom ≫ (φ.hom ≫ F) := Category.assoc _ _ _
      _ = e.hom ≫ Fψ := by rw [hφF]
      _ = j ≫ I.blowUpToProjectiveBundle := heMap
  obtain ⟨β, hβ⟩ := ordinaryExceptionalAlpha_BDescent I hCart qI hqI
  obtain ⟨κ, hκ, -⟩ :=
    HodgeAtoms.Stack.schemeTautologicalO1_quasicoherentBaseChange_exists
      I.subschemeι QI QDD δ
  have hkF : F ≫ I.toModules.projectiveBundleπ =
      πDDq ≫ I.subschemeι :=
    (HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback I.subschemeι
      I.toModules QDD.obj δ).w
  have hφDq : (e.hom ≫ φ.hom) ≫ πDDq = πD := hφD
  let v : (Scheme.Modules.pullback πDDq).obj QDD.obj ⟶
      O1.obj :=
    HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient QDD
  let qdeg : (Scheme.Modules.pullback πDDq).obj QDD.obj ⟶
      O1.obj :=
    HodgeAtoms.Stack.schemeDegreeOneQuotient E_N
  obtain ⟨c, hc⟩ :=
    HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient_correction E_N
  have hvc : v ≫ c.hom = qdeg := hc
  let psiT : (Scheme.Modules.pullback F).obj OI.obj ⟶ O1.obj :=
    eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj F OI).symm ≫
      κ.hom.hom
  have hψ : (Scheme.Modules.pullbackComp πDDq
        I.subschemeι).hom.app I.toModules ≫
      (Scheme.Modules.pullbackCongr hkF.symm).hom.app I.toModules ≫
      (Scheme.Modules.pullbackComp F I.toModules.projectiveBundleπ).inv.app
        I.toModules ≫
      (Scheme.Modules.pullback F).map
        (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient QI) ≫ psiT =
      (Scheme.Modules.pullback πDDq).map δ.hom ≫ v := hκ
  have hψiso : IsIso psiT := by
    haveI : IsIso κ.hom.hom := (ObjectProperty.ι _).map_isIso κ.hom
    show IsIso (eqToHom
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj F OI).symm ≫
        κ.hom.hom)
    infer_instance
  let K' : Scheme.Modules I.exceptionalDivisor.subscheme :=
    (Scheme.Modules.pullback (e.hom ≫ φ.hom)).obj O1.obj
  let jtr : K' ≅ (Scheme.Modules.pullback (e.hom ≫ φ.hom)).obj O1.obj :=
    ((Scheme.Modules.pullback (e.hom ≫ φ.hom)).mapIso c).symm
  have hjinv : jtr.inv =
      (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map c.hom := rfl
  let qtr : (Scheme.Modules.pullback πD).obj QDD.obj ⟶ K' :=
    (Scheme.Modules.pullbackCongr hφDq.symm).hom.app QDD.obj ≫
      (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
        πDDq).inv.app QDD.obj ≫
      (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map qdeg
  have hj : qtr =
      (Scheme.Modules.pullbackCongr hφDq.symm).hom.app QDD.obj ≫
        (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
          πDDq).inv.app QDD.obj ≫
        (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map v ≫ jtr.inv := by
    have htail : (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map qdeg =
        (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map v ≫
          (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map c.hom :=
      (congrArg (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map hvc.symm).trans
        ((Scheme.Modules.pullback (e.hom ≫ φ.hom)).map_comp v c.hom)
    exact congrArg
      (fun m => (Scheme.Modules.pullbackCongr hφDq.symm).hom.app QDD.obj ≫
        (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom) πDDq).inv.app QDD.obj ≫ m)
      htail
  obtain ⟨θIso, hθeq⟩ := ordinaryExceptionalAlpha_transport
    (f := j) (k := F) (g := I.subschemeι)
    (a := I.blowUpToProjectiveBundle) (b := e.hom ≫ φ.hom)
    (r := I.toModules.projectiveBundleπ) (s := πDDq)
    (p := I.blowUpπ) (t := πD)
    I.blowUpToProjectiveBundle_π hφDq htF.symm hkF hsq
    (M := I.toModules) (N := QDD.obj) (e := δ.hom)
    (L := OI.obj) (L' := O1.obj) (K := Eideal.sheaf) (K' := K')
    (u := HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient QI) (v := v)
    (q := qI) (q' := qtr) (i := β) (j := jtr)
    hβ hj (ψ := psiT) hψ hψiso
  exact ordinaryExceptionalAlpha_final
    (X := X) (B := I.blowUp) (Z := I.subscheme)
    (Dsub := I.exceptionalDivisor.subscheme) (PQDD := Scheme.Modules.projectiveBundle QDD.obj)
    I.subschemeι j I.blowUpπ πD (e.hom ≫ φ.hom) πDDq
    I.toModules C QDD.obj Eideal.sheaf O1 hCart.toInvertibleSheaf
    ψ eBidual δ qI hCart.toInvertibleSheaf_obj
    (by rfl : ψ.hom ≫ eBidual.hom = δ.hom)
    hsq hφDq qdeg qtr rfl θIso hθeq

private theorem ordinaryExceptionalLineComparisonDual
    {S B P : Scheme.{u}} (j : B ⟶ S) (f : B ⟶ P)
    (L : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S)
    (M : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf P)
    (α : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj L ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj M) :
    ∃ β : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj L.dual ≅
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj M.dual,
      β.hom ≫ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso f M).hom =
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso j L).hom ≫
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.map
            α.inv.op := by
  let eDual : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj L).dual ≅
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj M).dual :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.mapIso α.symm.op
  refine ⟨TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso j L ≪≫
    eDual ≪≫ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso f M).symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The exceptional ideal quotient determines the tautological line comparison. -/
@[blueprint "ordinary_exceptional_line_comparison"]
theorem HodgeAtoms.ordinary_exceptional_line_comparison
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    let Eideal := I.comap I.blowUpπ
    let j : I.exceptionalDivisor.subscheme ⟶ I.blowUp :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι
    let πD : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let C : Scheme.Modules _ := (Scheme.Hom.conormal I.subschemeι).obj
    let idealIncl : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    ∀ hCart : Eideal.IsEffectiveCartier,
      let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hCart.toInvertibleSheaf
      j = I.exceptionalDivisor.subschemeι →
      I.exceptionalDivisor = Eideal →
      ∀ hIqc : I.toModules.IsQuasicoherent,
        letI := hIqc
        ∀ hC : C.IsQuasicoherent,
          letI := hC
          ∀ eK : kernel ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
              (SheafOfModules.unit X.ringCatSheaf)) ≅ I.toModules,
            eK.hom ≫ idealIncl =
              kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
                (SheafOfModules.unit X.ringCatSheaf)) →
            let ψ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅ C :=
              ((Scheme.Modules.pullback I.subschemeι).mapIso eK).symm ≪≫
                (HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι).symm
            ∀ e : I.exceptionalDivisor.subscheme ≅ C.projectiveBundle,
              e.hom ≫ C.projectiveBundleπ = πD →
              e.hom ≫
                @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules C hIqc hC
                  ψ.hom (IsIso.epi_of_iso ψ.hom) =
                j ≫ I.blowUpToProjectiveBundle →
              ∀ _hCflf : Scheme.Modules.isFiniteLocallyFree I.subscheme C,
                ∀ eBidual : C ≅ SheafOfModules.dual.{u}
                    (SheafOfModules.dual.{u} C),
                  eBidual.hom = TauCeti.doubleDualMap C →
                  (let N : I.subscheme.Modules := SheafOfModules.dual.{u} C
                   ∀ hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N,
                     let E_N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme :=
                       ⟨N, hN⟩
                     let O1 := HodgeAtoms.Stack.schemeTautologicalO1
                       (HodgeAtoms.Stack.dualQuasicoherent E_N)
                     let q := HodgeAtoms.Stack.schemeTautologicalLine
                       (HodgeAtoms.Stack.dualQuasicoherent E_N)
                     let DD : I.subscheme.Modules := SheafOfModules.dual.{u} N
                     ∀ hDD : DD.IsQuasicoherent,
                       letI := hDD
                       ∀ φ : C.projectiveBundle ≅ DD.projectiveBundle,
                         φ.hom ≫ DD.projectiveBundleπ = C.projectiveBundleπ →
                         (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD →
                         (∀ U : I.subscheme.affineOpens,
                           let fU : Γ(DD, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(C, U.1) :=
                             (eBidual.inv.val.app (Opposite.op U.1)).hom
                           ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range fU) = ⊤,
                             colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
                               affineProjectiveBundle.map
                                 (RingHom.id Γ(I.subscheme, U)) fU hq ≫
                                 colimit.ι (projectiveBundleGluingData DD).functor U) →
                         ∀ qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
                             Eideal.sheaf,
                           qI ≫ Eideal.sheafι =
                             (Scheme.Modules.pullback I.blowUpπ).map idealIncl ≫
                               (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom →
                           ∃ α : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
                                 hCart.toInvertibleSheaf ≅
                               (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                 (e.hom ≫ φ.hom)).obj O1,
                             (∃ (hsq : j ≫ I.blowUpπ = πD ≫ I.subschemeι)
                                (hπ : (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD),
                               (Scheme.Modules.pullback πD).map ψ.inv ≫
                                 (Scheme.Modules.pullbackComp πD I.subschemeι).hom.app I.toModules ≫
                                 (Scheme.Modules.pullbackCongr hsq.symm).hom.app I.toModules ≫
                                 (Scheme.Modules.pullbackComp j I.blowUpπ).inv.app I.toModules ≫
                                 (Scheme.Modules.pullback j).map qI ≫
                                 eqToHom
                                   ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                     j hCart.toInvertibleSheaf).trans
                                     (congrArg (Scheme.Modules.pullback j).obj
                                       hCart.toInvertibleSheaf_obj)).symm ≫
                                 α.hom.hom ≫
                                 eqToHom
                                   (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                     (e.hom ≫ φ.hom) O1) =
                               (Scheme.Modules.pullback πD).map eBidual.hom ≫
                                 (Scheme.Modules.pullbackCongr hπ.symm).hom.app DD ≫
                                 (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
                                   DD.projectiveBundleπ).inv.app DD ≫
                                 (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map
                                   (HodgeAtoms.Stack.schemeDegreeOneQuotient E_N)) ∧
                             ∃ β : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD ≅
                                 (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                   (e.hom ≫ φ.hom)).obj q,
                               let toFLF (S : Scheme.{u}) :=
                                 TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree S
                               let flfPull {S T : Scheme.{u}} (f : S ⟶ T) :=
                                 TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f
                               let hPullOD : (toFLF _).obj
                                   ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD) =
                                   (flfPull j).obj ((toFLF _).obj OD) := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                   j ((toFLF _).obj OD)).symm
                               let hPullQ : (toFLF _).obj
                                   ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                     (e.hom ≫ φ.hom)).obj q) =
                                   (flfPull (e.hom ≫ φ.hom)).obj ((toFLF _).obj q) := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                   (e.hom ≫ φ.hom) ((toFLF _).obj q)).symm
                               let hDualCart : (toFLF _).obj OD =
                                   ((toFLF _).obj hCart.toInvertibleSheaf).dual := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                                   hCart.toInvertibleSheaf
                               let hDualO1 : (toFLF _).obj q = ((toFLF _).obj O1).dual := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj O1
                               let hPullPosJ : (flfPull j).obj
                                   ((toFLF _).obj hCart.toInvertibleSheaf) =
                                   (toFLF _).obj
                                     ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
                                       hCart.toInvertibleSheaf) := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                   j ((toFLF _).obj hCart.toInvertibleSheaf)
                               let hPullPosO1 : (flfPull (e.hom ≫ φ.hom)).obj ((toFLF _).obj O1) =
                                   (toFLF _).obj
                                     ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                       (e.hom ≫ φ.hom)).obj O1) := by
                                 apply ObjectProperty.FullSubcategory.ext
                                 exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                   (e.hom ≫ φ.hom) ((toFLF _).obj O1)
                               (toFLF _).map β.hom ≫
                                 eqToHom hPullQ ≫
                                 (flfPull (e.hom ≫ φ.hom)).map (eqToHom hDualO1) ≫
                                 (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
                                   (e.hom ≫ φ.hom) ((toFLF _).obj O1)).hom =
                               eqToHom hPullOD ≫
                                 (flfPull j).map (eqToHom hDualCart) ≫
                                 (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
                                   j ((toFLF _).obj hCart.toInvertibleSheaf)).hom ≫
                                 TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.map
                                     (eqToHom hPullPosO1 ≫
                                     (toFLF _).map α.inv ≫
                                     eqToHom hPullPosJ.symm).op) := by
  intros Eideal j πD C idealIncl hCart OD hj hE hIqc hC eK heK ψ e heπ heMap
    hCflf eBidual heBidual N hN E_N O1 q DD hDD φ hφBase hφD hchart qI hqI
  obtain ⟨α, hAlpha⟩ :=
    ordinaryExceptionalLineComparisonAlpha I hCart hj hE hIqc hC eK heK e heπ heMap
      hCflf eBidual heBidual hN hDD φ hφBase hφD hchart qI hqI
  have hPullPosJ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
          hCart.toInvertibleSheaf) =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
            hCart.toInvertibleSheaf) := by
    apply ObjectProperty.FullSubcategory.ext
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
      j ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        hCart.toInvertibleSheaf)
  have hPullPosO1 : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
        (e.hom ≫ φ.hom)).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
          DD.projectiveBundle).obj O1) =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (e.hom ≫ φ.hom)).obj O1) := by
    apply ObjectProperty.FullSubcategory.ext
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
      (e.hom ≫ φ.hom)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        DD.projectiveBundle).obj O1)
  have hPullOD : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD) =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj OD) := by
    apply ObjectProperty.FullSubcategory.ext
    exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
      j ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj OD)).symm
  have hPullQ : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (e.hom ≫ φ.hom)).obj q) =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (e.hom ≫ φ.hom)).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
          DD.projectiveBundle).obj q) := by
    apply ObjectProperty.FullSubcategory.ext
    exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
      (e.hom ≫ φ.hom)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        DD.projectiveBundle).obj q)).symm
  have hDualCart : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.blowUp).obj OD =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        hCart.toInvertibleSheaf).dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj hCart.toInvertibleSheaf
  have hDualO1 : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        DD.projectiveBundle).obj q =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        DD.projectiveBundle).obj O1).dual := by
    apply ObjectProperty.FullSubcategory.ext
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj O1
  obtain ⟨β', hBeta'⟩ :=
    ordinaryExceptionalLineComparisonDual j (e.hom ≫ φ.hom)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        hCart.toInvertibleSheaf)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        DD.projectiveBundle).obj O1)
      (eqToIso hPullPosJ ≪≫
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
          I.exceptionalDivisor.subscheme).mapIso α ≪≫
        eqToIso hPullPosO1.symm)
  have eOD : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD) =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
          hCart.toInvertibleSheaf).dual) :=
    hPullOD.trans
      (congrArg (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback j).obj hDualCart)
  have eQ : (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
        I.exceptionalDivisor.subscheme).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (e.hom ≫ φ.hom)).obj q) =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (e.hom ≫ φ.hom)).obj
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
          DD.projectiveBundle).obj O1).dual) :=
    hPullQ.trans
      (congrArg
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (e.hom ≫ φ.hom)).obj
        hDualO1)
  refine ⟨α, hAlpha,
    CategoryTheory.Functor.preimageIso _ (eqToIso eOD ≪≫ β' ≪≫ eqToIso eQ.symm), ?_⟩
  dsimp only
  rw [Functor.preimageIso_hom, Functor.map_preimage, eqToHom_map]
  erw [eqToHom_map]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hBeta']
  simp only [Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Category.assoc]
  rfl

end
