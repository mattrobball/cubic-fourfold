module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a field-valued object of the two-pointed stable-map stack lying over an open subscheme of
`V × V` disjoint from the diagonal, no closed subset of a geometric fiber on which the map
factors through a single point can contain both markings. -/
@[blueprint "degree_one_stable_map_field_irreducible_off_diagonal"]
theorem notBothMarkingsOnContractedClosed
    (V : SmoothProjectiveComplexVariety)
    (UXX : (schemePower V.over 2).left.Opens)
    (hOffDiagonal : Disjoint (UXX : Set (schemePower V.over 2).left)
      (Set.range (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (K : Type) [Field K]
    (u : (StackOver.twoFibreProduct (evaluationProductMorphism V 2 β)
      (StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun _ a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι (schemePower V.over 2).hom) :
        StackOver.Hom
          (schemeOverStack (Over.mk (UXX.ι ≫ (schemePower V.over 2).hom)))
          (schemeOverStack (schemePower V.over 2)))).X.toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of K))⟩)
    (Ω : Type) [Field Ω]
    (gK : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
    (E₁ : TopologicalSpace.Closeds
      (u.fst.1.fiber.obj.of.obj.pullback (gK ≫ eqToHom u.fst.2.symm)).curve.total)
    (σ : Spec (CommRingCat.of Ω) ⟶
      pullback (pullback.snd V.structureMap u.fst.1.base.hom) (gK ≫ eqToHom u.fst.2.symm))
    (hσ_eq : AlgebraicGeometry.reducedClosedSubschemeι E₁ ≫
        (u.fst.1.fiber.obj.of.obj.pullback (gK ≫ eqToHom u.fst.2.symm)).map =
      AlgebraicGeometry.reducedClosedSubschemeι E₁ ≫
        (u.fst.1.fiber.obj.of.obj.pullback (gK ≫ eqToHom u.fst.2.symm)).curve.toBase ≫ σ)
    (hE₁m : ∀ j : Fin 2,
      (u.fst.1.fiber.obj.of.obj.pullback (gK ≫ eqToHom u.fst.2.symm)).curve.marking j default ∈
        (E₁ : Set (u.fst.1.fiber.obj.of.obj.pullback (gK ≫ eqToHom u.fst.2.symm)).curve.total)) :
    False := by
  let S : Over (Spec (CommRingCat.of ℂ)) := u.fst.1.base
  let f := u.fst.1.fiber.obj.of.obj
  let g : Spec (CommRingCat.of Ω) ⟶ S.left := gK ≫ eqToHom u.fst.2.symm
  let FΩ := f.pullback g
  have hmark_eq : ∀ j : Fin 2, FΩ.curve.marking j ≫ FΩ.map = σ := by
    intro j
    have hm := hE₁m j
    let m : Spec (CommRingCat.of Ω) ⟶ FΩ.curve.total := FΩ.curve.marking j
    have hker : (AlgebraicGeometry.reducedClosedSubschemeι E₁).ker ≤ m.ker := by
      change (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι.ker ≤ m.ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      intro U
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Scheme.Hom.ker_apply]
      intro r hr
      by_cases hmU : m default ∈ U.1
      · have hpre : m ⁻¹ᵁ U.1 = ⊤ := by
          apply top_unique
          intro a _
          have ha : a = default := Subsingleton.elim _ _
          subst ha; exact hmU
        let eTop : Γ(Spec (CommRingCat.of Ω), m ⁻¹ᵁ U.1) ≅ CommRingCat.of Ω :=
          (Spec (CommRingCat.of Ω)).presheaf.mapIso (eqToIso hpre.symm).op ≪≫
            Scheme.ΓSpecIso (CommRingCat.of Ω)
        let fR : Γ(FΩ.curve.total, U.1) ⟶ CommRingCat.of Ω := m.app U.1 ≫ eTop.hom
        have hSpecFac : Spec.map fR ≫ U.property.fromSpec = m := by
          have hm_le : ⊤ ≤ m ⁻¹ᵁ U.1 := hpre.ge
          have h2 := IsAffineOpen.SpecMap_appLE_fromSpec m U.property (isAffineOpen_top _) hm_le
          have h2' : Spec.map (m.appLE U.1 ⊤ hm_le) ≫ U.property.fromSpec =
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ m := by
            simpa [Scheme.Opens.topIso_hom, IsAffineOpen.fromSpec_top] using h2
          have hfR_eq : fR = m.appLE U.1 ⊤ hm_le ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom := by
            dsimp only [fR, eTop, Scheme.Hom.appLE]
            simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
            rfl
          rw [hfR_eq, Spec.map_comp, Category.assoc, h2', ← Category.assoc, ← Spec.map_comp,
            Iso.inv_hom_id, Spec.map_id, Category.id_comp]
        let x0 : Spec (CommRingCat.of Ω) := default
        let p : PrimeSpectrum Γ(FΩ.curve.total, U.1) := (Spec.map fR) x0
        have hp_img : U.property.fromSpec p = m default :=
          congrArg (fun (φ : Spec (CommRingCat.of Ω) ⟶ FΩ.curve.total) => φ x0) hSpecFac
        have hp_mem : p ∈ U.property.fromSpec ⁻¹' (E₁ : Set FΩ.curve.total) :=
          show U.property.fromSpec p ∈ (E₁ : Set FΩ.curve.total) from hp_img.symm ▸ hm
        have hr_p : r ∈ p.asIdeal :=
          (PrimeSpectrum.mem_vanishingIdeal _ r).mp hr p hp_mem
        have hfr0 : fR.hom r = 0 := by
          have hp_eq : p = PrimeSpectrum.comap fR.hom x0 := Spec.map_apply fR x0
          have hr_p' : r ∈ (PrimeSpectrum.comap fR.hom x0).asIdeal := hp_eq ▸ hr_p
          have hmem : fR.hom r ∈ (x0 : PrimeSpectrum Ω).asIdeal := Ideal.mem_comap.mp hr_p'
          have hbot : (x0 : PrimeSpectrum Ω).asIdeal = ⊥ :=
            (Ideal.eq_bot_or_top _).resolve_right (x0 : PrimeSpectrum Ω).isPrime.ne_top
          rw [hbot] at hmem
          exact hmem
        have heInj : Function.Injective eTop.hom.hom :=
          (ConcreteCategory.bijective_of_isIso eTop.hom).1
        exact heInj (by simpa [fR] using hfr0)
      · have hpre : m ⁻¹ᵁ U.1 = ⊥ := by
          ext a
          have ha : a = default := Subsingleton.elim _ _
          subst ha
          simp [hmU]
        have : Subsingleton Γ(Spec (CommRingCat.of Ω), m ⁻¹ᵁ U.1) :=
          hpre ▸ (inferInstance : Subsingleton Γ(Spec (CommRingCat.of Ω), ⊥))
        exact Subsingleton.elim _ _
    let liftM := AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.reducedClosedSubschemeι E₁) m hker
    calc m ≫ FΩ.map
        = (liftM ≫ (AlgebraicGeometry.reducedClosedSubschemeι E₁)) ≫ FΩ.map := by
          rw [AlgebraicGeometry.IsClosedImmersion.lift_fac]
      _ = liftM ≫ (AlgebraicGeometry.reducedClosedSubschemeι E₁) ≫ FΩ.curve.toBase ≫ σ := by
          rw [Category.assoc, hσ_eq]
      _ = (m ≫ FΩ.curve.toBase) ≫ σ := by
          rw [← Category.assoc, ← Category.assoc, AlgebraicGeometry.IsClosedImmersion.lift_fac]
      _ = σ := by
          rw [FΩ.curve.marking_comp_toBase j, Category.id_comp]
  let X2 := schemePower V.over 2
  have hmark_V : ∀ j : Fin 2,
      g ≫ f.curve.marking j ≫ f.map ≫ pullback.fst V.structureMap S.hom =
        σ ≫ pullback.fst (pullback.snd V.structureMap S.hom) g ≫ pullback.fst V.structureMap S.hom := by
    intro j
    have h2 : (f.pullback g).ev j = σ :=
      (TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map (f.pullback g) j).symm.trans
        (hmark_eq j)
    have h1 : (g ≫ f.curve.marking j ≫ f.map) ≫ pullback.fst V.structureMap S.hom =
        (σ ≫ pullback.fst (pullback.snd V.structureMap S.hom) g) ≫
          pullback.fst V.structureMap S.hom := by
      rw [TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map, ← h2]
      exact (congrArg (· ≫ pullback.fst V.structureMap S.hom) (f.pullback_ev_fst g j)).symm
    exact ((congrArg (g ≫ ·) (Category.assoc (f.curve.marking j) f.map _).symm).trans
      (Category.assoc g (f.curve.marking j ≫ f.map) _).symm).trans
      (h1.trans (Category.assoc σ _ _))
  let evu : Spec (CommRingCat.of K) ⟶ X2.left :=
    pt (yoneda.obj X2.left)
      (((evaluationProductMorphism V 2 β).left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj u.fst)
  have hev_eq : evu = pt (yoneda.obj UXX.toScheme) u.snd ≫ UXX.ι :=
    HodgeAtoms.Stack.hom_eq (yoneda.obj X2.left) u.iso.hom
  have hev_coord : ∀ j : Fin 2,
      evu ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) j =
        eqToHom u.fst.2.symm ≫ f.curve.marking j ≫ f.map ≫ pullback.fst V.structureMap S.hom := by
    intro j
    let t := ((universalSections V 2 β j).app ⟨op S⟩).toFunctor.obj u.fst.1.fiber
    let liftEv : S.left ⟶ widePullback (Spec (CommRingCat.of ℂ))
        (fun _ : Fin 2 => V.over.left) (fun _ : Fin 2 => V.over.hom) :=
      WidePullback.lift S.hom
        (fun i : Fin 2 =>
          (ULift.down (ULiftHom.objDown.{1, 1}
            (((evaluationMorphisms V 2 β i).app ⟨op S⟩).toFunctor.obj u.fst.1.fiber))).as)
        (fun i => eval_comp_structureMap V 2 β S u.fst.1.fiber i)
    have hevu_def : evu = eqToHom u.fst.2.symm ≫ liftEv := rfl
    have h1 : evu ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) j =
        eqToHom u.fst.2.symm ≫
          (ULift.down (ULiftHom.objDown.{1, 1}
            (((evaluationMorphisms V 2 β j).app ⟨op S⟩).toFunctor.obj u.fst.1.fiber))).as :=
      (congrArg (· ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) j) hevu_def).trans
        ((Category.assoc (eqToHom u.fst.2.symm) liftEv _).trans
          (congrArg (eqToHom u.fst.2.symm ≫ ·) (WidePullback.lift_π _ _ _ _ j)))
    refine h1.trans (congrArg (eqToHom u.fst.2.symm ≫ ·) ?_)
    change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
        t.fst.obj.of.obj.map ≫ pullback.fst V.structureMap S.hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst V.structureMap S.hom)
        (universalSections_eval_section V 2 β j S u.fst.1.fiber)).trans (Category.assoc _ _ _))
  let pV : Spec (CommRingCat.of Ω) ⟶ V.scheme :=
    σ ≫ pullback.fst (pullback.snd V.structureMap S.hom) g ≫ pullback.fst V.structureMap S.hom
  let qX2 : Spec (CommRingCat.of Ω) ⟶ X2.left := gK ≫ evu
  have hq_diag : qX2 = pV ≫ (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left := by
    apply WidePullback.hom_ext
    · intro j
      have hπ : (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left ≫
          WidePullback.π (fun _ : Fin 2 => V.over.hom) j = 𝟙 V.scheme := by
        change WidePullback.lift V.over.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 V.over)) _ ≫
          WidePullback.π (fun _ : Fin 2 => V.over.hom) j = 𝟙 V.scheme
        rw [WidePullback.lift_π]; rfl
      have hlhs : qX2 ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) j = pV :=
        (Category.assoc gK evu _).trans
          ((congrArg (gK ≫ ·) (hev_coord j)).trans
            ((Category.assoc gK (eqToHom u.fst.2.symm) _).symm.trans (hmark_V j)))
      have hrhs : (pV ≫ (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left) ≫
          WidePullback.π (fun _ : Fin 2 => V.over.hom) j = pV :=
        (Category.assoc pV _ _).trans
          ((congrArg (pV ≫ ·) hπ).trans (Category.comp_id pV))
      exact hlhs.trans hrhs.symm
    · have h0 : qX2 ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 = pV :=
        (Category.assoc gK evu _).trans
          ((congrArg (gK ≫ ·) (hev_coord 0)).trans
            ((Category.assoc gK (eqToHom u.fst.2.symm) _).symm.trans (hmark_V 0)))
      have hdiag_w : (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left ≫
          WidePullback.base (fun _ : Fin 2 => V.over.hom) = V.over.hom :=
        Over.w (schemePowerLift V.over 2 (fun _ => 𝟙 V.over))
      calc qX2 ≫ WidePullback.base (fun _ : Fin 2 => V.over.hom)
          = qX2 ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ V.over.hom :=
            congrArg (qX2 ≫ ·) (WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0).symm
        _ = (qX2 ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) ≫ V.over.hom :=
            (Category.assoc _ _ _).symm
        _ = pV ≫ V.over.hom := congrArg (· ≫ V.over.hom) h0
        _ = (pV ≫ (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left) ≫
              WidePullback.base (fun _ : Fin 2 => V.over.hom) :=
            (congrArg (pV ≫ ·) hdiag_w.symm).trans (Category.assoc pV _ _).symm
  have hpt_UXX : qX2 default ∈ (UXX : Set X2.left) := by
    have hfac : qX2 = (gK ≫ pt (yoneda.obj UXX.toScheme) u.snd) ≫ UXX.ι :=
      (congrArg (gK ≫ ·) hev_eq).trans
        (Category.assoc gK (pt (yoneda.obj UXX.toScheme) u.snd) UXX.ι).symm
    rw [hfac]
    exact ((gK ≫ pt (yoneda.obj UXX.toScheme) u.snd) default).2
  have hpt_diag : qX2 default ∈ Set.range (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left := by
    rw [hq_diag]; exact ⟨pV default, rfl⟩
  exact Set.disjoint_left.mp hOffDiagonal hpt_UXX hpt_diag

end HodgeAtoms
