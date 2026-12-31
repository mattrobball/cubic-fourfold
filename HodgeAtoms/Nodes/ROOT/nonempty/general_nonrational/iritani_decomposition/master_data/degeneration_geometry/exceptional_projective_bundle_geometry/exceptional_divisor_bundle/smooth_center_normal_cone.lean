module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.smooth_pair_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Conormal
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme_public.symPresheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso_api2.api
public import TauCeti.RingTheory.Ideal.AssociatedGraded

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

universe u

private theorem isRegularImmersion_of_smooth_pair
    (X Z : Scheme.{0}) (i : Z ⟶ X) (r : ℕ)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : Z ⟶ Spec (.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    [IsClosedImmersion i]
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    i.IsRegularImmersion r := by
  classical
  have hprojective : IsProjective fZ := by
    obtain ⟨P⟩ := ‹IsProjective fX›.nonempty_presentation
    have hP : IsClosedImmersion P.immersion := P.isClosedImmersion
    have hclosed : IsClosedImmersion (i ≫ P.immersion) :=
      @IsClosedImmersion.comp _ _ _ _ _ ‹IsClosedImmersion i› hP
    refine ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := i ≫ P.immersion
      isClosedImmersion := hclosed
      immersion_toBase := ?_ }⟩⟩
    calc
      (i ≫ P.immersion) ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (.of ℂ)) =
        i ≫ (P.immersion ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (.of ℂ))) :=
        Category.assoc _ _ _
      _ = i ≫ fX := by rw [P.immersion_toBase]
      _ = fZ := hcomp
  rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
    Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  have hxrange : x ∈ Set.range i := by
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      i.isClosedEmbedding.isClosed_range.closure_eq] at hx
    exact hx
  obtain ⟨z, rfl⟩ := hxrange
  have : IsProper fX := inferInstance
  have : IsProper fZ := inferInstance
  obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
    smooth_closed_pair_regular_immersion X Z i r fX fZ hcomp hcodim z
  refine ⟨⟨U, hU⟩, hz, List.ofFn s, List.length_ofFn, hrs, ?_⟩
  refine hspan.symm.trans ?_
  dsimp [Ideal.ofList]
  congr 1
  ext a
  simp [List.mem_ofFn]

private lemma relativeGluingData_iso_of_natIso {X : Scheme.{0}}
    {F G : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{0}}
    {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F}
    {β : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ G}
    (e : F ≅ G) (hαβ : α ≫ e.hom = β) (hα : α.Coequifibered) :
    ∃ hβ : β.Coequifibered,
      Nonempty (Over.mk (Scheme.AffineZariskiSite.relativeGluingData hα).toBase ≅
        Over.mk (Scheme.AffineZariskiSite.relativeGluingData hβ).toBase) := by
  have hβ : β.Coequifibered := by
    rw [← hαβ]
    exact hα.comp (.of_isIso e.hom)
  refine ⟨hβ, ?_⟩
  let eSpec : (Scheme.AffineZariskiSite.relativeGluingData hα).functor ≅
      (Scheme.AffineZariskiSite.relativeGluingData hβ).functor :=
    NatIso.ofComponents
      (fun U => Scheme.Spec.mapIso (e.app (.op U)).symm.op)
      (fun {U V} i =>
        (Scheme.Spec.map_comp _ _).symm.trans
          ((congrArg Scheme.Spec.map (op_comp.symm.trans
            ((congrArg Quiver.Hom.op (e.inv.naturality i.op).symm).trans op_comp))).trans
            (Scheme.Spec.map_comp _ _)))
  have hunit (U : X.AffineZariskiSite) :
      β.app (.op U) ≫ e.inv.app (.op U) = α.app (.op U) := by
    have h := congrArg (fun η => η.app (.op U)) hαβ
    dsimp only [NatTrans.comp_app] at h
    rw [← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine ⟨Over.isoMk (HasColimit.isoOfNatIso eSpec) ?_⟩
  apply colimit.hom_ext
  intro U
  have h1 : colimit.ι (Scheme.AffineZariskiSite.relativeGluingData hα).functor U ≫
      (HasColimit.isoOfNatIso eSpec).hom =
      eSpec.hom.app U ≫ colimit.ι (Scheme.AffineZariskiSite.relativeGluingData hβ).functor U :=
    colimit.ι_desc _ U
  have h2 := Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase hβ U
  have h3 := Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase hα U
  have h4 : eSpec.hom.app U ≫ Scheme.Spec.map (β.app (.op U)).op =
      Scheme.Spec.map (α.app (.op U)).op :=
    (Scheme.Spec.map_comp _ _).symm.trans
      (congrArg Scheme.Spec.map (op_comp.symm.trans (congrArg Quiver.Hom.op (hunit U))))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (eSpec.hom.app U ≫ ·) h2).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ U.property.fromSpec) h4).trans h3.symm)))))

/-- The global relative-Spec comparison for a regular immersion: the normal cone obtained by
gluing the associated graded ideal is isomorphic over the center to the relative gluing of the
symmetric algebra of the conormal sheaf. This is the global affine-chart comparison, including
compatibility of the chart maps on overlaps. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.normal_cone_total_space.normal_cone_symmetric_spec_comparison"]
theorem HodgeAtoms.normal_cone_symmetric_spec_comparison
    (X Z : Scheme.{0}) (i : Z ⟶ X) (r : ℕ)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : Z ⟶ Spec (.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    [IsClosedImmersion i]
    (_hr : 2 ≤ r)
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z))
    (_hregular : HodgeAtoms.IsRegularClosedImmersion i) :
    (∀ U : X.affineOpens,
      ∃ e : Γ(Z, i ⁻¹ᵁ U.1) ≃+* (Γ(X, U) ⧸ i.ker.ideal U),
        e.symm.toRingHom = Ideal.Quotient.lift (i.ker.ideal U) (i.app U).hom
          (fun x hx => RingHom.mem_ker.mp (i.ideal_ker_le U hx)) ∧
        let C : Z.Modules := i.conormal.obj
        letI : Module (Γ(X, U) ⧸ i.ker.ideal U) (Γ(C, i ⁻¹ᵁ U.1)) :=
          Module.compHom (Γ(C, i ⁻¹ᵁ U.1)) e.symm.toRingHom
        Nonempty
          (Γ(C, i ⁻¹ᵁ U.1) ≃ₗ[Γ(X, U) ⧸ i.ker.ideal U]
            (i.ker.ideal U).Cotangent)) ∧
    ∃ hSym :
        (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor Z).op
          (HodgeAtoms.VectorGroupScheme.symUnit i.conormal.obj)).Coequifibered,
      Nonempty
        (Over.mk i.normalConeToBase ≅
          Over.mk (Scheme.AffineZariskiSite.relativeGluingData hSym).toBase) := by
  constructor
  · intro U
    let R := Γ(X, U) ⧸ i.ker.ideal U
    let g : Spec (.of R) ⟶ Z := i.affineChart U
    let V : Z.Opens := i ⁻¹ᵁ U.1
    have hV : g.opensRange = V := i.opensRange_affineChart U
    have hVle : V ≤ g.opensRange := hV.ge
    have hpre : g ⁻¹ᵁ V = ⊤ := by
      ext x
      simp [← hV]
    have hImg : g ''ᵁ ⊤ = V := g.image_top_eq_opensRange.trans hV
    let eIso : Γ(Z, V) ≅ CommRingCat.of R :=
      Z.presheaf.mapIso (eqToIso hImg).op ≪≫ g.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of R)
    let e : Γ(Z, V) ≃+* R := eIso.commRingCatIsoToRingEquiv
    have heIso_appLE : eIso.hom = g.appLE V ⊤ hpre.ge ≫ (Scheme.ΓSpecIso (.of R)).hom := by
      dsimp only [eIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc]
      congr 1
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    have heIso_eq : eIso.hom = g.app V ≫ (Spec (.of R)).presheaf.map (eqToHom hpre.symm).op ≫
        (Scheme.ΓSpecIso (.of R)).hom :=
      heIso_appLE.trans (Category.assoc _ _ _)
    have he_app (x : Γ(X, U)) : e (i.app U.1 x) = Ideal.Quotient.mk (i.ker.ideal U) x := by
      have hcongr {f₁ f₂ : Spec (.of R) ⟶ X} (h : f₁ = f₂) {hf₁ : ⊤ ≤ f₁ ⁻¹ᵁ U.1} :
          f₁.appLE U.1 ⊤ hf₁ = f₂.appLE U.1 ⊤ (h ▸ hf₁) := by
        subst h; rfl
      have h4 : i.app U.1 ≫ eIso.hom = CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)) := by
        have hcomp_app : i.app U.1 ≫ g.appLE V ⊤ hpre.ge =
            (g ≫ i).appLE U.1 ⊤ (by rw [Scheme.Hom.comp_preimage]; exact hpre.ge) :=
          (Scheme.Hom.comp_appLE g i U.1 ⊤ _).symm
        have hgi := hcongr (i.affineChart_comp U)
          (hf₁ := (by rw [Scheme.Hom.comp_preimage]; exact hpre.ge : ⊤ ≤ (g ≫ i) ⁻¹ᵁ U.1))
        have hrhs : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) ≫
              U.2.fromSpec).appLE U.1 ⊤ (i.affineChart_comp U ▸
                (by rw [Scheme.Hom.comp_preimage]; exact hpre.ge : ⊤ ≤ (g ≫ i) ⁻¹ᵁ U.1)) ≫
              (Scheme.ΓSpecIso (.of R)).hom =
            CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)) := by
          let hU : IsAffineOpen U.1 := U.2
          have hfrom : hU.fromSpec.app U.1 = (Scheme.ΓSpecIso Γ(X, U.1)).inv ≫
              (Spec Γ(X, U.1)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op :=
            hU.fromSpec_app_self
          have htop : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)))).appLE
              ⊤ ⊤ (by simp) =
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)))).appTop := by
            simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
            exact Category.comp_id _
          have hstep : (Spec Γ(X, U.1)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)))).appLE
                (hU.fromSpec ⁻¹ᵁ U.1) ⊤ (by rw [hU.fromSpec_preimage_self]; exact le_rfl) =
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U)))).appTop :=
            (Scheme.Hom.map_appLE _ _ _).trans htop
          rw [Scheme.Hom.comp_appLE]
          exact ((congrArg (· ≫ (Scheme.ΓSpecIso (.of R)).hom)
              ((congrArg (· ≫ _) hfrom).trans
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hstep)))).trans
            (by rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]))
        rw [heIso_appLE, ← Category.assoc, hcomp_app, hgi, hrhs]
      exact ConcreteCategory.congr_hom h4 x
    have he_symm : e.symm.toRingHom = Ideal.Quotient.lift (i.ker.ideal U) (i.app U).hom
        (fun x hx => RingHom.mem_ker.mp (i.ideal_ker_le U hx)) := by
      apply Ideal.Quotient.ringHom_ext
      ext x
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.lift_mk]
      exact e.symm_apply_eq.mpr (he_app x).symm
    refine ⟨e, he_symm, ?_⟩
    let C : Z.Modules := i.conormal.obj
    let _ : Module R Γ(C, V) := Module.compHom Γ(C, V) e.symm.toRingHom
    let f1 : Γ(C, V) →ₛₗ[(g.app V).hom] Γ((Scheme.Modules.pullback g).obj C, g ⁻¹ᵁ V) :=
      Scheme.Hom.pullbackSections g C V
    have hf1 : Function.Bijective f1 :=
      Scheme.Hom.bijective_pullbackSections_of_le_opensRange g C V hVle
    let N : (Spec (.of R)).Modules := (Scheme.Modules.pullback g).obj C
    let eMod : N ≅ tilde (ModuleCat.of R (i.ker.ideal U).Cotangent) :=
      (Scheme.Modules.pullback g).mapIso i.conormalObjIsoPullbackKer ≪≫
        i.pullbackConormalAffineChartIsoTilde U
    let eTopIso : N.presheaf.obj (.op (g ⁻¹ᵁ V)) ≅ N.presheaf.obj (.op ⊤) :=
      N.presheaf.mapIso (eqToIso hpre.symm).op
    have heTop_bij : Function.Bijective eTopIso.hom :=
      ConcreteCategory.bijective_of_isIso eTopIso.hom
    let eModΓ : (moduleSpecΓFunctor (R := .of R)).obj N ≃ₗ[R] (i.ker.ideal U).Cotangent :=
      (tilde.toTildeΓNatIso.app _ ≪≫ moduleSpecΓFunctor.mapIso eMod.symm).toLinearEquiv.symm
    refine ⟨LinearEquiv.ofBijective
      { toFun := fun x => eModΓ (N.moduleSpecΓAddEquiv.symm (eTopIso.hom (f1 x)))
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r x => by
          change eModΓ (N.moduleSpecΓAddEquiv.symm (eTopIso.hom (f1 (e.symm r • x)))) =
            r • eModΓ (N.moduleSpecΓAddEquiv.symm (eTopIso.hom (f1 x)))
          rw [f1.map_smulₛₗ]
          have htop_smul : eTopIso.hom (g.app V (e.symm r) • f1 x) =
              ((Spec (.of R)).presheaf.map (eqToHom hpre.symm).op (g.app V (e.symm r))) •
                eTopIso.hom (f1 x) :=
            N.val.map_smul (eqToHom hpre.symm).op (g.app V (e.symm r)) (f1 x)
          rw [htop_smul]
          have hsc : (Spec (.of R)).presheaf.map (eqToHom hpre.symm).op (g.app V (e.symm r)) =
              (Scheme.ΓSpecIso (.of R)).inv r := by
            have hinv : eIso.hom (e.symm r) = r := e.apply_symm_apply r
            apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
            have hr : (Scheme.ΓSpecIso (.of R)).hom ((Scheme.ΓSpecIso (.of R)).inv r) = r :=
              ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r
            have hinv' := congrArg (fun φ => φ (e.symm r)) heIso_eq
            exact hinv'.symm.trans (hinv.trans hr.symm)
          rw [hsc, N.moduleSpecΓAddEquiv_symm_smul, eModΓ.map_smul] }
      (eModΓ.bijective.comp (N.moduleSpecΓAddEquiv.symm.bijective.comp (heTop_bij.comp hf1)))⟩
  · have hreg : i.IsRegularImmersion r :=
      isRegularImmersion_of_smooth_pair X Z i r fX fZ hcomp hcodim
    let F : TauCeti.AlgebraicGeometry.QuasicoherentSheaf Z := i.conormal
    let A : CommMon Z.Modules := ((TauCeti.AlgebraicGeometry.symmetricAlgebra Z).obj F).obj
    have : A.X.IsQuasicoherent :=
      ((TauCeti.AlgebraicGeometry.symmetricAlgebra Z).obj F).property
    let M : Z.Modules := i.conormal.obj
    let eAlg (U : Z.AffineZariskiSite) :
        SymmetricAlgebra Γ(Z, U.toOpens) Γ(M, U.toOpens) ≃ₐ[Γ(Z, U.toOpens)] Γ(A.X, U.toOpens) :=
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv F U.property).trans
        (TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) U.toOpens U.property)
    have hmap_eq {U V : Z.Opens} (j : V ⟶ U)
        (a : SymmetricAlgebra Γ(Z, U) Γ(M, U)) :
        _root_.SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv (Z.presheaf.map j.op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := Z.presheaf) M.val j.op)) a =
          HodgeAtoms.VectorGroupScheme.symRestrict M j.le a := by
      let ρ : SymmetricAlgebra Γ(Z, U) Γ(M, U) →+* SymmetricAlgebra Γ(Z, V) Γ(M, V) :=
        _root_.SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv (Z.presheaf.map j.op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := Z.presheaf) M.val j.op))
      change ρ a = HodgeAtoms.VectorGroupScheme.symRestrict M j.le a
      induction a using SymmetricAlgebra.induction with
      | algebraMap r =>
        have h1 : ρ (algebraMap Γ(Z, U) _ r) =
            algebraMap Γ(Z, V) _ (Z.presheaf.map j.op r) :=
          _root_.SymmetricAlgebra.mapₛₗ_algebraMap _ r
        have h2 : HodgeAtoms.VectorGroupScheme.symRestrict M j.le (algebraMap Γ(Z, U) _ r) =
            algebraMap Γ(Z, V) _ (Z.presheaf.map j.op r) := by
          simp [HodgeAtoms.VectorGroupScheme.symRestrict]
          rfl
        exact h1.trans h2.symm
      | ι m =>
        have h1 : ρ (SymmetricAlgebra.ι Γ(Z, U) Γ(M, U) m) =
            SymmetricAlgebra.ι Γ(Z, V) Γ(M, V) (M.presheaf.map j.op m) :=
          _root_.SymmetricAlgebra.mapₛₗ_ι _ m
        have h2 : HodgeAtoms.VectorGroupScheme.symRestrict M j.le
            (SymmetricAlgebra.ι Γ(Z, U) Γ(M, U) m) =
            SymmetricAlgebra.ι Γ(Z, V) Γ(M, V) (M.presheaf.map j.op m) := by
          simp [HodgeAtoms.VectorGroupScheme.symRestrict]
          rfl
        exact h1.trans h2.symm
      | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let ePresheaf : (Scheme.AffineZariskiSite.toOpensFunctor Z).op ⋙ A.sectionsPresheaf ≅
        (Scheme.AffineZariskiSite.toOpensFunctor Z).op ⋙
          HodgeAtoms.VectorGroupScheme.symPresheaf M :=
      (NatIso.ofComponents
        (fun U => (eAlg U.unop).toRingEquiv.toCommRingCatIso)
        (fun {U V} j => by
          refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
          change eAlg V.unop (HodgeAtoms.VectorGroupScheme.symRestrict M
              ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop).le a) =
            A.restrictSections ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop)
              (eAlg U.unop a)
          have hstep1 := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.restrictSections_gradedSectionsHom
              ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) U.unop.toOpens
              ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop)
              (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv F U.unop.property a)
          have hstep2 := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_restrict F
              U.unop.property V.unop.property
              ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop) a
          have hstep3 := hmap_eq ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop) a
          have heU : eAlg U.unop a =
              TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsHom
                ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) U.unop.toOpens
                (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv F U.unop.property a) :=
            TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ _ _
          have heV : eAlg V.unop (HodgeAtoms.VectorGroupScheme.symRestrict M
                ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop).le a) =
              TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsHom
                ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) V.unop.toOpens
                (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv F V.unop.property
                  (HodgeAtoms.VectorGroupScheme.symRestrict M
                    ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop).le a)) :=
            TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ _ _
          exact heV.trans ((hstep1.trans
            ((congrArg (TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsHom
                ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) V.unop.toOpens) hstep2).trans
              (congrArg (fun z =>
                TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsHom
                  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Z).obj F) V.unop.toOpens
                  (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv F V.unop.property z))
                hstep3))).symm.trans
            (congrArg (A.restrictSections ((Scheme.AffineZariskiSite.toOpensFunctor Z).map j.unop))
              heU.symm)))).symm
    have hαβ : Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor Z).op
        A.toSectionsPresheaf ≫ ePresheaf.hom =
        Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor Z).op
          (HodgeAtoms.VectorGroupScheme.symUnit M) := by
      ext U : 2
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      let r' : Γ(Z, U.unop.toOpens) := r
      let x : Γ(A.X, U.unop.toOpens) := A.toSectionsPresheaf.app (.op U.unop.toOpens) r'
      have hx : x = algebraMap Γ(Z, U.unop.toOpens) Γ(A.X, U.unop.toOpens) r' :=
        ConcreteCategory.congr_hom (CommMon.toSectionsPresheaf_app A (.op U.unop.toOpens)) r'
      apply (eAlg U.unop).injective
      exact ((eAlg U.unop).apply_symm_apply x).trans (hx.trans ((eAlg U.unop).commutes r').symm)
    obtain ⟨hSym, ⟨eGlued⟩⟩ := relativeGluingData_iso_of_natIso ePresheaf hαβ
      A.coequifibered_toSectionsPresheaf
    have : IsIso i.normalConeToNormalSheafOver := hreg.isIso_normalConeToNormalSheafOver
    let eCone : Over.mk i.normalConeToBase ≅ Over.mk i.normalSheafToBase :=
      (MorphismProperty.Over.forget _ _ Z).mapIso (asIso i.normalConeToNormalSheafOver)
    exact ⟨hSym, ⟨eCone ≪≫ eGlued⟩⟩

/-- Finite local freeness identifies a conormal sheaf with its double internal dual by the
canonical evaluation map. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.normal_cone_total_space.finite_locally_free_conormal_bidualevaluation_iso"]
theorem HodgeAtoms.finite_locally_free_conormal_bidualevaluation_iso
    (X Z : Scheme.{0}) (i : Z ⟶ X) (r : ℕ)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : Z ⟶ Spec (.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    [IsClosedImmersion i]
    (_hr : 2 ≤ r)
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    ∃ hC : Scheme.Modules.isFiniteLocallyFree Z i.conormal.obj,
      ∃ e : i.conormal.obj ≅ SheafOfModules.dual
        (SheafOfModules.dual i.conormal.obj),
        e.hom = TauCeti.doubleDualMap i.conormal.obj := by
  have hreg : i.IsRegularImmersion r :=
    isRegularImmersion_of_smooth_pair X Z i r fX fZ hcomp hcodim
  have hC : Scheme.Modules.isFiniteLocallyFree Z i.conormal.obj :=
    hreg.isFiniteLocallyFree_conormal
  let eFLF := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso ⟨i.conormal.obj, hC⟩
  exact ⟨hC, (Scheme.Modules.isFiniteLocallyFree Z).ι.mapIso eFLF,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso_hom_hom ⟨i.conormal.obj, hC⟩⟩

/-- An isomorphism of modules induces, contravariantly, an isomorphism of the relative schemes
glued from their symmetric algebras. This is the relative-Spec transport used to pass from the
double dual of a conormal sheaf to the vector group scheme of its dual. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.normal_cone_total_space.relative_symmetric_spec_contravariant_transport"]
theorem HodgeAtoms.relative_symmetric_spec_contravariant_transport
    {T : Over (Spec (CommRingCat.of ℂ))}
    (F G : T.left.Modules)
    (hF : (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor T.left).op
      (HodgeAtoms.VectorGroupScheme.symUnit F)).Coequifibered)
    (e : F ≅ G) :
    ∃ hG : (Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor T.left).op
        (HodgeAtoms.VectorGroupScheme.symUnit G)).Coequifibered,
      Nonempty
        (Over.mk (Scheme.AffineZariskiSite.relativeGluingData hF).toBase ≅
          Over.mk (Scheme.AffineZariskiSite.relativeGluingData hG).toBase) := by
  let eSec (W : T.left.Opens) : Γ(F, W) ≃ₗ[Γ(T.left, W)] Γ(G, W) :=
    ((Scheme.Modules.sectionsFunctor W).mapIso e).toLinearEquiv
  let φ (W : T.left.Opens) :
      SymmetricAlgebra Γ(T.left, W) Γ(F, W) ≃ₐ[Γ(T.left, W)]
        SymmetricAlgebra Γ(T.left, W) Γ(G, W) :=
    SymmetricAlgebra.mapEquiv Γ(T.left, W) (eSec W)
  let eSym : HodgeAtoms.VectorGroupScheme.symPresheaf F ≅
      HodgeAtoms.VectorGroupScheme.symPresheaf G :=
    NatIso.ofComponents
      (fun U => (φ U.unop).toRingEquiv.toCommRingCatIso)
      (fun {U V} j => by
        refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
        change φ V.unop (HodgeAtoms.VectorGroupScheme.symRestrict F j.unop.le a) =
          HodgeAtoms.VectorGroupScheme.symRestrict G j.unop.le (φ U.unop a)
        induction a using SymmetricAlgebra.induction with
        | algebraMap r =>
          have hF' : HodgeAtoms.VectorGroupScheme.symRestrict F j.unop.le
              (algebraMap Γ(T.left, U.unop) _ r) =
              algebraMap Γ(T.left, V.unop) _ (T.left.presheaf.map j r) := by
            simp [HodgeAtoms.VectorGroupScheme.symRestrict]; rfl
          have hG' : HodgeAtoms.VectorGroupScheme.symRestrict G j.unop.le
              (algebraMap Γ(T.left, U.unop) _ r) =
              algebraMap Γ(T.left, V.unop) _ (T.left.presheaf.map j r) := by
            simp [HodgeAtoms.VectorGroupScheme.symRestrict]; rfl
          rw [hF', AlgEquiv.commutes, AlgEquiv.commutes, hG']
        | ι m =>
          have hF' : HodgeAtoms.VectorGroupScheme.symRestrict F j.unop.le
              (SymmetricAlgebra.ι Γ(T.left, U.unop) Γ(F, U.unop) m) =
              SymmetricAlgebra.ι Γ(T.left, V.unop) Γ(F, V.unop) (F.presheaf.map j m) := by
            simp [HodgeAtoms.VectorGroupScheme.symRestrict]
            rfl
          have hG' : HodgeAtoms.VectorGroupScheme.symRestrict G j.unop.le
              (SymmetricAlgebra.ι Γ(T.left, U.unop) Γ(G, U.unop) (eSec U.unop m)) =
              SymmetricAlgebra.ι Γ(T.left, V.unop) Γ(G, V.unop)
                (G.presheaf.map j (eSec U.unop m)) := by
            simp [HodgeAtoms.VectorGroupScheme.symRestrict]
            rfl
          rw [hF', show φ V.unop (SymmetricAlgebra.ι _ _ _) =
                SymmetricAlgebra.ι _ _ (eSec V.unop _) from SymmetricAlgebra.mapEquiv_ι _ _ _,
            show φ U.unop (SymmetricAlgebra.ι _ _ _) =
                SymmetricAlgebra.ι _ _ (eSec U.unop _) from SymmetricAlgebra.mapEquiv_ι _ _ _,
            hG']
          congr 1
          exact PresheafOfModules.naturality_apply e.hom.val j m
        | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy])
  let eAff : (Scheme.AffineZariskiSite.toOpensFunctor T.left).op ⋙
      HodgeAtoms.VectorGroupScheme.symPresheaf F ≅
      (Scheme.AffineZariskiSite.toOpensFunctor T.left).op ⋙
        HodgeAtoms.VectorGroupScheme.symPresheaf G :=
    Functor.isoWhiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor T.left).op eSym
  have hαβ : Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor T.left).op
      (HodgeAtoms.VectorGroupScheme.symUnit F) ≫ eAff.hom =
      Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor T.left).op
        (HodgeAtoms.VectorGroupScheme.symUnit G) := by
    ext U : 2
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact (φ U.unop.toOpens).commutes r
  exact relativeGluingData_iso_of_natIso eAff hαβ hF

/-- The canonical graded map from the symmetric algebra of the conormal module to the
associated graded algebra is an isomorphism.  On each affine chart of `X`, this is precisely the
canonical map represented by `ConormalComparisonIso`: its value on every degree-one generator is
the corresponding class in the Rees algebra quotient.  These are the affine restrictions of the
natural graded `𝒪_Z`-algebra map, so their isomorphism gives the global assertion. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone"]
theorem HodgeAtoms.smooth_center_normal_cone
    (X Z : Scheme.{0}) (i : Z ⟶ X) (r : ℕ)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : Z ⟶ Spec (.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    [IsClosedImmersion i]
    (hr : 2 ≤ r)
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    ∀ U : X.affineOpens, HodgeAtoms.ConormalComparisonIso (i.ker.ideal U) := by
  classical
  have hprojective : IsProjective fZ := by
    obtain ⟨P⟩ := ‹IsProjective fX›.nonempty_presentation
    have hP : IsClosedImmersion P.immersion := P.isClosedImmersion
    have hclosed : IsClosedImmersion (i ≫ P.immersion) :=
      @IsClosedImmersion.comp _ _ _ _ _ ‹IsClosedImmersion i› hP
    refine ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := i ≫ P.immersion
      isClosedImmersion := hclosed
      immersion_toBase := ?_ }⟩⟩
    calc
      (i ≫ P.immersion) ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (.of ℂ)) =
        i ≫ (P.immersion ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (.of ℂ))) := by
            exact Category.assoc _ _ _
      _ = i ≫ fX := by rw [P.immersion_toBase]
      _ = fZ := hcomp
  obtain ⟨hregular, _⟩ := @HodgeAtoms.smooth_pair_regular_immersion
    X Z i r fX fZ hcomp ‹AlgebraicGeometry.IsIntegral X› ‹AlgebraicGeometry.IsIntegral Z›
    ‹Smooth fX› ‹IsProjective fX› ‹Smooth fZ› hprojective
    ‹IsClosedImmersion i› hr hcodim
  intro U
  exact HodgeAtoms.regular_immersion_conormal_algebra
    fZ fX i hcomp hregular U

end
