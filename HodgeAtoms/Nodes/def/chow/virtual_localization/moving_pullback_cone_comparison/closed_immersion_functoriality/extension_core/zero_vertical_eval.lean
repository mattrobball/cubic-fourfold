module
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.pullback_transport_apply
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)
local notation "value" j:arg T:arg u:arg x:arg =>
  normalConeSectionValue j T u (Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv ⊤
    (Scheme.Hom.pullbackSections j (Scheme.Hom.ker j).sheaf ⊤
      ((Scheme.Hom.ker j).sectionMk (Subtype.val x)
        ((Scheme.IdealSheafData.sections_eq_ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩).ge
          ((pow_one (IT j)).le (Subtype.property x))))))
open TauCeti.SheafOfModules (ringCatSheaf)

open MonoidalCategory
namespace ZeroVertEval
noncomputable section
variable {M : StackInGroupoids.{0}} (Q : StackFiniteLocallyFreeModule M)
    {x y : M.toSchPseudofunctor.CoGrothendieck}

abbrev O (x : M.toSchPseudofunctor.CoGrothendieck) :=
  (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor M.isGroupoid)).obj.obj (op x)

def coord (x : M.toSchPseudofunctor.CoGrothendieck) :
      Γ((Q.pullback x).obj, ⊤) ≃ Q.carrier.val.obj (op x) :=
    { toFun := fun s => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)
      invFun := fun t => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤
        ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t)
      left_inv := by
        intro s
        have h := congrArg (fun a => a.app (op (Over.mk (𝟙 x)))
          (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)) (Q.pullbackIso x).inv_hom_id
        exact (congrArg (fun z => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤ z) h).trans
          (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s)
            ((Scheme.Modules.pullbackId x.base).inv_hom_id_app _))
      right_inv := by
        intro t
        have h := congrArg (fun a => Scheme.Modules.Hom.app a ⊤
          ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t))
            ((Scheme.Modules.pullbackId x.base).hom_inv_id_app (Q.pullback x).obj)
        exact (congrArg (fun z => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) z) h).trans
          (congrArg (fun a => a.app (op (Over.mk (𝟙 x))) t) (Q.pullbackIso x).hom_inv_id) }

abbrev ev (x : M.toSchPseudofunctor.CoGrothendieck) (u : Q.carrier.val.obj (op x)) :=
  verticalEvaluation (Q.pullback x) ((coord Q x).symm u)

abbrev tr (m : y ⟶ x) :=
  dualPullbackIsoOfIso m.base _ _ (stackFiniteLocallyFree_trans Q m)

abbrev dual (m : y ⟶ x) (θ : Γ((Q.pullback x).dual.obj, ⊤)) :=
  (tr Q m).hom.app ⊤ (Scheme.Hom.pullbackSections m.base (Q.pullback x).dual.obj ⊤ θ)

theorem restrict (m : y ⟶ x) (θ : Γ((Q.pullback x).dual.obj, ⊤))
    (u : Q.carrier.val.obj (op x)) :
    (ev Q y (Q.carrier.val.map m.op u)).app ⊤ (dual Q m θ) =
      m.base.appTop ((ev Q x u).app ⊤ θ) := by
  have h := verticalEvaluation_baseChange m.base _ _ (stackFiniteLocallyFree_trans Q m)
    ((coord Q x).symm u) ((coord Q y).symm (Q.carrier.val.map m.op u)) (by
      apply (coord Q y).injective
      rw [Equiv.apply_symm_apply]
      refine (stackFiniteLocallyFree_carrierProjection_naturality Q m.op _).trans ?_
      change Q.carrier.val.map m.op (coord Q x ((coord Q x).symm u)) = _
      rw [Equiv.apply_symm_apply])
  refine (congrArg (fun k => Scheme.Modules.Hom.app k ⊤
    (Scheme.Hom.pullbackSections m.base (Q.pullback x).dual.obj ⊤ θ)) h.symm).trans ?_
  refine (congrArg (fun z => (Scheme.Modules.pullbackObjUnitIso m.base).hom.app ⊤ z)
    (Scheme.Hom.pullbackSections_naturality m.base _ ⊤ (ev Q x u) θ)).trans ?_
  have h1 := pullbackObjUnitIso_hom_app_pullbackSections m.base ⊤ ((ev Q x u).app ⊤ θ)
  rw [Scheme.Hom.appLE_eq_app] at h1
  exact h1

theorem linear {ι : Type} [Fintype ι] (θ : Γ((Q.pullback x).dual.obj, ⊤))
    (c : ι → O x) (u : ι → Q.carrier.val.obj (op x)) :
    (ev Q x (∑ i, c i • u i)).app ⊤ θ =
      ∑ i, (show Γ(x.base, ⊤) from c i) • (ev Q x (u i)).app ⊤ θ := by
  let V := Q.pullback x
  let L := (ρ_ V.obj).inv ≫ MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ x.base.Modules)
    (Y := 𝟙_ x.base.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ)
  let e := (Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))
  let k := ((Scheme.Modules.pullbackId x.base).hom.app V.obj ≫ L).val.app (op ⊤)
  have h (w : Q.carrier.val.obj (op x)) : (ev Q x w).app ⊤ θ = k (e w) :=
    verticalEvaluation_apply V _ θ
  simp only [h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact map_smul k.hom (show Γ(x.base, ⊤) from c i) (show Γ((Scheme.Modules.pullback (𝟙 x.base)).obj V.obj, ⊤) from e (u i))

theorem chart (l : y ⟶ x) (t : Over.mk l.base ⟶ (MorphismProperty.Over.forget _ _ x.base).obj
      ((totalSpaceScheme x.base).obj (Q.pullback x))) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent x.base).obj (Q.pullback x).dual)
      (Over.mk l.base) t = (tr Q l).hom ≫ ev Q y (bundleChartSection Q l t) := by
  let V := Q.pullback x
  let E := stackFiniteLocallyFree_trans Q l
  let h := FiniteLocallyFreeSheaf.pullback_obj_obj l.base V
  let p := eqToHom h.symm ≫ E.hom.hom
  let s := totalSpaceHomEquiv V (Over.mk l.base) t
  have hp : E.hom.hom ≫ E.inv.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, E.hom_inv_id]
    rfl
  have hs : (Scheme.Modules.unitHomEquivTop (Q.pullback y).obj).symm
      ((coord Q y).symm (bundleChartSection Q l t)) = s ≫ p := by
    apply (Scheme.Modules.unitHomEquivTop _).symm_apply_eq.mpr
    rw [Scheme.Modules.unitHomEquivTop_comp]
    have ht := stackFiniteLocallyFree_transApp_top_slice Q l
    have hc : (eqToHom h.symm ≫ eqToHom h : _ ⟶ _) = 𝟙 _ := by simp
    let z := Scheme.Modules.unitHomEquivTop _ s
    have hv := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ z) hc
    change _ = (stackFiniteLocallyFree_trans Q l).hom.hom.val.app (op ⊤)
      ((eqToHom h.symm).val.app (op ⊤) z)
    rw [ht]
    have hb := (bundleChartSection_eq_iff Q l t _).mp (rfl : bundleChartSection Q l t = _)
    have hb' : (Q.pullbackIso x).hom.app (op (Over.mk l)) (bundleChartSection Q l t) = z :=
      (Equiv.symm_apply_eq _).mp ((Equiv.symm_apply_eq _).mp hb)
    have hz : bundleChartSection Q l t = (Q.pullbackIso x).inv.app (op (Over.mk l)) z := by
      rw [← hb']
      exact (congrArg (fun k => k.app (op (Over.mk l)) (bundleChartSection Q l t))
        (Q.pullbackIso x).hom_inv_id).symm
    rw [hz]
    exact congrArg (fun w => ((Scheme.Modules.pullbackId y.base).hom.app (Q.pullback y).obj).app ⊤
      ((Q.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
        ((Q.pullbackIso x).inv.app (op (Over.mk l)) w))) hv.symm
  have ht := totalSpaceHomEquiv_symm_apply V (Over.mk l.base) s
  unfold s at ht
  rw [Equiv.symm_apply_apply] at ht
  refine ((Equiv.eq_symm_apply _).mp ht).trans ?_
  have hv := verticalTransportEvaluation h E.hom.hom E.inv.hom hp s
  have he := verticalUnitEvaluation s (𝟙 ((ihom _).obj (𝟙_ y.base.Modules)))
  rw [Category.id_comp, MonoidalClosed.uncurry_eq] at he
  simp only [whiskerLeft_id, Category.id_comp] at he
  unfold tr ev verticalEvaluation
  rw [hs, dualPullbackIsoOfIso_hom, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  erw [← he, hv]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl
end
end ZeroVertEval

namespace ZeroVertEval

theorem test {M : StackInGroupoids.{0}} (Q : StackFiniteLocallyFreeModule M)
    {x y z : M.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] [IsAffine y.base]
    (l : y ⟶ z) (m : z ⟶ x)
    (p q : (Scheme.Modules.pullback l.base).obj (Q.pullback z).dual.obj ⟶ 𝟙_ y.base.Modules)
    (h : ∀ θ : Γ((Q.pullback x).dual.obj, ⊤),
      p.app ⊤ (Scheme.Hom.pullbackSections l.base _ ⊤ (dual Q m θ)) =
      q.app ⊤ (Scheme.Hom.pullbackSections l.base _ ⊤ (dual Q m θ))) : p = q := by
  apply (cancel_epi ((Scheme.Modules.pullback l.base).map (tr Q m).hom)).mp
  apply (cancel_epi ((Scheme.Modules.pullbackComp l.base m.base).inv.app (Q.pullback x).dual.obj)).mp
  let k := l.base ≫ m.base
  let : (Q.pullback x).dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent x.base).obj (Q.pullback x).dual).property
  let := Stacks.Modules.isQuasicoherent_pushforward_of_isAffine k
    (𝟙_ y.base.Modules) (by infer_instance)
  apply ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _).injective
  apply Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_top
  intro θ
  rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  unfold k
  rw [Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections,
    Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections]
  exact h θ

theorem comp {X Y Z : Scheme.{0}} {k : X ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} (hk : k = f ≫ g)
    {V : Z.Modules} {L : Y.Modules} (q : (Scheme.Modules.pullback g).obj V ⟶ L)
    (φ : (Scheme.Modules.pullback f).obj L ⟶ 𝟙_ X.Modules) (θ : Γ(V, ⊤)) :
    ((Scheme.Modules.pullbackCongr hk).hom.app V ≫ (Scheme.Modules.pullbackComp f g).inv.app V ≫
      (Scheme.Modules.pullback f).map q ≫ φ).app ⊤ (Scheme.Hom.pullbackSections k V ⊤ θ) =
    φ.app ⊤ (Scheme.Hom.pullbackSections f L ⊤ (q.app ⊤ (Scheme.Hom.pullbackSections g V ⊤ θ))) := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections f g q φ ⊤ θ

theorem addClass {X W P : Scheme.{0}} [IsAffine P] (a : W ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion a] (f : X ⟶ W)
    (d : Over.mk f ⟶ Over.mk a.normalConeToBase)
    {ι : Type} [Fintype ι] (α : ι → ↥((IT a)^1)) (r : ι → Γ(P, ⊤)) :
    let φ := relativeSpecSymmetricAlgebraPullbackHomEquiv a.conormal (Over.mk f)
      (d ≫ (MorphismProperty.Over.forget _ _ W).map a.normalConeToNormalSheafOver)
    ∃ w : Γ(a.ker.sheaf, ⊤), a.ker.sheafι.app ⊤ w = ∑ i, (α i).val * r i ∧
      φ.app ⊤ (Scheme.Hom.pullbackSections f _ ⊤ (Scheme.Modules.Hom.app a.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections a _ ⊤ w))) =
          ∑ i, (show Γ(X, ⊤) from value a (Over.mk f) d (α i)) * (f ≫ a).appTop (r i) := by
  intro φ
  let w (i : ι) := a.ker.sectionMk (α i).val ((Scheme.IdealSheafData.sections_eq_ideal a.ker
    ⟨⊤, isAffineOpen_top _⟩).ge ((pow_one (IT a)).le (α i).property))
  refine ⟨∑ i, r i • w i, ?_, ?_⟩
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact (map_smul (a.ker.sheafι.val.app (op ⊤)).hom (r i) (w i)).trans
      (congrArg (fun z : Γ(P, ⊤) => r i * z) (a.ker.sheafι_app_sectionMk _ _))
  · simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    simp only [normalConeSectionValue_def, conePointSectionValue_eq]
    have h := map_smulₛₗ (Scheme.Hom.pullbackSections a a.ker.sheaf ⊤) (r i) (w i)
    rw [h]
    erw [map_smul (a.conormalObjIsoPullbackKer.inv.val.app (op ⊤)).hom,
      map_smulₛₗ (Scheme.Hom.pullbackSections f a.conormal.obj ⊤),
      map_smul (φ.val.app (op ⊤)).hom]
    rfl
end ZeroVertEval
open ZeroVertEval
public theorem coneSpecialization_zeroVertical {M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
    [IsAffine C.T] [IsAffine C.u.base]
    {σ : Type} [Fintype σ]
    {W : Scheme.{0}} (a : W ⟶ C.T) [AlgebraicGeometry.IsClosedImmersion a]
    (g : W ⟶ C.u.base) (sq : a ≫ 𝟙 C.T = g ≫ C.immersion)
    (y : M.toSchPseudofunctor.CoGrothendieck) [IsAffine y.base]
    (f : y.base ⟶ W) (l : y ⟶ C.u) (hl : l.base = f ≫ g)
    (d : Over.mk f ⟶ Over.mk a.normalConeToBase) :
    let x := (map D.proj).obj (schemePointObject C.t)
    let e := (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    let m : C.u ⟶ x := eqToHom (Functor.congr_obj e C.u).symm ≫ (map D.proj).map C.arrow
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor M.isGroupoid)).obj.obj
    ∀ (u : σ → Q.carrier.val.obj (op x)) (α : σ → ↥((IT a)^1)),
    (∀ i, C.immersion.appTop (α i).val = 0) →
    D.universal.1 (op (schemePointObject C.t)) = ∑ i, (show O (op x) from (α i).val) • u i →
    let q := (Scheme.Modules.pullback g).map (ξ.map C hC) ≫ conormalSquareMap sq
    let φ := relativeSpecSymmetricAlgebraPullbackHomEquiv a.conormal (Over.mk f)
      (d ≫ (MorphismProperty.Over.forget _ _ W).map a.normalConeToNormalSheafOver)
    let ψ := (Scheme.Modules.pullbackComp f g).inv.app (Q.pullback C.u).dual.obj ≫
      (Scheme.Modules.pullback f).map q ≫ φ
    ∀ t : Over.mk l.base ⟶ (MorphismProperty.Over.forget _ _ C.u.base).obj
          ((totalSpaceScheme C.u.base).obj (Q.pullback C.u)),
      relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent C.u.base).obj (Q.pullback C.u).dual)
        (Over.mk l.base) t =
        (Scheme.Modules.pullbackCongr hl).hom.app (Q.pullback C.u).dual.obj ≫ ψ →
      bundleChartSection Q l t = ∑ i, (show O (op y) from value a (Over.mk f) d (α i)) •
        Q.carrier.val.map (l ≫ m).op (u i) := by
  intro x e m O u α _ hu q φ ψ t ht
  rw [bundleChartSection_eq_iff, totalSpaceHomEquiv_symm_apply]
  let c := fun i => (show O (op y) from value a (Over.mk f) d (α i))
  let v := fun i => Q.carrier.val.map (l ≫ m).op (u i)
  let b := (totalSpaceHomEquiv (Q.pullback C.u) (Over.mk l.base)).symm
    ((Scheme.Modules.unitHomEquivTop _).symm
      (((Q.pullbackIso C.u).hom.app (op (Over.mk l))).hom (∑ i, c i • v i)))
  have hb : bundleChartSection Q l b = ∑ i, c i • v i :=
    (bundleChartSection_eq_iff Q l b _).mpr rfl
  rw [← totalSpaceHomEquiv_symm_apply]
  change b = t
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent C.u.base).obj (Q.pullback C.u).dual)
    (Over.mk l.base)).injective
  rw [ht, chart Q l b, hb]
  have : IsAffine x.base := inferInstanceAs (IsAffine C.T)
  apply test Q l m
  intro θ
  refine Eq.trans (show (ev Q y (∑ i, c i • v i)).app ⊤ (dual Q l (dual Q m θ)) = _
    from linear Q _ c v) ?_
  refine Eq.trans ?_ (comp hl q φ (dual Q m θ)).symm
  let r : σ → Γ(C.T, ⊤) := fun i => (ev Q x (u i)).app ⊤ θ
  obtain ⟨w,hw,hw'⟩ := addClass a f d α r
  obtain ⟨s,hs,hs'⟩ := hξ.apply C hC θ
  have hsum : C.immersion.ker.sheafι.app ⊤ s = ∑ i, (α i).val * r i := by
    refine hs.trans ?_
    refine (verticalEvaluation_apply (Q.pullback x) (verticalSection D (schemePointObject C.t)) θ).symm.trans ?_
    change (ev Q x (show Q.carrier.val.obj (op x) from D.universal.1 (op (schemePointObject C.t)))).app ⊤ θ = _
    rw [hu]
    exact linear Q θ (fun i => (show O (op x) from (α i).val)) u
  have eq := conormalSquareMap_app_class sq ⊤ ⊤ le_top s w
    (by
      have er : Scheme.Hom.appLE (𝟙 C.T) ⊤ ⊤ le_top = Scheme.Hom.app (𝟙 C.T) ⊤ := Scheme.Hom.appLE_eq_app (𝟙 C.T) (U := ⊤)
      rw [er]
      change _ = (Scheme.Hom.app (𝟙 C.T) ⊤) (C.immersion.ker.sheafι.app ⊤ s)
      rw [Scheme.Hom.id_app]
      exact hw.trans hsum.symm) le_top
  have hq : q.app ⊤ (Scheme.Hom.pullbackSections g _ ⊤ (dual Q m θ)) =
      Scheme.Modules.Hom.app a.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections a _ ⊤ w) := by
    refine (congrArg (fun z => (conormalSquareMap sq).app ⊤ z)
      (Scheme.Hom.pullbackSections_naturality g _ ⊤ (ξ.map C hC) (dual Q m θ))).trans ?_
    erw [hs', eq, Scheme.Hom.pullbackSectionsLE_top]
    rfl
  rw [hq]
  refine Eq.trans ?_ hw'.symm
  have hm : m.base = C.immersion := verticalChartArrow_base D C
  have hk : f ≫ a = l.base ≫ m.base := by
    rw [hm, hl, Category.assoc, ← sq, Category.comp_id]
  apply Finset.sum_congr rfl
  intro i _
  have hi : v i = Q.carrier.val.map l.op (Q.carrier.val.map m.op (u i)) := by
    exact congrArg (fun k => k (u i)) (Q.carrier.val.presheaf.map_comp m.op l.op)
  rw [hi, restrict, restrict, hk]
  rfl
end HodgeAtoms
