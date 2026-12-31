module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso

/-! # Functoriality of the derived pullback along maps of inverse images

The maps `ringedToposTotalLeftPullbackMapOfEta` compose, send identities to
identities, and for an invertible ringed 2-morphism recover the derived
2-morphism comparison `totalPullbackTwoMorphismComparison`. -/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- The map of module pullbacks induced by a map of inverse images is the identity when the
map of inverse images is. -/
theorem modulePullbackMapOfEta_eq_id {f : RingedToposMorphism R S}
    (η : f.geometric.L ⟶ f.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) ≫
      (conjugateEquiv f.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (h : η = 𝟙 _) : modulePullbackMapOfEta η hη = 𝟙 _ := by
  subst h
  have hD : moduleDirectImageMapOfEta (𝟙 f.geometric.L) hη = 𝟙 (moduleDirectImage f) := by
    apply NatTrans.ext
    funext M
    apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map_injective
    rw [moduleDirectImageMapOfEta_app_underlying, conjugateEquiv_id, NatTrans.id_app,
      NatTrans.id_app, Functor.map_id]
    rfl
  apply (conjugateEquiv (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction R S f)).injective
  rw [modulePullbackMapOfEta_conjugateEquiv_apply, conjugateEquiv_id]
  exact hD

set_option backward.isDefEq.respectTransparency false in
/-- The maps of module pullbacks induced by composable ring-compatible maps of inverse images
compose. -/
theorem modulePullbackMapOfEta_comp {f g h : RingedToposMorphism R S}
    (η : f.geometric.L ⟶ g.geometric.L) (η' : g.geometric.L ⟶ h.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap) ≫
      (conjugateEquiv g.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (hη' : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction h.geometric).homEquiv R S
          h.structureMap) ≫
      (conjugateEquiv h.geometric.adj g.geometric.adj η').app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap)) :
    modulePullbackMapOfEta (η ≫ η') (ringedEtaCompat_comp η η' hη hη') =
      modulePullbackMapOfEta η hη ≫ modulePullbackMapOfEta η' hη' := by
  have hD : moduleDirectImageMapOfEta (η ≫ η') (ringedEtaCompat_comp η η' hη hη') =
      moduleDirectImageMapOfEta η' hη' ≫ moduleDirectImageMapOfEta η hη := by
    apply NatTrans.ext
    funext M
    apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map_injective
    rw [NatTrans.comp_app, Functor.map_comp, moduleDirectImageMapOfEta_app_underlying,
      moduleDirectImageMapOfEta_app_underlying, moduleDirectImageMapOfEta_app_underlying,
      ← conjugateEquiv_comp h.geometric.adj g.geometric.adj f.geometric.adj η' η,
      NatTrans.comp_app]
  apply (conjugateEquiv (modulePullbackDirectImageAdjunction R S h)
    (modulePullbackDirectImageAdjunction R S f)).injective
  rw [← conjugateEquiv_comp (modulePullbackDirectImageAdjunction R S h)
    (modulePullbackDirectImageAdjunction R S g)
    (modulePullbackDirectImageAdjunction R S f),
    modulePullbackMapOfEta_conjugateEquiv_apply,
    modulePullbackMapOfEta_conjugateEquiv_apply,
    modulePullbackMapOfEta_conjugateEquiv_apply]
  exact hD

/-- The map of module pullbacks of the forward direction of an invertible 2-morphism is the
2-morphism comparison of module pullback. -/
theorem modulePullbackTwoIso_hom_eq_mapOfEta {f g : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f g) :
    (modulePullbackTwoIso e).hom =
      modulePullbackMapOfEta e.toGeometricIso.alpha.hom (ringedEtaCompat_iso_hom e) := by
  have hD : (moduleDirectImageTwoIso e).hom =
      moduleDirectImageMapOfEta e.toGeometricIso.alpha.hom (ringedEtaCompat_iso_hom e) := by
    apply NatTrans.ext
    funext M
    let F := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    apply F.map_injective
    have hinv : conjugateEquiv g.geometric.adj f.geometric.adj e.toGeometricIso.alpha.hom =
        e.toGeometricIso.beta.inv := by
      rw [geometricIso_beta_eq_conjugate e.toGeometricIso]; rfl
    have h1 : F.map ((moduleDirectImageTwoIso e).hom.app M) ≫
        F.map ((moduleDirectImageTwoIso e).inv.app M) = 𝟙 _ := by
      rw [← F.map_comp, Iso.hom_inv_id_app, F.map_id]
    have h2 : F.map ((moduleDirectImageTwoIso e).inv.app M) =
        e.toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M) :=
      moduleDirectImageTwoIso_inv_app_underlying e M
    have h3 : F.map ((moduleDirectImageMapOfEta e.toGeometricIso.alpha.hom
        (ringedEtaCompat_iso_hom e)).app M) =
        e.toGeometricIso.beta.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M) := by
      rw [← hinv]; exact moduleDirectImageMapOfEta_app_underlying _ _ M
    have h4 : F.map ((moduleDirectImageTwoIso e).hom.app M) =
        e.toGeometricIso.beta.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M) := by
      refine (Category.comp_id _).symm.trans ?_
      refine (congrArg (F.map ((moduleDirectImageTwoIso e).hom.app M) ≫ ·)
        (e.toGeometricIso.beta.hom_inv_id_app _).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun u => (F.map ((moduleDirectImageTwoIso e).hom.app M) ≫ u) ≫
        e.toGeometricIso.beta.inv.app _) h2.symm).trans ?_
      exact (congrArg (· ≫ e.toGeometricIso.beta.inv.app _) h1).trans (Category.id_comp _)
    exact h4.trans h3.symm
  rw [modulePullbackTwoIso_def]
  change (conjugateEquiv (modulePullbackDirectImageAdjunction R S g)
      (modulePullbackDirectImageAdjunction R S f)).symm (moduleDirectImageTwoIso e).hom = _
  apply (conjugateEquiv (modulePullbackDirectImageAdjunction R S g)
    (modulePullbackDirectImageAdjunction R S f)).injective
  rw [Equiv.apply_symm_apply, modulePullbackMapOfEta_conjugateEquiv_apply]
  exact hD

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

set_option backward.isDefEq.respectTransparency false in
/-- Maps into a total left derived pullback are determined by their composites with the
derived counit on cochain complexes. -/
theorem ringedToposTotalLeftPullback_hom_ext (f : RingedToposMorphism R S)
    {G : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)) ⥤
      DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (a b : G ⟶ ringedToposTotalLeftPullback R S f) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    (∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      a.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj X) =
      b.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj X)) →
    a = b := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  intro h
  haveI : (ringedToposTotalLeftPullback R S f).IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    inferInstanceAs ((((modulePullback R S f).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ))).IsLeftDerivedFunctor
      (Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)))
  refine Functor.leftDerived_ext (ringedToposTotalLeftPullback R S f)
    (Functor.totalLeftDerivedCounit
        ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ)) G a b ?_
  apply NatTrans.ext
  funext Y
  exact h Y.as

set_option backward.isDefEq.respectTransparency false in
/-- The derived pullback map of an identity map of inverse images is the identity. -/
theorem ringedToposTotalLeftPullbackMapOfEta_eq_id {f : RingedToposMorphism R S}
    (η : f.geometric.L ⟶ f.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) ≫
      (conjugateEquiv f.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (h : η = 𝟙 _) : ringedToposTotalLeftPullbackMapOfEta η hη = 𝟙 _ := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  refine ringedToposTotalLeftPullback_hom_ext f _ _ (fun X => ?_)
  have hfac := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac η hη)
    ((HomotopyCategory.quotient _ _).obj X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hfac
  rw [hfac, NatTrans.id_app, Category.id_comp]
  have hid : ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ)).app
      ((HomotopyCategory.quotient _ _).obj X) = 𝟙 _ := by
    rw [modulePullbackMapOfEta_eq_id η hη h]
    change (HomotopyCategory.quotient _ _).map _ = _
    refine (congrArg _ ?_).trans ((HomotopyCategory.quotient _ _).map_id _)
    ext n : 1
    rfl
  rw [hid, Functor.map_id]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The derived pullback maps induced by composable ring-compatible maps of inverse images
compose. -/
theorem ringedToposTotalLeftPullbackMapOfEta_comp {f g h : RingedToposMorphism R S}
    (η : f.geometric.L ⟶ g.geometric.L) (η' : g.geometric.L ⟶ h.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap) ≫
      (conjugateEquiv g.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (hη' : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction h.geometric).homEquiv R S
          h.structureMap) ≫
      (conjugateEquiv h.geometric.adj g.geometric.adj η').app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap)) :
    ringedToposTotalLeftPullbackMapOfEta η hη ≫
        ringedToposTotalLeftPullbackMapOfEta η' hη' =
      ringedToposTotalLeftPullbackMapOfEta (η ≫ η')
        (ringedEtaCompat_comp η η' hη hη') := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  letI : (modulePullback R S h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S h).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose_spec.2
  letI : ((modulePullback R S h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S h).choose_spec.2
  refine ringedToposTotalLeftPullback_hom_ext h _ _ (fun X => ?_)
  have h₁ := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac η hη)
    ((HomotopyCategory.quotient _ _).obj X)
  have h₂ := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac η' hη')
    ((HomotopyCategory.quotient _ _).obj X)
  have h₃ := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac (η ≫ η')
    (ringedEtaCompat_comp η η' hη hη')) ((HomotopyCategory.quotient _ _).obj X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h₁ h₂ h₃
  rw [h₃, NatTrans.comp_app, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc,
    ← Functor.map_comp]
  have hcomp : ((modulePullbackMapOfEta (η ≫ η')
      (ringedEtaCompat_comp η η' hη hη')).mapHomotopyCategory (ComplexShape.up ℤ)).app
      ((HomotopyCategory.quotient _ _).obj X) =
      ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ)).app
        ((HomotopyCategory.quotient _ _).obj X) ≫
      ((modulePullbackMapOfEta η' hη').mapHomotopyCategory (ComplexShape.up ℤ)).app
        ((HomotopyCategory.quotient _ _).obj X) := by
    rw [modulePullbackMapOfEta_comp η η' hη hη']
    change (HomotopyCategory.quotient _ _).map _ =
      (HomotopyCategory.quotient _ _).map _ ≫ (HomotopyCategory.quotient _ _).map _
    refine (congrArg _ ?_).trans ((HomotopyCategory.quotient _ _).map_comp _ _)
    ext n : 1
    rfl
  rw [hcomp]

set_option backward.isDefEq.respectTransparency false in
/-- The derived 2-morphism comparison is the derived pullback map of the forward direction of
the invertible 2-morphism. -/
theorem totalPullbackTwoMorphismComparison_hom_eq_mapOfEta {f g : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f g) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback R S g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S g).choose_spec.2
    (totalPullbackTwoMorphismComparison e).hom =
      ringedToposTotalLeftPullbackMapOfEta e.toGeometricIso.alpha.hom
        (ringedEtaCompat_iso_hom e) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose_spec.2
  refine ringedToposTotalLeftPullback_hom_ext g _ _ (fun X => ?_)
  have h₁ := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac
    e.toGeometricIso.alpha.hom (ringedEtaCompat_iso_hom e))
    ((HomotopyCategory.quotient _ _).obj X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h₁
  rw [h₁, totalPullbackTwoMorphismComparison_hom_app_counit e X]
  congr 2
  change (HomotopyCategory.quotient _ _).map _ = (HomotopyCategory.quotient _ _).map _
  refine congrArg _ ?_
  ext n : 1
  change (modulePullbackTwoIso e).hom.app (X.X n) =
    (modulePullbackMapOfEta e.toGeometricIso.alpha.hom (ringedEtaCompat_iso_hom e)).app (X.X n)
  rw [modulePullbackTwoIso_hom_eq_mapOfEta e]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the derived 2-morphism comparison is the derived pullback map of the
inverse direction of the invertible 2-morphism. -/
theorem totalPullbackTwoMorphismComparison_inv_eq_mapOfEta {f g : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f g) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback R S g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S g).choose_spec.2
    (totalPullbackTwoMorphismComparison e).inv =
      ringedToposTotalLeftPullbackMapOfEta e.toGeometricIso.alpha.inv
        (ringedEtaCompat_iso_inv e) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S g).choose_spec.2
  refine Iso.inv_ext ?_
  rw [totalPullbackTwoMorphismComparison_hom_eq_mapOfEta e,
    ringedToposTotalLeftPullbackMapOfEta_comp]
  exact ringedToposTotalLeftPullbackMapOfEta_eq_id _ _ e.toGeometricIso.alpha.hom_inv_id

end CategoryTheory.Sheaf
