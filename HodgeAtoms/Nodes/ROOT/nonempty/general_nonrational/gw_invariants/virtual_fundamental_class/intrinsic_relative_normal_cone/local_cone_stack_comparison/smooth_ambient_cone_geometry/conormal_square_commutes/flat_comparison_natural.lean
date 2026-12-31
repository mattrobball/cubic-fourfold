module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

/-- Applying the inverse and then the forward map of an isomorphism of presheaves of modules
gives back the section. -/
private theorem presheafIsoInvHomApply.{w, v} {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{v}}
    {M N : PresheafOfModules.{w} R} (e : M ≅ N) (T : Cᵒᵖ) (z : N.obj T) :
    e.hom.app T (e.inv.app T z) = z := by
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
    e.inv_hom_id, PresheafOfModules.id_app, CategoryTheory.ConcreteCategory.id_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem rZ_map_mod_app {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens)
    {F G : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1)}
    (f : F ⟶ G)
    (z : F.val.obj (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))) :
    (f.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))) z =
    ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).geometric.R.map
      ((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map f)).hom.app
      (op (AsSmall.equiv.functor.obj U)) z := rfl

set_option cleanup.letToHave false in
private theorem flatNaturalChase
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens)
    (ηP : Sheaf.RingedToposMorphism (SmallRing P) (SmallRing Q))
    (commute : ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R ≅
      ((ε P).comp ηP).geometric.R)
    (ηTypes : Sheaf.moduleDirectImage ηP ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ ηP.geometric.R)
    (εPTypes : Sheaf.moduleDirectImage (ε P) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε P).geometric.R)
    (εQTypes : Sheaf.moduleDirectImage (ε Q) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε Q).geometric.R)
    {M M0 : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {N N0 : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    (g : M0 ⟶ M) (n : N0 ⟶ N)
    {m : M ⟶ (Sheaf.moduleDirectImage ηP).obj N} {m0 : M0 ⟶ (Sheaf.moduleDirectImage ηP).obj N0}
    (hm : g ≫ m = m0 ≫ (Sheaf.moduleDirectImage ηP).map n)
    (x : ((Sheaf.moduleDirectImage (ε P)).obj M).val.obj (op (AsSmall.equiv.functor.obj U)))
    (x0 : ((Sheaf.moduleDirectImage (ε P)).obj M0).val.obj (op (AsSmall.equiv.functor.obj U)))
    (hx : x = ((Sheaf.moduleDirectImage (ε P)).map g).val.app (op (AsSmall.equiv.functor.obj U)) x0) :
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let W := (Opens.map r.base).obj U
    let U' := op (AsSmall.equiv.functor.obj U)
    let TQZ := SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    (rZ.geometric.R.map (εQTypes.inv.app N)).hom.app U'
      ((commute.inv.app (TQ.obj N)).hom.app U'
        (((ε P).geometric.R.map (ηTypes.hom.app N)).hom.app U'
          (((ε P).geometric.R.map (TP.map m)).hom.app U'
            ((εPTypes.hom.app M).hom.app U' x)))) =
    (rZ.geometric.R.map (TQZ.map ((Sheaf.moduleDirectImage (ε Q)).map n))).hom.app U'
      ((rZ.geometric.R.map (εQTypes.inv.app N0)).hom.app U'
        ((commute.inv.app (TQ.obj N0)).hom.app U'
          (((ε P).geometric.R.map (ηTypes.hom.app N0)).hom.app U'
            (((ε P).geometric.R.map (TP.map m0)).hom.app U'
              ((εPTypes.hom.app M0).hom.app U' x0))))) := by
  intro rZ TP TQ W U' TQZ
  let p0 := (εPTypes.hom.app M0).hom.app U' x0
  let p1 := ((ε P).geometric.R.map (TP.map m0)).hom.app U' p0
  let p2 := ((ε P).geometric.R.map (ηTypes.hom.app N0)).hom.app U' p1
  let p3 := (commute.inv.app (TQ.obj N0)).hom.app U' p2
  have S0 : (εPTypes.hom.app M).hom.app U' x =
      ((ε P).geometric.R.map (TP.map g)).hom.app U' p0 := by
    rw [hx]
    exact congrArg (fun f => f.hom.app U' x0) (εPTypes.hom.naturality g)
  have S1 : ((ε P).geometric.R.map (TP.map m)).hom.app U' ((εPTypes.hom.app M).hom.app U' x) =
      ((ε P).geometric.R.map (TP.map ((Sheaf.moduleDirectImage ηP).map n))).hom.app U' p1 := by
    have h1 : TP.map g ≫ TP.map m = TP.map m0 ≫ TP.map ((Sheaf.moduleDirectImage ηP).map n) := by
      rw [← TP.map_comp, ← TP.map_comp, hm]
    have h2 := congrArg (ε P).geometric.R.map h1
    rw [(ε P).geometric.R.map_comp, (ε P).geometric.R.map_comp] at h2
    exact (congrArg (((ε P).geometric.R.map (TP.map m)).hom.app U') S0).trans
      (congrArg (fun f => f.hom.app U' p0) h2)
  have S2 : ((ε P).geometric.R.map (ηTypes.hom.app N)).hom.app U'
        (((ε P).geometric.R.map (TP.map ((Sheaf.moduleDirectImage ηP).map n))).hom.app U' p1) =
      (((ε P).comp ηP).geometric.R.map (TQ.map n)).hom.app U' p2 := by
    have h2 := congrArg (ε P).geometric.R.map (ηTypes.hom.naturality n)
    rw [(ε P).geometric.R.map_comp, (ε P).geometric.R.map_comp] at h2
    exact congrArg (fun f => f.hom.app U' p1) h2
  have S3 : (commute.inv.app (TQ.obj N)).hom.app U'
        ((((ε P).comp ηP).geometric.R.map (TQ.map n)).hom.app U' p2) =
      (rZ.geometric.R.map ((ε Q).geometric.R.map (TQ.map n))).hom.app U' p3 :=
    congrArg (fun f => f.hom.app U' p2) (commute.inv.naturality (TQ.map n))
  have S4 : (rZ.geometric.R.map (εQTypes.inv.app N)).hom.app U'
        ((rZ.geometric.R.map ((ε Q).geometric.R.map (TQ.map n))).hom.app U' p3) =
      (rZ.geometric.R.map (TQZ.map ((Sheaf.moduleDirectImage (ε Q)).map n))).hom.app U'
        ((rZ.geometric.R.map (εQTypes.inv.app N0)).hom.app U' p3) := by
    have h2 := congrArg (rZ.geometric.R.map) (εQTypes.inv.naturality n)
    rw [rZ.geometric.R.map_comp, rZ.geometric.R.map_comp] at h2
    exact congrArg (fun f => f.hom.app U' p3) h2
  exact (congrArg ((rZ.geometric.R.map (εQTypes.inv.app N)).hom.app U')
    ((congrArg ((commute.inv.app (TQ.obj N)).hom.app U')
      ((congrArg (((ε P).geometric.R.map (ηTypes.hom.app N)).hom.app U') S1).trans S2)).trans
        S3)).trans S4

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem flatNaturalFinish
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens)
    (ηP : Sheaf.RingedToposMorphism (SmallRing P) (SmallRing Q))
    (commute : ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R ≅
      ((ε P).comp ηP).geometric.R)
    (ηTypes : Sheaf.moduleDirectImage ηP ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ ηP.geometric.R)
    (εPTypes : Sheaf.moduleDirectImage (ε P) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε P).geometric.R)
    (εQTypes : Sheaf.moduleDirectImage (ε Q) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε Q).geometric.R)
    {M M0 : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {N N0 : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    {A A0 : P.Modules} {B B0 : Q.Modules}
    (a : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj A.val ≅ schemeEtaleZariskiModulePresheaf P M)
    (a0 : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj A0.val ≅ schemeEtaleZariskiModulePresheaf P M0)
    (b : uliftModulePresheaf.{u + 1} Q.ringCatSheaf.obj B.val ≅ schemeEtaleZariskiModulePresheaf Q N)
    (b0 : uliftModulePresheaf.{u + 1} Q.ringCatSheaf.obj B0.val ≅ schemeEtaleZariskiModulePresheaf Q N0)
    (g : M0 ⟶ M) (n : N0 ⟶ N)
    (m : M ⟶ (Sheaf.moduleDirectImage ηP).obj N) (m0 : M0 ⟶ (Sheaf.moduleDirectImage ηP).obj N0)
    (e : (Scheme.Modules.pullback r).obj A ⟶ B) (e0 : (Scheme.Modules.pullback r).obj A0 ⟶ B0)
    (y : A.val.obj (op U)) (y0 : A0.val.obj (op U))
    (z : Γ(B, (Opens.map r.base).obj U)) (z0 : Γ(B0, (Opens.map r.base).obj U)) :
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let W := (Opens.map r.base).obj U
    let U' := op (AsSmall.equiv.functor.obj U)
    (g ≫ m = m0 ≫ (Sheaf.moduleDirectImage ηP).map n) →
    (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
      b.inv.app (op W)
        ((rZ.geometric.R.map (εQTypes.inv.app N)).hom.app U'
          ((commute.inv.app (TQ.obj N)).hom.app U'
            (((ε P).geometric.R.map (ηTypes.hom.app N)).hom.app U'
              (((ε P).geometric.R.map (TP.map m)).hom.app U'
                ((εPTypes.app M).hom.hom.app U' (a.hom.app (op U) (ULift.up y)))))))) →
    (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e0).app U y0) =
      b0.inv.app (op W)
        ((rZ.geometric.R.map (εQTypes.inv.app N0)).hom.app U'
          ((commute.inv.app (TQ.obj N0)).hom.app U'
            (((ε P).geometric.R.map (ηTypes.hom.app N0)).hom.app U'
              (((ε P).geometric.R.map (TP.map m0)).hom.app U'
                ((εPTypes.app M0).hom.hom.app U' (a0.hom.app (op U) (ULift.up y0)))))))) →
    (a.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap g).choose.app (op U) (a0.hom.app (op U) (ULift.up y0))) →
    (b.hom.app (op W) (ULift.up z) =
      (schemeEtaleZariskiModulePresheafMap n).choose.app (op W) (b0.hom.app (op W) (ULift.up z0))) →
    e0.app (r ⁻¹ᵁ U) (r.pullbackSections A0 U y0) = z0 →
    e.app (r ⁻¹ᵁ U) (r.pullbackSections A U y) = z := by
  intro rZ TP TQ W U' hm E E0 hy hz hz0
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply] at hz0 ⊢
  apply ULift.up_inj.mp
  have hx : (a.hom.app (op U) (ULift.up y) :
      ((Sheaf.moduleDirectImage (ε P)).obj M).val.obj U') =
      ((Sheaf.moduleDirectImage (ε P)).map g).val.app U' (a0.hom.app (op U) (ULift.up y0)) :=
    hy.trans ((schemeEtaleZariskiModulePresheafMap g).choose_spec U _)
  have E0' := congrArg (b0.hom.app (op W)) E0
  rw [presheafIsoInvHomApply, hz0] at E0'
  refine E.trans ?_
  refine (congrArg (b.inv.app (op W)) (flatNaturalChase r U ηP commute ηTypes εPTypes εQTypes
    g n hm (a.hom.app (op U) (ULift.up y)) (a0.hom.app (op U) (ULift.up y0)) hx)).trans ?_
  refine (congrArg (b.inv.app (op W)) (rZ_map_mod_app r U ((Sheaf.moduleDirectImage (ε Q)).map n)
    _).symm).trans ?_
  refine (congrArg (b.inv.app (op W)) (congrArg
    (((Sheaf.moduleDirectImage (ε Q)).map n).val.app (op (AsSmall.equiv.functor.obj W)))
      E0'.symm)).trans ?_
  refine (congrArg (b.inv.app (op W)) (hz.trans
    ((schemeEtaleZariskiModulePresheafMap n).choose_spec _ _)).symm).trans ?_
  exact presheafIsoInvHomApply b.symm (op W) (ULift.up z)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem flatChosenSection {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (U : X.Opens) (y : A.val.obj (op U)) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      letI := hLim
      letI := hColim
      let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
      let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
      let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
      let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
        ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
          let W := (Opens.map r.base).obj U
          let eP : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (eP.functor.obj U)
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _
            (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec
            μ).exists.choose)).app U y) =
            b.inv.app (op W)
              ((rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))).hom.app U'
                ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                  (((ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))).hom.app U'
                    (((ε X).geometric.R.map (TX.map m)).hom.app U'
                      ((εXTypes.app ((H₀).obj K)).hom.hom.app U' (a.hom.app (op U) (ULift.up y)))))))) := by
  refine fun hLim hColim => ?_
  have h1 := Subsingleton.elim (flatSchemeDegreeZeroComparison r K L A B a b).choose hLim
  subst h1
  have h2 := Subsingleton.elim
    (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose hColim
  subst h2
  exact flatSchemeDegreeZeroSectionSpec_nested r K L A B a b μ
    (flatSchemeDegreeZeroComparison r K L A B a b).choose
    (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
    ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose
    ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose_spec U y

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The flat degree-zero comparison is natural in the derived map: it commutes with the maps
of Zariski models induced on sections by a commutative square of derived maps. -/
@[blueprint "flat_scheme_degree_zero_comparison_natural"]
theorem flatSchemeDegreeZeroComparisonNatural {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K K0 : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L L0 : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A A0 : X.Modules) (B B0 : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (a0 : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A0.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K0))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (b0 : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B0.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L0))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (μ0 : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K0 ⟶ L0)
    (φ : K0 ⟶ K) (ψ : L0 ⟶ L)
    (hsq : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).map φ ≫ μ = μ0 ≫ ψ)
    (U : X.Opens) (y : A.val.obj (op U)) (y0 : A0.val.obj (op U))
    (z : Γ(B, (Opens.map r.base).obj U)) (z0 : Γ(B0, (Opens.map r.base).obj U))
    (hy : a.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map φ)).choose.app (op U)
        (a0.hom.app (op U) (ULift.up y0)))
    (hz0 : (((flatSchemeDegreeZeroComparison r K0 L0 A0 B0 a0 b0).choose_spec.choose_spec
        μ0).exists.choose).app ((Opens.map r.base).obj U) (r.pullbackSections A0 U y0) = z0)
    (hz : b.hom.app (op ((Opens.map r.base).obj U)) (ULift.up z) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map ψ)).choose.app
        (op ((Opens.map r.base).obj U))
        (b0.hom.app (op ((Opens.map r.base).obj U)) (ULift.up z0))) :
    (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec
        μ).exists.choose).app ((Opens.map r.base).obj U) (r.pullbackSections A U y) = z := by
  have hLim := (flatSchemeDegreeZeroComparison r K L A B a b).choose
  have hColim := (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
  have E := flatChosenSection r K L A B a b μ U y hLim hColim
  have E0 := flatChosenSection r K0 L0 A0 B0 a0 b0 μ0 U y0 hLim hColim
  have h1 := ringedToposTotalLeftPullback_homEquiv_comp_source (SmallRing X) (SmallRing Y)
    (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) hLim hColim φ μ
  have key := flatNaturalFinish r U
    (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))
    (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))))
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X)))
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y)))
    a a0 b b0 ((H₀).map φ) ((H₀).map ψ)
  with_reducible refine key _ _ _ _ y y0 z z0 ?hm E E0 hy hz hz0
  case hm =>
    have hsq' : (Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y)
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map φ ≫ μ = μ0 ≫ ψ := hsq
    refine h1.symm.trans ?_
    rw [hsq', Functor.map_comp, ← Category.assoc]
    exact (Sheaf.modulePullbackDirectImageAdjunction (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).homEquiv_naturality_right _ _

end HodgeAtoms.Stack
