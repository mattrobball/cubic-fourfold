module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_pushforward_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import StacksFrontier.CategoryTheory.Adjunction.MateTransportedAdjunctions
import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLift
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjPoint.ZariskiBaseChangeModule
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SectionwiseLocallyQuasiIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LargeModuleUniverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor


public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The presheaf-of-rings map on the lifted Zariski sites induced by `g`: on sections it is
the universe lift of the structure-sheaf map of `g`. -/
private def zariskiLiftedPresheafRingMap {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj ⟶
      ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op ⋙
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj) where
  app U := RingCat.ofHom
    ((g.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom.ulift)
  naturality := by
    intro U V a
    ext ⟨s⟩
    exact congrArg ULift.up
      (ConcreteCategory.congr_hom
        (g.toLRSHom.c.naturality (AsSmall.equiv.inverse.op.map a)) s)

private theorem zariskiLiftedPresheafRingMap_app {T' T : Scheme.{u}} (g : T' ⟶ T)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj.obj U) :
    (zariskiLiftedPresheafRingMap g).app U r =
      ULift.up ((g.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down) := by
  obtain ⟨s⟩ := r
  rfl

/-- The sectionwise universe lift of a presheaf of modules on the native Zariski site,
as a presheaf of modules on the lifted Zariski site. -/
private noncomputable def zariskiPresheafULift (T : Scheme.{u}) :
    PresheafOfModules.{u} T.ringCatSheaf.obj ⥤
      PresheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj := by
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  letI (P : PresheafOfModules.{u} T.ringCatSheaf.obj)
      (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) :
      Module (R.obj.obj U)
        ((e.inverse.op ⋙ P.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).obj U) := by
    change Module (ULift.{u + 1} (T.ringCatSheaf.obj.obj (e.inverse.op.obj U)))
      (ULift.{u + 1} (P.obj (e.inverse.op.obj U)))
    exact Module.compHom _ ULift.ringEquiv.toRingHom
  exact
    { obj := fun P => PresheafOfModules.ofPresheaf
        (e.inverse.op ⋙ P.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
        (fun {U V} a r m => by
          let r₀ : T.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
          let m₀ : P.obj (e.inverse.op.obj U) := m.down
          change ULift.up (P.map (e.inverse.op.map a) (r₀ • m₀)) =
            ULift.up (T.ringCatSheaf.obj.map (e.inverse.op.map a) r₀ •
              P.map (e.inverse.op.map a) m₀)
          exact congrArg ULift.up ((P.map (e.inverse.op.map a)).hom.map_smul r₀ m₀))
      map := fun {P Q} h => PresheafOfModules.homMk
        (Functor.whiskerLeft e.inverse.op
          (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map h)
            AddCommGrpCat.uliftFunctor.{u + 1, u}))
        (fun U r m => by
          let r₀ : T.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
          let m₀ : P.obj (e.inverse.op.obj U) := m.down
          change ULift.up (h.app (e.inverse.op.obj U) (r₀ • m₀)) =
            ULift.up (r₀ • h.app (e.inverse.op.obj U) m₀)
          exact congrArg ULift.up ((h.app (e.inverse.op.obj U)).hom.map_smul r₀ m₀))
      map_id := by intros; ext U m; rfl
      map_comp := by intros; ext U m; rfl }

/-- A morphism of presheaves under the sectionwise universe lift acts as the universe
lift of its sections. -/
private theorem zariskiPresheafULift_map_apply {T : Scheme.{u}}
    {P Q : PresheafOfModules.{u} T.ringCatSheaf.obj} (f : P ⟶ Q)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : P.obj (Opposite.op (AsSmall.down.obj U.unop))) :
    ((zariskiPresheafULift T).map f).app U (ULift.up x) =
      ULift.up (f.app (Opposite.op (AsSmall.down.obj U.unop)) x) := rfl

/-- Restriction in the sectionwise universe lift is the universe lift of restriction. -/
private theorem zariskiPresheafULift_map_obj_apply {T : Scheme.{u}}
    {P : PresheafOfModules.{u} T.ringCatSheaf.obj}
    {U V : (AsSmall.{u + 1} T.Opens)ᵒᵖ} (a : U ⟶ V)
    (x : P.obj (Opposite.op (AsSmall.down.obj U.unop))) :
    ((zariskiPresheafULift T).obj P).map a (ULift.up x) =
      ULift.up (P.map (AsSmall.equiv.inverse.map a.unop).op x) := rfl

/-- The sectionwise universe lift of the underlying presheaf of a native module is its
native presheaf lift. -/
private theorem zariskiPresheafULift_obj_val {T : Scheme.{u}} (M : T.Modules) :
    (zariskiPresheafULift T).obj M.val = (nativeZariskiPresheafLift T).obj M := rfl

/-- The presheaf of abelian groups underlying a morphism under the sectionwise universe
lift is the whisker of the underlying morphism. -/
private theorem toPresheaf_map_zariskiPresheafULift_map {T : Scheme.{u}}
    {P Q : PresheafOfModules.{u} T.ringCatSheaf.obj} (f : P ⟶ Q) :
    (PresheafOfModules.toPresheaf _).map ((zariskiPresheafULift T).map f) =
      Functor.whiskerLeft AsSmall.equiv.inverse.op
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map f)
          AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  ext U x
  obtain ⟨x0⟩ := x
  rfl

/-- The sectionwise universe lift commutes with presheaf pushforward along a scheme
morphism: both sides have the universe-lifted sections of the original presheaf at
the inverse-image open. -/
private noncomputable def zariskiULiftPushforwardIso {T' T : Scheme.{u}} (g : T' ⟶ T) :
    PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom ⋙ zariskiPresheafULift T ≅
      zariskiPresheafULift T' ⋙
        PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g) :=
  NatIso.ofComponents (fun P => PresheafOfModules.isoMk (fun U =>
    ModuleCat.isoMk (Iso.refl _) (by
      intro r
      ext x
      obtain ⟨r0⟩ := r
      obtain ⟨x0⟩ := x
      rfl))
    (by
      intro U V a
      ext x
      obtain ⟨x0⟩ := x
      rfl))

/-- The comparison between pulling back the sectionwise universe lift along the lifted
presheaf ring map and lifting the native presheaf pullback: the mate of
`zariskiULiftPushforwardIso`. -/
private noncomputable def zariskiPresheafULift_delta {T' T : Scheme.{u}} (g : T' ⟶ T) :
    zariskiPresheafULift T ⋙
        PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g) ⟶
      PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom ⋙ zariskiPresheafULift T' :=
  (CategoryTheory.mateEquiv (G := zariskiPresheafULift T) (H := zariskiPresheafULift T')
    (PresheafOfModules.pullbackPushforwardAdjunction.{u} g.toRingCatSheafHom.hom)
    (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (zariskiLiftedPresheafRingMap g))).symm (zariskiULiftPushforwardIso g).hom

/-- The forward functor of the canonical equivalence between presheaves of modules (in
universe `u + 1`) on the native Zariski site of `X` and on the lifted Zariski site of `X`. -/
private noncomputable def zariskiPresheafEquivFunctor (X : Scheme.{u}) :
    PresheafOfModules.{u + 1} X.ringCatSheaf.obj ⥤
      PresheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj := by
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  letI (Q : PresheafOfModules.{u + 1} X.ringCatSheaf.obj)
      (U : (AsSmall.{u + 1} X.Opens)ᵒᵖ) :
      Module (R.obj.obj U) ((e.inverse.op ⋙ Q.presheaf).obj U) := by
    change Module (ULift.{u + 1} (X.ringCatSheaf.obj.obj (e.inverse.op.obj U)))
      (Q.obj (e.inverse.op.obj U))
    exact Module.compHom _ ULift.ringEquiv.toRingHom
  exact
    { obj := fun Q => PresheafOfModules.ofPresheaf (e.inverse.op ⋙ Q.presheaf)
        (fun {U V} a r m => by
          let r₀ : X.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
          let m₀ : Q.obj (e.inverse.op.obj U) := m
          change Q.map (e.inverse.op.map a) (r₀ • m₀) =
            X.ringCatSheaf.obj.map (e.inverse.op.map a) r₀ • Q.map (e.inverse.op.map a) m₀
          exact (Q.map (e.inverse.op.map a)).hom.map_smul r₀ m₀)
      map := fun {P Q} h => PresheafOfModules.homMk
        (Functor.whiskerLeft e.inverse.op ((PresheafOfModules.toPresheaf _).map h))
        (fun U r m => by
          let r₀ : X.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
          let m₀ : P.obj (e.inverse.op.obj U) := m
          change h.app (e.inverse.op.obj U) (r₀ • m₀) = r₀ • h.app (e.inverse.op.obj U) m₀
          exact (h.app (e.inverse.op.obj U)).hom.map_smul r₀ m₀)
      map_id := fun _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <|
        LinearMap.ext fun _ => rfl
      map_comp := fun _ _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <|
        LinearMap.ext fun _ => rfl }

/-- The inverse functor of the canonical equivalence between presheaves of modules (in
universe `u + 1`) on the native Zariski site of `X` and on the lifted Zariski site of `X`. -/
private noncomputable def zariskiPresheafEquivInverse (X : Scheme.{u}) :
    PresheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj ⥤
      PresheafOfModules.{u + 1} X.ringCatSheaf.obj := by
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let rRing (U : X.Opensᵒᵖ) : X.ringCatSheaf.obj.obj U →+* R.obj.obj (e.functor.op.obj U) :=
    { toFun := fun r => ULift.up.{u + 1} r
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI (Q : PresheafOfModules.{u + 1} R.obj) (U : X.Opensᵒᵖ) :
      Module (X.ringCatSheaf.obj.obj U) ((e.functor.op ⋙ Q.presheaf).obj U) :=
    Module.compHom (Q.obj (e.functor.op.obj U)) (rRing U)
  exact
    { obj := fun Q => PresheafOfModules.ofPresheaf (e.functor.op ⋙ Q.presheaf)
        (fun {U V} a r m => by
          let r₀ : R.obj.obj (e.functor.op.obj U) := ULift.up r
          let m₀ : Q.obj (e.functor.op.obj U) := m
          change Q.map (e.functor.op.map a) (r₀ • m₀) =
            R.obj.map (e.functor.op.map a) r₀ • Q.map (e.functor.op.map a) m₀
          exact (Q.map (e.functor.op.map a)).hom.map_smul r₀ m₀)
      map := fun {P Q} h => PresheafOfModules.homMk
        (Functor.whiskerLeft e.functor.op ((PresheafOfModules.toPresheaf _).map h))
        (fun U r m => by
          let r₀ : R.obj.obj (e.functor.op.obj U) := ULift.up r
          let m₀ : P.obj (e.functor.op.obj U) := m
          change h.app (e.functor.op.obj U) (r₀ • m₀) = r₀ • h.app (e.functor.op.obj U) m₀
          exact (h.app (e.functor.op.obj U)).hom.map_smul r₀ m₀)
      map_id := fun _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <|
        LinearMap.ext fun _ => rfl
      map_comp := fun _ _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <|
        LinearMap.ext fun _ => rfl }

/-- The canonical equivalence between presheaves of modules (in universe `u + 1`) on the
native Zariski site of `X` and on the lifted Zariski site of `X`, induced by the equivalence
`X.Opens ≌ AsSmall.{u + 1} X.Opens` and the universe-lift ring equivalence on sections. -/
private noncomputable def zariskiPresheafEquiv (X : Scheme.{u}) :
    PresheafOfModules.{u + 1} X.ringCatSheaf.obj ≌
      PresheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj :=
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let R' := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj
  let iso (U : (AsSmall.{u + 1} X.Opens)ᵒᵖ) :
      R'.obj U ≃+* X.ringCatSheaf.obj.obj (e.inverse.op.obj U) :=
    ULift.ringEquiv.{u, u + 1} (R := (X.ringCatSheaf.obj.obj (e.inverse.op.obj U) : Type u))
  (Stacks.UniverseLift.RingTransport.mk (e := e) (R := X.ringCatSheaf.obj) (R' := R')
    iso (fun _ ⟨_⟩ => rfl)).equivalence

/-- The comparison `zariskiPresheafULift_delta` is an isomorphism at every presheaf
of modules. -/
private theorem isIso_zariskiPresheafULift_delta_app {T' T : Scheme.{u}} (g : T' ⟶ T)
    (P : PresheafOfModules.{u} T.ringCatSheaf.obj) :
    IsIso ((zariskiPresheafULift_delta g).app P) := by
  have abstract_isIso :
      ∀ {A₀ B₀ : Type (u + 1)} [Category.{u} A₀] [Category.{u} B₀]
        {A₁ B₁ A₂ B₂ : Type (u + 2)}
        [Category.{u + 1} A₁] [Category.{u + 1} B₁]
        [Category.{u + 1} A₂] [Category.{u + 1} B₂]
        {L₀ : A₀ ⥤ B₀} {R₀ : B₀ ⥤ A₀} (a₀ : L₀ ⊣ R₀)
        {L₁ : A₁ ⥤ B₁} {R₁ : B₁ ⥤ A₁} (a₁ : L₁ ⊣ R₁)
        {L₂ : A₂ ⥤ B₂} {R₂ : B₂ ⥤ A₂} (a₂ : L₂ ⊣ R₂)
        (U_A : A₀ ⥤ A₁) (U_B : B₀ ⥤ B₁)
        (e_A : A₁ ≌ A₂) (e_B : B₁ ≌ B₂)
        (Z_A : A₀ ⥤ A₂) (Z_B : B₀ ⥤ B₂)
        (ρ : R₀ ⋙ U_A ≅ U_B ⋙ R₁)
        (σ : R₁ ⋙ e_A.functor ≅ e_B.functor ⋙ R₂)
        (c_A : U_A ⋙ e_A.functor ≅ Z_A)
        (c_B : U_B ⋙ e_B.functor ≅ Z_B)
        (τ : R₀ ⋙ Z_A ≅ Z_B ⋙ R₂)
        (x : A₀)
        (dU : L₁.obj (U_A.obj x) ⟶ U_B.obj (L₀.obj x))
        (_hdU_iso : IsIso dU)
        (_hdU_unit : a₁.unit.app (U_A.obj x) ≫ R₁.map dU =
          U_A.map (a₀.unit.app x) ≫ ρ.hom.app (L₀.obj x))
        (_hcompat : Z_A.map (a₀.unit.app x) ≫ τ.hom.app (L₀.obj x) =
          c_A.inv.app x ≫
            e_A.functor.map (U_A.map (a₀.unit.app x) ≫ ρ.hom.app (L₀.obj x)) ≫
            σ.hom.app (U_B.obj (L₀.obj x)) ≫
            R₂.map (c_B.hom.app (L₀.obj x))),
        IsIso (((CategoryTheory.mateEquiv a₀ a₂).symm τ.hom).app x) := by
    intro A₀ B₀ _ _ A₁ B₁ A₂ B₂ _ _ _ _ L₀ R₀ a₀ L₁ R₁ a₁ L₂ R₂ a₂
      U_A U_B e_A e_B Z_A Z_B ρ σ c_A c_B τ x dU _ hdU_unit hcompat
    let dE : e_A.functor ⋙ L₂ ⟶ L₁ ⋙ e_B.functor := (CategoryTheory.mateEquiv a₁ a₂).symm σ.hom
    have : IsIso dE := by
      have : IsIso e_A.toAdjunction.unit := Iso.isIso_hom e_A.unitIso
      have : IsIso e_B.toAdjunction.counit := Iso.isIso_hom e_B.counitIso
      let γ := CategoryTheory.mateEquiv e_B.toAdjunction e_A.toAdjunction σ.hom
      have : IsIso γ := by
        simp only [γ, CategoryTheory.mateEquiv_apply]
        infer_instance
      have hσ : σ.hom = (CategoryTheory.mateEquiv e_B.toAdjunction e_A.toAdjunction).symm γ :=
        ((CategoryTheory.mateEquiv e_B.toAdjunction e_A.toAdjunction).symm_apply_apply σ.hom).symm
      have he' : dE = (CategoryTheory.conjugateEquiv (a₁.comp e_B.toAdjunction)
          (e_A.toAdjunction.comp a₂)).symm γ := by
        dsimp only [dE]
        rw [hσ, CategoryTheory.iterated_mateEquiv_conjugateEquiv_symm a₁ a₂ e_A.toAdjunction e_B.toAdjunction γ]
      rw [he']
      infer_instance
    have hfac : ((CategoryTheory.mateEquiv a₀ a₂).symm τ.hom).app x =
        L₂.map (c_A.inv.app x) ≫ dE.app (U_A.obj x) ≫
          e_B.functor.map dU ≫ c_B.hom.app (L₀.obj x) := by
      apply (a₂.homEquiv (Z_A.obj x) (Z_B.obj (L₀.obj x))).injective
      have h1 := unit_mateEquiv_symm a₀ a₂ τ.hom x
      have h2 := unit_mateEquiv_symm a₁ a₂ σ.hom (U_A.obj x)
      simp only [Functor.id_obj, Functor.comp_obj] at h1 h2
      rw [Adjunction.homEquiv_unit, ← h1]
      rw [a₂.homEquiv_naturality_left, a₂.homEquiv_naturality_right]
      dsimp only [dE, Functor.comp_obj]
      rw [Adjunction.homEquiv_unit]
      dsimp only [Functor.comp_obj]
      rw [← h2]
      rw [Functor.map_comp, hcompat]
      simp only [Category.assoc, Functor.comp_obj]
      congr 1
      have hnat := σ.hom.naturality dU
      simp only [Functor.comp_map] at hnat
      rw [← hdU_unit, Functor.map_comp, Category.assoc, reassoc_of% hnat]
    rw [hfac]
    infer_instance
  let φ := g.toRingCatSheafHom.hom
  let φL := zariskiLiftedPresheafRingMap g
  let σ : PresheafOfModules.pushforward.{u + 1} φ ⋙ (zariskiPresheafEquiv T).functor ≅
      (zariskiPresheafEquiv T').functor ⋙ PresheafOfModules.pushforward.{u + 1} φL :=
    NatIso.ofComponents (fun Q => PresheafOfModules.isoMk (fun U =>
      { hom := ModuleCat.ofHom
          (X := ((PresheafOfModules.pushforward.{u + 1} φ ⋙
            (zariskiPresheafEquiv T).functor).obj Q).obj U)
          (Y := (((zariskiPresheafEquiv T').functor ⋙
            PresheafOfModules.pushforward.{u + 1} φL).obj Q).obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun r _ => by obtain ⟨r0⟩ := r; rfl }
        inv := ModuleCat.ofHom
          (X := (((zariskiPresheafEquiv T').functor ⋙
            PresheafOfModules.pushforward.{u + 1} φL).obj Q).obj U)
          (Y := ((PresheafOfModules.pushforward.{u + 1} φ ⋙
            (zariskiPresheafEquiv T).functor).obj Q).obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun r _ => by obtain ⟨r0⟩ := r; rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
      (by
        intro U V a
        ext x
        rfl))
  let cX : ∀ X : Scheme.{u},
      Stacks.PresheafOfModules.uliftFunctor.{_, _, _, _, u + 1} ⋙ (zariskiPresheafEquiv X).functor ≅
        zariskiPresheafULift X := fun X =>
    NatIso.ofComponents (fun Q => PresheafOfModules.isoMk (fun U =>
      ModuleCat.isoMk (Iso.refl _) (by
        intro r
        ext x
        obtain ⟨r0⟩ := r
        obtain ⟨x0⟩ := x
        rfl))
      (by
        intro U V a
        ext x
        obtain ⟨x0⟩ := x
        rfl))
  refine abstract_isIso
    (PresheafOfModules.pullbackPushforwardAdjunction.{u} φ)
    (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} φ)
    (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} φL)
    Stacks.PresheafOfModules.uliftFunctor.{_, _, _, _, u + 1}
    Stacks.PresheafOfModules.uliftFunctor.{_, _, _, _, u + 1}
    (zariskiPresheafEquiv T) (zariskiPresheafEquiv T')
    (zariskiPresheafULift T) (zariskiPresheafULift T')
    (Stacks.PresheafOfModules.pushforwardULiftIso.{u, u + 1} φ)
    σ (cX T) (cX T') (zariskiULiftPushforwardIso g) P
    ((Stacks.PresheafOfModules.pullbackULiftHom.{u, u + 1} φ).app P)
    (Stacks.PresheafOfModules.isIso_pullbackULiftHom_app.{u, u + 1} φ P)
    ((Adjunction.homEquiv_unit _ _ _ _).symm.trans
      ((Stacks.PresheafOfModules.homEquiv_pullbackULiftHom_app.{u, u + 1} φ P).trans
        (Category.comp_id _).symm)) ?_
  have hgen : ∀ (Q : PresheafOfModules.{u} T'.ringCatSheaf.obj)
      (uP : P ⟶ (PresheafOfModules.pushforward.{u} φ).obj Q),
      (zariskiPresheafULift T).map uP ≫ (zariskiULiftPushforwardIso g).hom.app Q =
        (cX T).inv.app P ≫
          (zariskiPresheafEquiv T).functor.map
            (Stacks.PresheafOfModules.uliftFunctor.{_, _, _, _, u + 1}.map uP ≫
              (Stacks.PresheafOfModules.pushforwardULiftIso.{u, u + 1} φ).hom.app Q) ≫
          σ.hom.app (Stacks.PresheafOfModules.uliftFunctor.{_, _, _, _, u + 1}.obj Q) ≫
          (PresheafOfModules.pushforward.{u + 1} φL).map ((cX T').hom.app Q) := by
    intro Q uP
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x⟩
    rfl
  exact hgen ((PresheafOfModules.pullback.{u} φ).obj P)
    ((PresheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app P)

/-- Sheafification inverts the sectionwise universe lift of a sheafification unit. -/
private theorem isIso_sheafification_zariskiPresheafULift_map_unit {T : Scheme.{u}}
    (P : PresheafOfModules.{u} T.ringCatSheaf.obj) :
    IsIso ((PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)).map
      ((zariskiPresheafULift T).map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T.ringCatSheaf.obj)).unit.app P))) := by
  let J := Opens.grothendieckTopology T
  have : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    Stacks.LargeModuleUniverse.wEqualsLocallyBijective.{u, u} _
  have hW : J.W ((PresheafOfModules.toPresheaf _).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 T.ringCatSheaf.obj)).unit.app P)) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact J.W_toSheafify P.presheaf
  obtain ⟨hinj, hsurj⟩ := (J.W_iff_isLocallyBijective _).mp hW
  apply Stacks.Root.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective
  · rw [toPresheaf_map_zariskiPresheafULift_map]
    exact Presheaf.isLocallyInjective_whisker _ J _ _
  · rw [toPresheaf_map_zariskiPresheafULift_map]
    exact Presheaf.isLocallySurjective_whisker _ J _ _

/-- The mate of the transported presheaf pushforward comparison factors through the
sectionwise-lift comparison and the sheafification unit, followed by an isomorphism
to the lifted scheme pullback. -/
private theorem zariskiPresheafULift_beta_factorization {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) :
    ∃ (αθ : Scheme.Modules.pushforward g ⋙ nativeZariskiPresheafLift T ≅
        nativeZariskiPresheafLift T' ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))
      (ι : (zariskiPresheafULift T').obj
          ((SheafOfModules.forget T'.ringCatSheaf ⋙
            PresheafOfModules.restrictScalars
              (𝟙 T'.ringCatSheaf.obj)).obj
            ((PresheafOfModules.sheafification
              (𝟙 T'.ringCatSheaf.obj)).obj
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≅
        (nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M)),
      (∀ (N : T'.Modules) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (s : ((Scheme.Modules.pushforward g ⋙ nativeZariskiPresheafLift T).obj N).obj U),
        HEq ((αθ.hom.app N).app U s) s) ∧
      ((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
          (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
            (zariskiLiftedPresheafRingMap g))).symm αθ.hom).app M =
        (zariskiPresheafULift_delta g).app M.val ≫
          (zariskiPresheafULift T').map
            ((PresheafOfModules.sheafificationAdjunction
              (𝟙 T'.ringCatSheaf.obj)).unit.app
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
          ι.hom := by
  let h1 : (PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val ⟶
      ((Scheme.Modules.pullback g).obj M).val :=
    ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      g.toRingCatSheafHom.hom).homEquiv _ _).symm
      ((SheafOfModules.forget T.ringCatSheaf).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M))
  let φ : (PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ⟶
      (Scheme.Modules.pullback g).obj M :=
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _).symm h1
  let ψpre : M.val ⟶ (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).obj
      ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)).val :=
    (PresheafOfModules.pullbackPushforwardAdjunction.{u}
      g.toRingCatSheafHom.hom).homEquiv _ _
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).unit.app _)
  let ψ : (Scheme.Modules.pullback g).obj M ⟶
      (PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm ⟨ψpre⟩
  have h1char : (PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).homEquiv _ _ h1 =
      (SheafOfModules.forget T.ringCatSheaf).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) :=
    ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      g.toRingCatSheafHom.hom).homEquiv _ _).apply_symm_apply _
  have hφchar : (PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).unit.app
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ≫
      (SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).map φ = h1 :=
    (Adjunction.homEquiv_unit _ _ _ φ).symm.trans
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _).apply_symm_apply h1)
  have hψchar : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
      (Scheme.Modules.pushforward g).map ψ = ⟨ψpre⟩ :=
    (Adjunction.homEquiv_unit _ _ _ ψ).symm.trans
      (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply
        (⟨ψpre⟩ : M ⟶ (Scheme.Modules.pushforward g).obj
          ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))))
  have hφval : (SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).map φ = φ.val := by
    ext U x
    rfl
  have hψval : (SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).map ψ = ψ.val := by
    ext U x
    rfl
  have hpushψval : ((Scheme.Modules.pushforward g).map ψ).val =
      (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map ψ.val := rfl
  have hunit_shφ : (PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).unit.app
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ≫
      φ.val = h1 := by
    rw [← hφval]
    exact hφchar
  let hφval' : ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)) ⋙
        SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).obj
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ⟶
      ((Scheme.Modules.pullback g).obj M).val := φ.val
  have hunit_shφ' : (PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).unit.app
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ≫
      hφval' = h1 := hunit_shφ
  have hψpre_eq : ψpre =
      (PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).unit.app M.val ≫
      (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app _) :=
    Adjunction.homEquiv_unit _ _ _ _
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply ((PresheafOfModules.sheafificationAdjunction
      (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _).injective
    have hφeq : (PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _ φ = h1 :=
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _).apply_symm_apply _
    have step1 : (PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).homEquiv _ _ (φ ≫ ψ) = h1 ≫ ψ.val :=
      ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).homEquiv_naturality_right φ ψ).trans
        ((congrArg (· ≫ (SheafOfModules.forget T'.ringCatSheaf ⋙
            PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).map ψ)
          hφeq).trans (congrArg (h1 ≫ ·) hψval))
    have step2 : h1 ≫ ψ.val =
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) := by
      apply ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).homEquiv _ _).injective
      exact ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
          g.toRingCatSheafHom.hom).homEquiv_naturality_right h1 ψ.val).trans
        ((congrArg (· ≫ (PresheafOfModules.pushforward.{u}
            g.toRingCatSheafHom.hom).map ψ.val) h1char).trans
          ((congrArg ((SheafOfModules.forget T.ringCatSheaf).map
              ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫ ·)
            hpushψval.symm).trans
            ((congrArg SheafOfModules.Hom.val hψchar).trans rfl)))
    exact step1.trans (step2.trans
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).homEquiv_id _).symm)
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
    have hψeq : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ ψ =
        (⟨ψpre⟩ : M ⟶ (Scheme.Modules.pushforward g).obj
          ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply _
    refine ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right
      ψ φ).trans ?_
    rw [hψeq, (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_id _]
    apply (SheafOfModules.forget T.ringCatSheaf).map_injective
    show ψpre ≫ (PresheafOfModules.pushforward.{u}
        g.toRingCatSheafHom.hom).map hφval' =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val
    refine (congrArg (· ≫ (PresheafOfModules.pushforward.{u}
        g.toRingCatSheafHom.hom).map hφval') hψpre_eq).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).unit.app M.val ≫ ·)
      ((Functor.map_comp (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
        hφval').symm.trans (congrArg _ hunit_shφ'))).trans ?_
    exact (Adjunction.homEquiv_unit (PresheafOfModules.pullbackPushforwardAdjunction.{u}
      g.toRingCatSheafHom.hom) M.val ((Scheme.Modules.pullback g).obj M).val h1).symm.trans h1char
  have hunit : (PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).unit.app M.val ≫
      (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
      (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map hφval' =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val := by
    refine (congrArg ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).unit.app M.val ≫ ·)
      ((Functor.map_comp (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
        hφval').symm.trans (congrArg _ hunit_shφ'))).trans ?_
    exact (Adjunction.homEquiv_unit (PresheafOfModules.pullbackPushforwardAdjunction.{u}
      g.toRingCatSheafHom.hom) M.val ((Scheme.Modules.pullback g).obj M).val h1).symm.trans h1char
  let ιsheaf : (PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) ≅
      (Scheme.Modules.pullback g).obj M := ⟨φ, ψ, hφψ, hψφ⟩
  let ι : (zariskiPresheafULift T').obj
        ((SheafOfModules.forget T'.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).obj
          ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj)).obj
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≅
      (nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M) :=
    (zariskiPresheafULift T').mapIso
      ((SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).mapIso ιsheaf)
  have hιhom : ι.hom = (zariskiPresheafULift T').map φ.val := by
    show (zariskiPresheafULift T').map
      ((SheafOfModules.forget T'.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).map φ) = _
    exact congrArg _ hφval
  let αθ : Scheme.Modules.pushforward g ⋙ nativeZariskiPresheafLift T ≅
      nativeZariskiPresheafLift T' ⋙
        PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g) :=
    Functor.isoWhiskerLeft (SheafOfModules.forget T'.ringCatSheaf)
      (zariskiULiftPushforwardIso g)
  refine ⟨αθ, ι, ?_, ?_⟩
  · intro N U s
    exact HEq.rfl
  · apply ((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (zariskiLiftedPresheafRingMap g)).homEquiv _ _).injective
    have hL : (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).homEquiv _ _
        (((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
            (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
              (zariskiLiftedPresheafRingMap g))).symm
          αθ.hom).app M) =
        (nativeZariskiPresheafLift T).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫
          αθ.hom.app
            ((Scheme.Modules.pullback g).obj M) :=
      (Adjunction.homEquiv_unit _ _ _ _).trans
        (unit_mateEquiv_symm (Scheme.Modules.pullbackPushforwardAdjunction g)
          (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
            (zariskiLiftedPresheafRingMap g)) αθ.hom M).symm
    have hαθapp : αθ.hom.app
          ((Scheme.Modules.pullback g).obj M) =
        (zariskiULiftPushforwardIso g).hom.app
          (((Scheme.Modules.pullback g).obj M).val) := rfl
    have hnatmap : (nativeZariskiPresheafLift T).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) =
        (zariskiPresheafULift T).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val := rfl
    have hδ : (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).homEquiv _ _
        ((zariskiPresheafULift_delta g).app M.val) =
        (zariskiPresheafULift T).map
          ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
            g.toRingCatSheafHom.hom).unit.app M.val) ≫
          (zariskiULiftPushforwardIso g).hom.app
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val) :=
      (Adjunction.homEquiv_unit _ _ _ _).trans
        (unit_mateEquiv_symm
          (PresheafOfModules.pullbackPushforwardAdjunction.{u} g.toRingCatSheafHom.hom)
          (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
            (zariskiLiftedPresheafRingMap g))
          (zariskiULiftPushforwardIso g).hom M.val).symm
    have hnat1 := (zariskiULiftPushforwardIso g).hom.naturality
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 T'.ringCatSheaf.obj)).unit.app
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
    simp only [Functor.comp_map] at hnat1
    have hnat2 := (zariskiULiftPushforwardIso g).hom.naturality hφval'
    simp only [Functor.comp_map] at hnat2
    have hrhs : (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).homEquiv
          ((nativeZariskiPresheafLift T).obj M)
          ((Scheme.Modules.pullback g ⋙ nativeZariskiPresheafLift T').obj M)
        ((zariskiPresheafULift_delta g).app M.val ≫
          (zariskiPresheafULift T').map
            ((PresheafOfModules.sheafificationAdjunction
              (𝟙 T'.ringCatSheaf.obj)).unit.app
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
          ι.hom) =
        (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).homEquiv
          ((zariskiPresheafULift T).obj M.val)
          ((zariskiPresheafULift T').obj
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
          ((zariskiPresheafULift_delta g).app M.val) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ι.hom :=
      ((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).homEquiv_naturality_right _ _).trans
        (congrArg _ (Functor.map_comp _ _ _))
    have hs1 : (zariskiPresheafULift T).map
            ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val ≫
          (zariskiULiftPushforwardIso g).hom.app ((Scheme.Modules.pullback g).obj M).val =
        (zariskiPresheafULift T).map
            ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
              g.toRingCatSheafHom.hom).unit.app M.val ≫
            (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
            (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map hφval') ≫
          (zariskiULiftPushforwardIso g).hom.app ((Scheme.Modules.pullback g).obj M).val :=
      congrArg (fun k => (zariskiPresheafULift T).map k ≫
        (zariskiULiftPushforwardIso g).hom.app ((Scheme.Modules.pullback g).obj M).val)
        hunit.symm
    have hs2 : (zariskiPresheafULift T).map
            ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
              g.toRingCatSheafHom.hom).unit.app M.val ≫
            (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
            (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map hφval') ≫
          (zariskiULiftPushforwardIso g).hom.app ((Scheme.Modules.pullback g).obj M).val =
        ((zariskiPresheafULift T).map
              ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
                g.toRingCatSheafHom.hom).unit.app M.val) ≫
            (zariskiULiftPushforwardIso g).hom.app
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map hφval') := by
      let u0 := (PresheafOfModules.pullbackPushforwardAdjunction.{u}
        g.toRingCatSheafHom.hom).unit.app M.val
      let u1 := (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
      let u2 := (PresheafOfModules.pushforward.{u} g.toRingCatSheafHom.hom).map hφval'
      let i0 := (zariskiULiftPushforwardIso g).hom.app
        ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)
      let i1 := (zariskiULiftPushforwardIso g).hom.app
        ((PresheafOfModules.sheafification (𝟙 T'.ringCatSheaf.obj) ⋙
            SheafOfModules.forget T'.ringCatSheaf ⋙
            PresheafOfModules.restrictScalars (𝟙 T'.ringCatSheaf.obj)).obj
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
      let i2 := (zariskiULiftPushforwardIso g).hom.app ((Scheme.Modules.pullback g).obj M).val
      let v1 := (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
        ((zariskiPresheafULift T').map
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 T'.ringCatSheaf.obj)).unit.app
            ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)))
      let v2 := (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
        ((zariskiPresheafULift T').map hφval')
      have hm : (zariskiPresheafULift T).map (u0 ≫ u1 ≫ u2) =
          (zariskiPresheafULift T).map u0 ≫ (zariskiPresheafULift T).map u1 ≫
            (zariskiPresheafULift T).map u2 :=
        ((zariskiPresheafULift T).map_comp u0 (u1 ≫ u2)).trans
          (congrArg ((zariskiPresheafULift T).map u0 ≫ ·)
            ((zariskiPresheafULift T).map_comp u1 u2))
      have h1' : (zariskiPresheafULift T).map u1 ≫ i1 = i0 ≫ v1 := hnat1
      have h2' : (zariskiPresheafULift T).map u2 ≫ i2 = i1 ≫ v2 := hnat2
      change (zariskiPresheafULift T).map (u0 ≫ u1 ≫ u2) ≫ i2 =
        ((zariskiPresheafULift T).map u0 ≫ i0) ≫ v1 ≫ v2
      refine (congrArg (· ≫ i2) hm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((zariskiPresheafULift T).map u0 ≫ ·) ?_).trans (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((zariskiPresheafULift T).map u1 ≫ ·) h2').trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ v2) h1').trans (Category.assoc _ _ _)
    have hs3 : ((zariskiPresheafULift T).map
              ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
                g.toRingCatSheafHom.hom).unit.app M.val) ≫
            (zariskiULiftPushforwardIso g).hom.app
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map hφval') =
        (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
              (zariskiLiftedPresheafRingMap g)).homEquiv
              ((zariskiPresheafULift T).obj M.val)
              ((zariskiPresheafULift T').obj
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))
              ((zariskiPresheafULift_delta g).app M.val) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map
            ((zariskiPresheafULift T').map
              ((PresheafOfModules.sheafificationAdjunction
                (𝟙 T'.ringCatSheaf.obj)).unit.app
                ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val))) ≫
          (PresheafOfModules.pushforward.{u + 1} (zariskiLiftedPresheafRingMap g)).map ι.hom :=
      congr (congrArg CategoryStruct.comp hδ.symm)
        (congrArg _ (congrArg _ hιhom.symm))
    exact hL.trans ((hs1.trans (hs2.trans hs3)).trans hrhs.symm)

/-- Transport along an equality of presheaf-of-modules functors is the identity on
sections, up to heterogeneous equality. -/
private theorem eqToHom_comp_app_heq
    {A B : Type (u + 1)} [Category A] [Category B]
    {R₁ : Bᵒᵖ ⥤ RingCat.{u + 1}} {R₂ : Aᵒᵖ ⥤ RingCat.{u + 1}}
    {F G : PresheafOfModules.{u + 1} R₁ ⥤ PresheafOfModules.{u + 1} R₂}
    (h : F = G) {X : PresheafOfModules.{u + 1} R₂} {Y : PresheafOfModules.{u + 1} R₁}
    (f : X ⟶ F.obj Y) (U : Aᵒᵖ) (s : X.obj U) :
    HEq (((f ≫ (eqToHom h).app Y).app U) s) ((f.app U) s) := by
  cases h
  exact HEq.rfl

/-- The mate of the presheaf pushforward comparison, on sections: the mate sends the
presheaf pullback unit section of a lifted section to the universe lift of the scheme
pullback unit section. -/
private theorem mate_lift_section_heq {T' T : Scheme.{u}} (g : T' ⟶ T)
    (αθ : Scheme.Modules.pushforward g ⋙ nativeZariskiPresheafLift T ≅
      nativeZariskiPresheafLift T' ⋙
        PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))
    (hαθspec : ∀ (N : T'.Modules) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (s : ((Scheme.Modules.pushforward g ⋙ nativeZariskiPresheafLift T).obj N).obj U),
      HEq ((αθ.hom.app N).app U s) s)
    (M : T.Modules) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift T).obj M).obj U) :
    HEq ((((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
          (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
            (zariskiLiftedPresheafRingMap g))).symm αθ.hom).app M).app
        ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U)
        ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).unit.app _).app U s)))
      (ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app
        (AsSmall.down.obj U.unop) s.down)) := by
  let adj1 := Scheme.Modules.pullbackPushforwardAdjunction g
  let adj2 := PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
    (zariskiLiftedPresheafRingMap g)
  have hchar : adj2.homEquiv _ _
        (((CategoryTheory.mateEquiv adj1 adj2).symm αθ.hom).app M) =
      (nativeZariskiPresheafLift T).map (adj1.unit.app M) ≫
        αθ.hom.app ((Scheme.Modules.pullback g).obj M) := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_mateEquiv_symm adj1 adj2 αθ.hom M).symm
  rw [Adjunction.homEquiv_unit] at hchar
  have happ := congrArg (fun f => f.app U) hchar
  have hsec := congrArg (fun k => k s) happ
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hsec
  have h1 : (((CategoryTheory.mateEquiv adj1 adj2).symm αθ.hom).app M).app
        ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U)
        ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).unit.app _).app U s)) =
      (αθ.hom.app ((Scheme.Modules.pullback g).obj M)).app U
        (((nativeZariskiPresheafLift T).map (adj1.unit.app M)).app U s) := hsec
  have ht : ((nativeZariskiPresheafLift T).map (adj1.unit.app M)).app U s =
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app
        (AsSmall.down.obj U.unop) s.down) := by rfl
  rw [ht] at h1
  exact (heq_of_eq h1).trans (hαθspec _ U _)

/-- After sheafification, the presheaf pullback along the lifted ring map of the lifted
module is the sheafification of the lift of the native pullback: the presheaf pullback
itself need not be a sheaf (it is only a presheaf tensor pullback), but both sides
sheafify to the same sheaf pullback up to the universe lift and the equivalence of
Zariski sites, and the comparison carries the sheafification of the presheaf pullback
unit section of a lifted section to the sheafification of the lift of the native
pullback unit section. -/
private theorem pullback_liftedPresheafLift_iso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) :
    ∃ e : (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)) ≅
        (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M)),
      ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (s : ((nativeZariskiPresheafLift T).obj M).obj U),
        HEq (e.hom.val.app ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
              AsSmall.equiv.functor).op.obj U)
            ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U))
              (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
                (zariskiLiftedPresheafRingMap g)).unit.app _).app U s)))
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app
                ((nativeZariskiPresheafLift T').obj
                  ((Scheme.Modules.pullback g).obj M))).app
              ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                AsSmall.equiv.functor).op.obj U))
            (ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app
              (AsSmall.down.obj U.unop) s.down))) := by
  obtain ⟨αθ, ι, hαθspec, hβfactor⟩ := zariskiPresheafULift_beta_factorization g M
  let β := (CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
    (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (zariskiLiftedPresheafRingMap g))).symm αθ.hom
  haveI : IsIso ((zariskiPresheafULift_delta g).app M.val) :=
    isIso_zariskiPresheafULift_delta_app g M.val
  haveI : IsIso ((PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).map
      ((zariskiPresheafULift T').map
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 T'.ringCatSheaf.obj)).unit.app
          ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)))) :=
    isIso_sheafification_zariskiPresheafULift_map_unit _
  haveI : IsIso ((PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).map
      (β.app M)) := by
    have hiso : IsIso ((PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).map
        ((zariskiPresheafULift_delta g).app M.val ≫
          (zariskiPresheafULift T').map
            ((PresheafOfModules.sheafificationAdjunction
              (𝟙 T'.ringCatSheaf.obj)).unit.app
              ((PresheafOfModules.pullback.{u} g.toRingCatSheafHom.hom).obj M.val)) ≫
          ι.hom)) := by
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    exact (congrArg (fun f => (PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).map f)
      hβfactor).symm ▸ hiso
  refine ⟨asIso ((PresheafOfModules.sheafification
    (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).map
      (β.app M)), ?_⟩
  intro U s
  have hβsec := mate_lift_section_heq g αθ hαθspec M U s
  have hnat := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.naturality
      (β.app M)
  have happ2 := congrArg (fun f => f.app
    ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
      AsSmall.equiv.functor).op.obj U)) hnat
  have hsec2 := congrArg (fun k => k
    ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (zariskiLiftedPresheafRingMap g)).unit.app _).app U s))) happ2
  simp only [NatTrans.comp_app, Functor.id_map, PresheafOfModules.comp_app,
    ModuleCat.comp_apply] at hsec2
  apply HEq.trans (heq_of_eq hsec2.symm)
  exact heq_of_eq (congrArg _ (eq_of_heq hβsec))

/-- The internal scalar action of a sheaf of modules, on sections, is scalar
multiplication. -/
private theorem moduleSheafScalarAction_hom_app_pair {T' : Scheme.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))
    (V : (AsSmall.{u + 1} T'.Opens)ᵒᵖ)
    (s : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj V)
    (x : N.val.obj V) :
    (Sheaf.moduleSheafScalarAction (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).hom.app V
        (s, x) = s • x := by
  rfl

set_option linter.style.haveILetI false in
/-- The lax-monoidal comparison of the direct image of the lifted ringed-topos morphism
of `g` is the identity on pairs of sections: both projections are the identity. -/
private theorem geometricDirectImage_mu_hom_app_pair {T' T : Scheme.{u}} (g : T' ⟶ T)
    (X Y : Sheaf (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T'))
      (Type (u + 1)))
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : X.obj.obj ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
      AsSmall.equiv.functor).op.obj U))
    (y : Y.obj.obj ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
      AsSmall.equiv.functor).op.obj U)) :
    letI : @BraidedCategory (Sheaf (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology T)) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology T')) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R :=
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R := inferInstance
    letI : (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.Braided :=
      Functor.Braided.ofChosenFiniteProducts
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R
    (Functor.LaxMonoidal.μ (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R X Y).hom.app
        U (x, y) = (x, y) := by
  intros
  letI : Limits.PreservesLimitsOfSize.{0, 0}
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R :=
    (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.rightAdjoint_preservesLimits
  letI : Limits.PreservesFiniteProducts
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R := inferInstance
  letI hinst : (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.Monoidal :=
    @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ _ inferInstance
  have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
    (congrArg InducedCategory.Hom.hom
      (@Functor.Monoidal.μ_fst _ _ _ _ _ _ _ hinst X Y)) U)
    (x, y)
  have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
    (congrArg InducedCategory.Hom.hom
      (@Functor.Monoidal.μ_snd _ _ _ _ _ _ _ hinst X Y)) U)
    (x, y)
  exact Prod.ext h₁ h₂

/-- The module direct image along the lifted ringed-topos morphism of `g`, forgotten to
presheaves of modules on the lifted site of `T`, is the presheaf pushforward along the
lifted presheaf ring map of `g` after forgetting a sheaf of modules on the lifted site
of `T′` to presheaves and restricting scalars along the identity: the identification is
the identity on sections. -/
private theorem liftedModulePullback_rightAdjointIso {T' T : Scheme.{u}} (g : T' ⟶ T) :
    ∃ ρ : Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
          SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) ≅
        (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g),
      ∀ (N : SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))
        (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (x : ((Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj N).val.obj U),
        HEq ((ρ.hom.app N).app U x) x := by
  refine ⟨NatIso.ofComponents (fun N => PresheafOfModules.isoMk (fun U =>
    LinearEquiv.toModuleIso (show ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj N).val.obj U ≃ₗ[(ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj.obj U] ((PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g)).obj ((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj N.val)).obj U from
      { toFun x := x
        map_add' := by
          intro a b
          haveI : Limits.PreservesLimitsOfSize.{0, 0}
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R :=
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.adj.rightAdjoint_preservesLimits
          haveI : Limits.PreservesFiniteProducts
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R := inferInstance
          have hadd := Sheaf.moduleDirectImage_add_app
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g) N U inferInstance a b
          dsimp only [] at hadd
          refine hadd.trans ?_
          letI hinst : (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.Monoidal :=
            @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ _ inferInstance
          show ((Functor.LaxMonoidal.μ
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R _ _ ≫
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
                (Sheaf.moduleSheafAdditiveObject
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).toAddMonObj.add).hom.app U
              (a, b)) = _
          have hμ : (Functor.LaxMonoidal.μ
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R
                ((SheafOfModules.toSheaf (ringCatSheaf
                    (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                  sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N)
                ((SheafOfModules.toSheaf (ringCatSheaf
                    (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                  sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N)).hom.app U (a, b) =
              (a, b) :=
            Prod.ext (ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                (congrArg InducedCategory.Hom.hom
                  (@Functor.Monoidal.μ_fst _ _ _ _ _ _ _ hinst
                    ((SheafOfModules.toSheaf (ringCatSheaf
                        (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N)
                    ((SheafOfModules.toSheaf (ringCatSheaf
                        (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N))) U) (a, b))
              (ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
                (congrArg InducedCategory.Hom.hom
                  (@Functor.Monoidal.μ_snd _ _ _ _ _ _ _ hinst
                    ((SheafOfModules.toSheaf (ringCatSheaf
                        (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N)
                    ((SheafOfModules.toSheaf (ringCatSheaf
                        (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
                      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N))) U) (a, b))
          have hcomp : ((Functor.LaxMonoidal.μ
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R _ _ ≫
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
                  (Sheaf.moduleSheafAdditiveObject
                    (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).toAddMonObj.add).hom.app U
                (a, b)) =
              ((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
                (Sheaf.moduleSheafAdditiveObject
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).toAddMonObj.add).hom.app U
              ((Functor.LaxMonoidal.μ
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R _ _).hom.app U
                (a, b)) := rfl
          have h1 : ((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
                (Sheaf.moduleSheafAdditiveObject
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).toAddMonObj.add).hom.app U
                (a, b) =
              (Sheaf.moduleSheafAdditiveObject
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).toAddMonObj.add.hom.app
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U) (a, b) := rfl
          rw [hcomp, hμ]
          exact h1.trans (Sheaf.moduleSheafAdditiveObject_add_hom_app_pair
            (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N _ a b)
        map_smul' := by
          intro r x
          rw [Sheaf.moduleDirectImage_smul_app, ← Sheaf.moduleDirectImageRingMap_def]
          obtain ⟨r0⟩ := r
          haveI : (TopologicalSpace.Opens.map g.base ⋙ AsSmall.equiv.functor).IsContinuous
              (Opens.grothendieckTopology T)
              (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T')) :=
            Functor.isContinuous_comp _ _ (Opens.grothendieckTopology T)
              (Opens.grothendieckTopology T') _
          haveI : (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
              AsSmall.equiv.functor).IsContinuous
              (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T))
              (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T')) :=
            Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology T) _
          have hehom : ∀ t : (ringCatSheaf
                (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U),
              ((Classical.choose (Sheaf.ringedDirectImage_precomposition
                (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).hom.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U t = t := by
            intro t
            have hspec := Classical.choose_spec (Sheaf.ringedDirectImage_precomposition
              (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                AsSmall.equiv.functor)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)
              (zariskiLiftedCommRingSheaf.{u, u + 1} T').1
            have happ := congrArg (fun f => f.hom.app U t) hspec
            dsimp only [] at happ
            exact happ
          have hinv : ∀ t : (ringCatSheaf ((Sheaf.ringedDirectImage
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).obj
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)).obj.obj U,
              ((Classical.choose (Sheaf.ringedDirectImage_precomposition
                (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).inv.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U t = t := by
            intro t
            have hh2 : ((Classical.choose (Sheaf.ringedDirectImage_precomposition
                (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).inv.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U
                (((Classical.choose (Sheaf.ringedDirectImage_precomposition
                  (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                    AsSmall.equiv.functor)
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).hom.app
                    (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U
                  (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                    ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                      AsSmall.equiv.functor).op.obj U))) =
                (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                  ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                    AsSmall.equiv.functor).op.obj U)) := by
              have hh := congrArg (fun f => f.hom.app U
                  (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                    ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                      AsSmall.equiv.functor).op.obj U)))
                (congrArg (fun F => F.app (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
                  (Iso.hom_inv_id (Classical.choose
                    (Sheaf.ringedDirectImage_precomposition
                      (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                        AsSmall.equiv.functor)
                      (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl))))
              exact hh
            exact (congrArg (fun s => ((Classical.choose
                (Sheaf.ringedDirectImage_precomposition
                  (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                    AsSmall.equiv.functor)
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).inv.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U s)
              (hehom (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U)))).symm.trans hh2
          have hψ := nativeZariskiPushforward_ring_map.{u} g U
          have hs₂ : (((Sheaf.moduleDirectImageRingMap
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0) :
              (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U)) =
              ((zariskiLiftedPresheafRingMap g).app U) (ULift.up r0) := by
            have hh : ((Classical.choose (Sheaf.ringedDirectImage_precomposition
                (AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor)
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)).inv.app
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U
                (((Sheaf.moduleDirectImageRingMap
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)) =
                ((zariskiLiftedPresheafRingMap g).app U) (ULift.up r0) := by
              have hψapp := congrArg (fun f : (ringCatSheaf
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj.obj U ⟶
                  (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj
                    ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                      AsSmall.equiv.functor).op.obj U) =>
                f (ULift.up r0)) hψ
              exact hψapp
            exact (hinv _).symm.trans hh
          have h2 := Sheaf.moduleDirectImageOverDirectImageRing_smul_app
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g) N U
            (((Sheaf.moduleDirectImageRingMap
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)) x
          dsimp only [] at h2
          refine h2.trans ?_
          have hμ := geometricDirectImage_mu_hom_app_pair g
            ((sheafCompose _ (forget CommRingCat.{u + 1})).obj
              (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
            ((SheafOfModules.toSheaf (ringCatSheaf
                (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N) U
            (((Sheaf.moduleDirectImageRingMap
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)) x
          refine (congrArg (fun t => ((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
            (Sheaf.moduleSheafScalarAction (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N)).hom.app
            U t) hμ).trans ?_
          have step1 : ((zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.R.map
                (Sheaf.moduleSheafScalarAction (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N)).hom.app
                U ((((Sheaf.moduleDirectImageRingMap
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)), x) =
              (Sheaf.moduleSheafScalarAction (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 N).hom.app
                ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
                  AsSmall.equiv.functor).op.obj U)
                ((((Sheaf.moduleDirectImageRingMap
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)), x) :=
            rfl
          have step2 := moduleSheafScalarAction_hom_app_pair N _
            (((Sheaf.moduleDirectImageRingMap
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U) (ULift.up r0)) x
          refine step1.trans (step2.trans ?_)
          rw [hs₂]
          rfl
        invFun x := x
        left_inv _ := rfl
        right_inv _ := rfl }))) (by
      intro N₁ N₂ h
      ext U x
      rfl), ?_⟩
  intro N U x
  exact HEq.rfl

/-- The hom-equivalence composite for the morphism towards the sheaf pullback is the
identity, given the right-adjoint identification `ρ` and the unit equations for the two
candidate maps. -/
private theorem liftedModulePullback_hom_inv_of_rho {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules)
    (ρ : Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
          SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) ≅
        (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))
    (ehom : (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M) ⟶
      (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
        ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
          ((nativeZariskiPresheafLift T).obj M)))
    (einf : (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
        ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
          ((nativeZariskiPresheafLift T).obj M)) ⟶
      (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M))
    (key1 : (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom =
      ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩)
    (heq2 : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ((SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g)).map einf =
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)))) :
    ehom ≫ einf = 𝟙 _ := by
  apply ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_id]
  calc (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (ehom ≫ einf)
      = ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M) ≫
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom) ≫
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map einf := by
        rw [Functor.map_comp, Category.assoc]
    _ = (⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)))⟩ : ((nativeZariskiSheafLift T).obj M) ⟶ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)))) ≫
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map einf :=
        congrArg (fun t => t ≫ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map einf) key1
    _ = (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M) := by
        apply SheafOfModules.hom_ext
        show ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app
            ((nativeZariskiPresheafLift T).obj M) ≫
          ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)))) ≫
            (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
        SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).map einf =
          ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
            ((nativeZariskiSheafLift T).obj M)).val
        rw [Category.assoc, ← ρ.inv.naturality einf, ← Category.assoc, heq2]
        have hι : ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)) ≫
            ρ.inv.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)) =
            𝟙 _ := by
          rw [← NatTrans.comp_app, ρ.hom_inv_id, NatTrans.id_app]
        refine (CategoryTheory.Category.assoc _ _ _).trans ?_
        exact (congrArg (fun t => ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
            ((nativeZariskiSheafLift T).obj M)).val ≫ t) hι).trans
          (CategoryTheory.Category.comp_id _)

/-- The hom-equivalence composite for the morphism from the sheafification of the
presheaf pullback is the identity, given the right-adjoint identification `ρ` and the
unit equations for the two candidate maps. -/
private theorem liftedModulePullback_inv_hom_of_rho {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules)
    (ρ : Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
          SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) ≅
        (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))
    (ehom : (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M) ⟶
      (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
        ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
          ((nativeZariskiPresheafLift T).obj M)))
    (einf : (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
        ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
          ((nativeZariskiPresheafLift T).obj M)) ⟶
      (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M))
    (key1 : (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom =
      ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩)
    (heq2 : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ((SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g)).map einf =
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)))) :
    einf ≫ ehom = 𝟙 _ := by
  apply ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).homEquiv _ _).injective
  have hid : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).homEquiv ((nativeZariskiPresheafLift T).obj M) ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) (𝟙 ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)))) =
      (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) := by
    exact Adjunction.homEquiv_id _ _
  rw [hid, Adjunction.homEquiv_unit]
  have step1 : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map (einf ≫ ehom) =
      ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map einf) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map ehom := by
    rw [Functor.map_comp, CategoryTheory.Category.assoc]
  have step2 : ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map einf) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map ehom =
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M))) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map ehom :=
    congrArg (fun t => t ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map ehom) heq2
  have step3 : (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M))) ≫ (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map ehom =
      (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) := by
    have hv : ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M)).val ≫
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
        SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).map ehom =
        (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) ≫ ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) := by
      have happ := congrArg SheafOfModules.Hom.val key1
      exact happ
    have hι : ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) ≫ ρ.hom.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ρ.inv_hom_id, NatTrans.id_app]
    refine (CategoryTheory.Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫ t)
        (ρ.hom.naturality ehom).symm).trans ?_
    refine (CategoryTheory.Category.assoc _ _ _).symm.trans ?_
    rw [hv]
    refine (CategoryTheory.Category.assoc _ _ _).trans ?_
    exact (congrArg (fun t => (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)))).unit.app ((nativeZariskiPresheafLift T).obj M) ≫ t) hι).trans
      (CategoryTheory.Category.comp_id _)
  exact (step1.trans step2).trans step3

/-- Given the right-adjoint identification `ρ` and a morphism `ehom` from the sheaf
pullback of the lifted module satisfying the unit equation, `ehom` sends the sheaf
pullback unit section of a lifted section to the sheafification of the presheaf
pullback unit section. -/
private theorem liftedModulePullback_rho_section_heq {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules)
    (ρ : Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⋙
          SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) ≅
        (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
          PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))
    (hρ : ∀ (N : SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))
        (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (x : ((Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj N).val.obj U),
        HEq ((ρ.hom.app N).app U x) x)
    (ehom : (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M) ⟶
      (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
        ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
          ((nativeZariskiPresheafLift T).obj M)))
    (key1 : (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom =
      ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (s : ((nativeZariskiSheafLift T).obj M).val.obj U) :
    HEq (ehom.val.app ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U)
        ((((Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app _).val.app U s)))
      ((((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
        ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U))
        ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).unit.app _).app U s))) := by
  have hρinv : ∀ (N : SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))
      (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (y : ((((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).obj N).obj U),
      HEq ((ρ.inv.app N).app U y) y := by
    intro N U y
    have h1 := hρ N U ((ρ.inv.app N).app U y)
    have h2 : (ρ.hom.app N).app U ((ρ.inv.app N).app U y) = y := by
      have happ := congrArg (fun f => f.app U) (ρ.inv_hom_id_app N)
      have hsec := congrArg (fun k => k y) happ
      simpa only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
        PresheafOfModules.id_app, ModuleCat.id_apply] using hsec
    exact h1.symm.trans (heq_of_eq h2)
  have happ := congrArg (fun f => f.val.app U) key1
  have hsec := congrArg (fun k => k s) happ
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.comp_apply, Adjunction.comp_unit_app] at hsec
  have hleft : ((Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom).val.app U
        (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val.app U s) =
      ehom.val.app ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U)
        (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val.app U s) := by
    rfl
  rw [hleft] at hsec
  exact (heq_of_eq hsec).trans
    (hρinv ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) U
      ((((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
        ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
          AsSmall.equiv.functor).op.obj U))
        ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).unit.app _).app U s))))

/-- The sheaf pullback on the lifted Zariski ringed site of the lifted module is the
sheafification of the presheaf pullback along the lifted ring map: both are left adjoints
of the direct image, and the comparison carries the sheaf pullback unit section to the
sheafification of the presheaf pullback unit section. -/
private theorem modulePullback_lifted_sheafify_iso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) :
    ∃ e : (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M) ≅
        (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M)),
      ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (s : ((nativeZariskiSheafLift T).obj M).val.obj U),
        HEq (e.hom.val.app ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
              AsSmall.equiv.functor).op.obj U)
            ((((Sheaf.modulePullbackDirectImageAdjunction _ _
              (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app _).val.app U s)))
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
            ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
              AsSmall.equiv.functor).op.obj U))
            ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
              (zariskiLiftedPresheafRingMap g)).unit.app _).app U s))) := by
  obtain ⟨ρ, hρ⟩ := liftedModulePullback_rightAdjointIso g
  let ehom : ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)) ⟶ ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) :=
    ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv _ _).symm
      ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩
  let einf : ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))) ⟶ ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M)) :=
    ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).homEquiv _ _).symm
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M))))
  have key1 : (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
        ((nativeZariskiSheafLift T).obj M) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map ehom =
      ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩ := by
    have hk : (Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv _ _ ehom =
        ⟨(((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        ρ.inv.app ((PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).obj
          ((PresheafOfModules.pullback.{u + 1} (zariskiLiftedPresheafRingMap g)).obj
            ((nativeZariskiPresheafLift T).obj M))))⟩ :=
      Equiv.apply_symm_apply _ _
    rwa [Adjunction.homEquiv_unit] at hk
  have heq2 : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).unit.app
          ((nativeZariskiPresheafLift T).obj M) ≫
        (((SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1) ⋙
        PresheafOfModules.restrictScalars
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)) ⋙
      PresheafOfModules.pushforward (zariskiLiftedPresheafRingMap g))).map einf =
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
        ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M))) := by
    have he : (((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (zariskiLiftedPresheafRingMap g)).comp
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))).homEquiv _ _ einf =
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).unit.app
          ((nativeZariskiSheafLift T).obj M)).val ≫
          ρ.hom.app ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiSheafLift T).obj M))) :=
      Equiv.apply_symm_apply _ _
    rwa [Adjunction.homEquiv_unit] at he
  refine ⟨⟨ehom, einf, liftedModulePullback_hom_inv_of_rho g M ρ ehom einf key1 heq2,
    liftedModulePullback_inv_hom_of_rho g M ρ ehom einf key1 heq2⟩, ?_⟩
  intro U s
  exact liftedModulePullback_rho_section_heq g M ρ hρ ehom key1 U s

/-- The mate under the scheme and lifted Zariski pullback/direct-image adjunctions of the ordinary
direct-image comparison for native Zariski modules, characterized on sections by the presheaf
comparison and the sheafification units. -/
def nativeZariskiLift_pullback {T' T : Scheme.{u}} (g : T' ⟶ T) :
    nativeZariskiModuleLift T ⋙
      Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ⟶
      Scheme.Modules.pullback g ⋙ nativeZariskiModuleLift T' :=
  (CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm
    (nativeZariskiModuleLift_pushforward g).choose.hom

/-- The lifted unit exhibits the lift of the native pullback as universal, even for
maps into modules whose sections need not be small in the native universe. -/
private theorem nativeZariskiSheafLift_pullback_unit_bijective {T' T : Scheme.{u}}
    (g : T' ⟶ T)
    (γ : Scheme.Modules.pushforward g ⋙ nativeZariskiSheafLift T ≅
      nativeZariskiSheafLift T' ⋙
        Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
    (hγ : ∀ (P : T'.Modules) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (s : ((nativeZariskiSheafLift T).obj ((Scheme.Modules.pushforward g).obj P)).val.obj U),
      HEq ((γ.hom.app P).val.app U s) s)
    (M : T.Modules)
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) :
    Function.Bijective (fun k :
      (nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M) ⟶ N =>
      ((nativeZariskiSheafLift T).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫
        γ.hom.app ((Scheme.Modules.pullback g).obj M)) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map k) := by
  let adj₁ := Scheme.Modules.pullbackPushforwardAdjunction g
  let adj₂ := Sheaf.modulePullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
  obtain ⟨e₁, he₁⟩ := modulePullback_lifted_sheafify_iso g M
  obtain ⟨e₂, he₂⟩ := pullback_liftedPresheafLift_iso g M
  let e : (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((nativeZariskiSheafLift T).obj M) ≅
      (nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M) :=
    e₁ ≪≫ e₂ ≪≫
      TauCeti.SheafOfModules.sheafificationIso
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
        ((nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M))
  have hu : adj₂.homEquiv _ _ (((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M) =
      (nativeZariskiSheafLift T).map (adj₁.unit.app M) ≫
        γ.hom.app ((Scheme.Modules.pullback g).obj M) := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_mateEquiv_symm adj₁ adj₂ γ.hom M).symm
  have hE3 : ∀ (W : (AsSmall.{u + 1} T'.Opens)ᵒᵖ)
      (t : ((nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M)).obj W),
      (TauCeti.SheafOfModules.sheafificationIso _
        ((nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M))).hom.val.app W
        ((((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
            W) t) = t := by
    intro W t
    have htri := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
      (P := (nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M))
      (M := (nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M))
      (CategoryStruct.id _)
    have hId := CategoryTheory.Functor.map_id
      (self := PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj))
      (X := (nativeZariskiPresheafLift T').obj ((Scheme.Modules.pullback g).obj M))
    erw [hId, CategoryTheory.Category.id_comp] at htri
    have happ := congrArg (fun f => f.app W) htri
    have hElem := congrArg (fun g => g t) happ
    exact hElem
  have hμeq : e.hom = ((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M := by
    apply (adj₂.homEquiv _ _).injective
    have hu' := hu
    simp only [Functor.comp_obj] at hu'
    rw [hu', Adjunction.homEquiv_unit]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    obtain ⟨s0⟩ := s
    have hstep1 : e₁.hom.val.app
          ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
            AsSmall.equiv.functor).op.obj U)
          (((adj₂.unit.app _).val.app U (ULift.up s0))) =
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit.app _).app
          ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
            AsSmall.equiv.functor).op.obj U))
          ((((PresheafOfModules.pullbackPushforwardAdjunction.{u + 1}
            (zariskiLiftedPresheafRingMap g)).unit.app
              ((nativeZariskiPresheafLift T).obj M)).app U (ULift.up.{u + 1} s0)))) :=
      eq_of_heq (he₁ U (ULift.up s0))
    have hstep2 := eq_of_heq (he₂ U (ULift.up s0))
    have hL : e.hom.val.app
          ((AsSmall.equiv.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙
            AsSmall.equiv.functor).op.obj U)
          (((adj₂.unit.app _).val.app U (ULift.up s0))) =
        ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app
          (AsSmall.down.obj U.unop) s0) := by
      show (TauCeti.SheafOfModules.sheafificationIso _
          ((nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M))).hom.val.app _
          (e₂.hom.val.app _ (e₁.hom.val.app _ _)) = _
      rw [hstep1, hstep2]
      exact hE3 _ _
    have hR : HEq (((nativeZariskiSheafLift T).map (adj₁.unit.app M) ≫
          γ.hom.app ((Scheme.Modules.pullback g).obj M)).val.app U (ULift.up s0))
        (ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app
          (AsSmall.down.obj U.unop) s0)) :=
      hγ ((Scheme.Modules.pullback g).obj M) U (ULift.up _)
    apply eq_of_heq
    exact hL.heq.trans hR.symm
  have hiso : IsIso (((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M) := by
    rw [← hμeq]
    infer_instance
  haveI := hiso
  have hΦ : (fun k :
        (nativeZariskiSheafLift T').obj ((Scheme.Modules.pullback g).obj M) ⟶ N =>
      ((nativeZariskiSheafLift T).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫
        γ.hom.app ((Scheme.Modules.pullback g).obj M)) ≫
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map k) =
      fun k => adj₂.homEquiv _ _ ((((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M) ≫ k) := by
    funext k
    rw [adj₂.homEquiv_naturality_right, hu]
  rw [hΦ]
  refine (adj₂.homEquiv _ _).bijective.comp ⟨fun a b hab => ?_, fun k => ?_⟩
  · have h := congrArg
      (fun k => inv (((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M) ≫ k) hab
    simp only [← CategoryTheory.Category.assoc, IsIso.inv_hom_id,
      CategoryTheory.Category.id_comp] at h
    exact h
  · exact ⟨inv (((CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom).app M) ≫ k, by
      simp [← CategoryTheory.Category.assoc]⟩

/-- The native Zariski sheaf lift commutes with pullback, characterized as the mate of the
direct-image comparison. For every morphism `g : T′ → T` of schemes there is a unique natural
isomorphism from the sheaf lift on `T` followed by the pullback on the lifted Zariski ringed sites
to the scheme pullback followed by the sheaf lift on `T′`; it is the mate under the scheme and
lifted Zariski pullback/direct-image adjunctions of `nativeZariskiSheafLift_pushforward g`, whose
sectionwise action is the identity on lifted sections via the presheaf comparison `α` and the
adjunction units. The mate condition pins the isomorphism uniquely and eliminates the
multiplication-by--1 ambiguity. -/
private theorem nativeZariskiSheafLift_pullback_comparison {T' T : Scheme.{u}} (g : T' ⟶ T) :
    ∃ e : nativeZariskiSheafLift T ⋙
        Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ≅
      Scheme.Modules.pullback g ⋙ nativeZariskiSheafLift T',
      e.hom = (CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm
        (nativeZariskiSheafLift_pushforward g).choose.hom := by
  let adj₁ := Scheme.Modules.pullbackPushforwardAdjunction g
  let adj₂ := Sheaf.modulePullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
  let γ := (nativeZariskiSheafLift_pushforward g).choose
  let μ := (CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom
  haveI : IsIso μ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    apply isIso_of_coyoneda_map_bijective
    intro N
    apply (Function.Bijective.of_comp_iff'
      (adj₂.homEquiv ((nativeZariskiSheafLift T).obj M) N).bijective _).mp
    have hu : adj₂.homEquiv ((nativeZariskiSheafLift T).obj M)
        ((Scheme.Modules.pullback g ⋙ nativeZariskiSheafLift T').obj M) (μ.app M) =
        (nativeZariskiSheafLift T).map (adj₁.unit.app M) ≫
          γ.hom.app ((Scheme.Modules.pullback g).obj M) := by
      rw [Adjunction.homEquiv_unit]
      exact (unit_mateEquiv_symm adj₁ adj₂ γ.hom M).symm
    simp only [Function.comp_def, adj₂.homEquiv_naturality_right, hu]
    refine nativeZariskiSheafLift_pullback_unit_bijective g γ ?_ M N
    intro P U s
    exact ((nativeZariskiSheafLift_pushforward g).choose_spec P U s).trans
      ((nativeZariskiPresheafLift_pushforward g).choose_spec P U s)
  exact ⟨asIso μ, rfl⟩

/-- Surjectivity on sections of the mate pulling back along `g`: every section of the scheme
pullback of `M` lifted to `T'` at an open `W` of the lifted site is hit by the mate from the
module pullback of the lifted `M`. This is the generator computation for the mate: on
generators it is the identity on lifted sections, via the direct-image comparison, the scheme
pullback sections and the counit of the module pullback adjunction. -/
private theorem nativeZariskiSheafLift_pullback_comparison_surjective {T' T : Scheme.{u}}
    (g : T' ⟶ T) (M : T.Modules) (W : (AsSmall.{u + 1} T'.Opens)ᵒᵖ) :
    Function.Surjective
      ⇑(ModuleCat.Hom.hom ((((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm
        (nativeZariskiSheafLift_pushforward g).choose.hom).app M).val.app W)) := by
  obtain ⟨e, h⟩ := nativeZariskiSheafLift_pullback_comparison g
  rw [← h]
  exact (Stacks.SheafOfModules.bijective_app_of_isIso (e.hom.app M) W).2

/-- Injectivity on sections of the mate pulling back along `g`: a section of the module
pullback of the lifted `M` at an open `W` of the lifted site mapping to zero under the mate
is zero. This is the relations computation for the mate: both sides are sheafifications of
the same presheaf tensor pullback, up to the universe lift, so the kernel relations agree. -/
private theorem nativeZariskiSheafLift_pullback_comparison_injective {T' T : Scheme.{u}}
    (g : T' ⟶ T) (M : T.Modules) (W : (AsSmall.{u + 1} T'.Opens)ᵒᵖ) :
    Function.Injective
      ⇑(ModuleCat.Hom.hom ((((CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm
        (nativeZariskiSheafLift_pushforward g).choose.hom).app M).val.app W)) := by
  obtain ⟨e, h⟩ := nativeZariskiSheafLift_pullback_comparison g
  rw [← h]
  exact (Stacks.SheafOfModules.bijective_app_of_isIso (e.hom.app M) W).1

/-- The native Zariski module lift commutes with pullback: the comparison is the transport of the
characterized sheaf-lift comparison along the canonical sheafification isomorphisms from the sheaf
lift to the module lift. For every `g : T′ → T` the isomorphism is uniquely determined as
`τT ⋙ pullback ≪≫ eS ≪≫ pullback ⋙ τT′⁻¹` where `eS` is the canonical sheaf comparison above
and `τT, τT′` are the sheafification isomorphisms. -/
private theorem nativeZariskiModuleLift_pullback_comparison {T' T : Scheme.{u}} (g : T' ⟶ T) :
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
    let eS := Classical.choose (nativeZariskiSheafLift_pullback_comparison g)
    let τT : nativeZariskiModuleLift T ≅ nativeZariskiSheafLift T :=
      NatIso.ofComponents
        (fun M => TauCeti.SheafOfModules.sheafificationIso
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((nativeZariskiSheafLift T).obj M))
        (by
          intro M N h
          exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
            ((nativeZariskiSheafLift T).map h))
    let τT' : nativeZariskiModuleLift T' ≅ nativeZariskiSheafLift T' :=
      NatIso.ofComponents
        (fun M => TauCeti.SheafOfModules.sheafificationIso
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
          ((nativeZariskiSheafLift T').obj M))
        (by
          intro M N h
          exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
            ((nativeZariskiSheafLift T').map h))
    ∃ e : nativeZariskiModuleLift T ⋙ Sheaf.modulePullback.{u + 1} _ _ φ ≅
        Scheme.Modules.pullback g ⋙ nativeZariskiModuleLift T',
      e = (Functor.isoWhiskerRight τT (Sheaf.modulePullback.{u + 1} _ _ φ)) ≪≫ eS ≪≫
        (Functor.isoWhiskerLeft (Scheme.Modules.pullback g) τT').symm := by
  exact ⟨_, rfl⟩

/-- The chosen direct-image comparison for the native Zariski module lift has the same hom as
the transport of the sheaf-lift direct-image comparison along the sheafification isomorphisms:
both satisfy the sectionwise characterization by the presheaf comparison and the sheafification
units, and morphisms out of a sheafification are determined by their restriction along the unit. -/
private theorem nativeZariskiModuleLift_pushforward_choose_hom_eq {T' T : Scheme.{u}} (g : T' ⟶ T) :
    let τT : nativeZariskiModuleLift T ≅ nativeZariskiSheafLift T :=
      NatIso.ofComponents
        (fun M => TauCeti.SheafOfModules.sheafificationIso
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
          ((nativeZariskiSheafLift T).obj M))
        (by
          intro M N h
          exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
            ((nativeZariskiSheafLift T).map h))
    let τT' : nativeZariskiModuleLift T' ≅ nativeZariskiSheafLift T' :=
      NatIso.ofComponents
        (fun M => TauCeti.SheafOfModules.sheafificationIso
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
          ((nativeZariskiSheafLift T').obj M))
        (by
          intro M N h
          exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
            ((nativeZariskiSheafLift T').map h))
    let γ := (nativeZariskiSheafLift_pushforward g).choose
    (nativeZariskiModuleLift_pushforward g).choose.hom =
      ((Functor.isoWhiskerLeft (Scheme.Modules.pushforward g) τT) ≪≫ γ ≪≫
        (Functor.isoWhiskerRight τT'
          (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm).hom := by
  intro τT τT' γ
  let β' : Scheme.Modules.pushforward g ⋙ nativeZariskiModuleLift T ≅
      nativeZariskiModuleLift T' ⋙
        Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g) :=
    (Functor.isoWhiskerLeft (Scheme.Modules.pushforward g) τT) ≪≫ γ ≪≫
      (Functor.isoWhiskerRight τT'
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm
  let eX : T'.Opens ≌ AsSmall.{u + 1} T'.Opens := AsSmall.equiv
  let eS : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let F := eS.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ eX.functor
  let RX := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1
  let RS := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let JX := nativeZariskiPresheafLift T'
  let JS := nativeZariskiPresheafLift T
  let ηX := (PresheafOfModules.sheafificationAdjunction (𝟙 RX.obj)).unit
  let ηS := (PresheafOfModules.sheafificationAdjunction (𝟙 RS.obj)).unit
  let α := (nativeZariskiPresheafLift_pushforward g).choose
  have hspec := (nativeZariskiModuleLift_pushforward g).choose_spec
  dsimp only at hspec
  have hγspec := (nativeZariskiSheafLift_pushforward g).choose_spec
  dsimp only at hγspec
  have hβ'eq : ∀ (M : T'.Modules) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (s : (JS.obj ((Scheme.Modules.pushforward g).obj M)).obj U),
      HEq ((β'.hom.app M).val.app U
        ((ηS.app (JS.obj ((Scheme.Modules.pushforward g).obj M))).app U s))
        ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
    intro M U s
    have h1 : (((Functor.isoWhiskerLeft (Scheme.Modules.pushforward g) τT).hom.app M).val.app U
        ((ηS.app (JS.obj ((Scheme.Modules.pushforward g).obj M))).app U s)) = s := by
      have htri := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := RS) (P := JS.obj ((Scheme.Modules.pushforward g).obj M))
        (M := (nativeZariskiSheafLift T).obj ((Scheme.Modules.pushforward g).obj M))
        (CategoryStruct.id _)
      have hId := CategoryTheory.Functor.map_id
        (self := PresheafOfModules.sheafification (𝟙 RS.obj))
        (X := JS.obj ((Scheme.Modules.pushforward g).obj M))
      erw [hId, CategoryTheory.Category.id_comp] at htri
      have happ := congrArg (fun f => f.app U) htri
      have hElem := congrArg (fun g => g s) happ
      exact hElem
    have h2 : ((γ.hom.app M).val.app U s) = ((α.hom.app M).app U s) := by
      exact eq_of_heq (hγspec M U s)
    have h3 : (((Functor.isoWhiskerRight τT' (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm.hom.app M).val.app U
        ((α.hom.app M).app U s)) =
      ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
      have htriX := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := RX) (P := JX.obj M)
        (M := (nativeZariskiSheafLift T').obj M)
        (CategoryStruct.id _)
      have hIdX := CategoryTheory.Functor.map_id
        (self := PresheafOfModules.sheafification (𝟙 RX.obj))
        (X := JX.obj M)
      erw [hIdX, CategoryTheory.Category.id_comp] at htriX
      have happX := congrArg (fun f => f.app (F.op.obj U)) htriX
      have hElemX := congrArg (fun g => g ((α.hom.app M).app U s)) happX
      have hHom : (((τT'.hom.app M).val.app (F.op.obj U))
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) =
          ((α.hom.app M).app U s) := hElemX
      have hMap : (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (τT'.hom.app M)).val.app U
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) =
          ((α.hom.app M).app U s) := by
        show (((τT'.hom.app M).val.app (F.op.obj U))
            ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s))) = _
        exact hHom
      have hInv := Iso.hom_inv_id (Functor.isoWhiskerRight τT' (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)))
      have happM := congrArg (fun f => f.app M) hInv
      have hValInv := congrArg (fun f => f.val) happM
      have happInv := congrArg (fun f => f.app U) hValInv
      have hElemInv := congrArg (fun g => g ((ηX.app (JX.obj M)).app (F.op.obj U)
        ((α.hom.app M).app U s))) happInv
      have hCancel : (((Functor.isoWhiskerRight τT' (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm.hom.app M).val.app U
          (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (τT'.hom.app M)).val.app U
            ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)))) =
          ((ηX.app (JX.obj M)).app (F.op.obj U) ((α.hom.app M).app U s)) := by
        exact hElemInv
      rw [hMap] at hCancel
      exact hCancel
    show HEq (((Functor.isoWhiskerRight τT' (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).symm.hom.app M).val.app U
        ((γ.hom.app M).val.app U
          (((Functor.isoWhiskerLeft (Scheme.Modules.pushforward g) τT).hom.app M).val.app U
            ((ηS.app (JS.obj ((Scheme.Modules.pushforward g).obj M))).app U s)))) _
    rw [h1, h2, h3]
    exact HEq.rfl
  apply NatTrans.ext
  funext M
  refine Stacks.PresheafOfModules.sheafification_hom_ext
    (M := JS.obj ((Scheme.Modules.pushforward g).obj M))
    (f := (nativeZariskiModuleLift_pushforward g).choose.hom.app M)
    (g := β'.hom.app M) ?_
  ext U s
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply]
  exact eq_of_heq ((hspec M U s).trans (hβ'eq M U s).symm)

/-- The mate `nativeZariskiLift_pullback g` is the hom of the comparison
`nativeZariskiModuleLift_pullback_comparison g`: the two agree because both are determined
by their action on the lifted sections and the sheafification units. Both sides are the mate of
the characterized direct-image comparison `β = τS ≪≫ γ ≪≫ τX⁻¹`, where `γ` is the sheaf
direct-image comparison whose sectionwise action is the identity on lifted sections via `α` and
`τ` are the sheafification isomorphisms; functoriality of `mateEquiv` gives equality of the two
transports. -/
private theorem nativeZariskiLift_pullback_eq_comparison {T' T : Scheme.{u}} (g : T' ⟶ T) :
    nativeZariskiLift_pullback g =
      (Classical.choose (nativeZariskiModuleLift_pullback_comparison g)).hom := by
  let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
  let adj₁ := Scheme.Modules.pullbackPushforwardAdjunction g
  let adj₂ := Sheaf.modulePullbackDirectImageAdjunction _ _ φ
  let τT : nativeZariskiModuleLift T ≅ nativeZariskiSheafLift T :=
    NatIso.ofComponents
      (fun M => TauCeti.SheafOfModules.sheafificationIso
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
        ((nativeZariskiSheafLift T).obj M))
      (by
        intro M N h
        exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          ((nativeZariskiSheafLift T).map h))
  let τT' : nativeZariskiModuleLift T' ≅ nativeZariskiSheafLift T' :=
    NatIso.ofComponents
      (fun M => TauCeti.SheafOfModules.sheafificationIso
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
        ((nativeZariskiSheafLift T').obj M))
      (by
        intro M N h
        exact TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          ((nativeZariskiSheafLift T').map h))
  let γ := (nativeZariskiSheafLift_pushforward g).choose
  let β' : Scheme.Modules.pushforward g ⋙ nativeZariskiModuleLift T ≅
      nativeZariskiModuleLift T' ⋙ Sheaf.moduleDirectImage φ :=
    (Functor.isoWhiskerLeft (Scheme.Modules.pushforward g) τT) ≪≫ γ ≪≫
      (Functor.isoWhiskerRight τT' (Sheaf.moduleDirectImage φ)).symm
  have hβ : (nativeZariskiModuleLift_pushforward g).choose.hom = β'.hom :=
    nativeZariskiModuleLift_pushforward_choose_hom_eq g
  have hγ : (CategoryTheory.mateEquiv adj₁ adj₂).symm γ.hom =
      (Classical.choose (nativeZariskiSheafLift_pullback_comparison g)).hom := by
    have h := Classical.choose_spec (nativeZariskiSheafLift_pullback_comparison g)
    exact h.symm
  have hmod : (Classical.choose (nativeZariskiModuleLift_pullback_comparison g)).hom =
      Functor.whiskerRight τT.hom
          (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) ≫
        (Classical.choose (nativeZariskiSheafLift_pullback_comparison g)).hom ≫
        Functor.whiskerLeft (Scheme.Modules.pullback g) τT'.inv := by
    have h := Classical.choose_spec (nativeZariskiModuleLift_pullback_comparison g)
    dsimp only at h
    rw [h]
    simp only [τT, τT', Iso.trans_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_inv, Iso.symm_hom]
  have hmate := Stacks.CategoryTheory.Adjunction.mateEquiv_symm_whisker adj₁ adj₂ τT.symm τT'.symm
    γ.hom
  have hβ' : β'.hom =
      Functor.whiskerLeft (Scheme.Modules.pushforward g) τT.hom ≫ γ.hom ≫
        Functor.whiskerRight τT'.inv (Sheaf.moduleDirectImage φ) := by
    simp [β']
  unfold nativeZariskiLift_pullback
  rw [hβ, hβ']
  simp only [Iso.symm_inv, Iso.symm_hom] at hmate
  rw [hmate, hmod]
  exact congrArg
    (fun x => Functor.whiskerRight τT.hom
        (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) ≫
      x ≫ Functor.whiskerLeft (Scheme.Modules.pullback g) τT'.inv) hγ

/-- The mate under the scheme and lifted Zariski pullback/direct-image adjunctions of the ordinary
direct-image comparison, characterized by the lifted sections and sheafification units, is a
monomorphism. -/
private theorem nativeZariskiLift_pullback_mono {T' T : Scheme.{u}} (g : T' ⟶ T) :
    Mono (nativeZariskiLift_pullback g) := by
  have hiso : IsIso (nativeZariskiLift_pullback g) := by
    rw [nativeZariskiLift_pullback_eq_comparison g]
    infer_instance
  infer_instance

/-- The mate under the scheme and lifted Zariski pullback/direct-image adjunctions of the ordinary
direct-image comparison, characterized by the lifted sections and sheafification units, is an
epimorphism. -/
private theorem nativeZariskiLift_pullback_epi {T' T : Scheme.{u}} (g : T' ⟶ T) :
    Epi (nativeZariskiLift_pullback g) := by
  have hiso : IsIso (nativeZariskiLift_pullback g) := by
    rw [nativeZariskiLift_pullback_eq_comparison g]
    infer_instance
  infer_instance

/-- The mate of the direct-image comparison for native Zariski modules is invertible. -/
@[blueprint "native_zariski_module_lift_pullback"]
theorem nativeZariskiLift_pullback_isIso {T' T : Scheme.{u}} (g : T' ⟶ T) :
    IsIso (nativeZariskiLift_pullback g) := by
  letI : Mono (nativeZariskiLift_pullback g) := nativeZariskiLift_pullback_mono g
  letI : Epi (nativeZariskiLift_pullback g) := nativeZariskiLift_pullback_epi g
  exact isIso_of_mono_of_epi (nativeZariskiLift_pullback g)

/-- The native Zariski lift pullback comparison is the mate of the direct-image
comparison `nativeZariskiModuleLift_pushforward`: applying the mate equivalence
for the scheme and lifted Zariski adjunctions to it returns that comparison. -/
theorem nativeZariskiLift_pullback_mateEquiv {T' T : Scheme.{u}} (g : T' ⟶ T) :
    CategoryTheory.mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
        (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback g)) =
      TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward g).choose.hom :=
  Equiv.apply_symm_apply _ _

attribute [instance] nativeZariskiLift_pullback_isIso

end HodgeAtoms.Stack
