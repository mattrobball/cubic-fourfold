module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import StacksFrontier.CategoryTheory.Adjunction.MateSheafSections
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
/-!
# The étale kernel of a square-zero thickening
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Membership in a module image on an étale chart can be tested on the identity
chart of the source after pullback, for any identification of the pulled-back unit. -/
theorem chartIdeal_postcomp_range {P T : Scheme.{u}} (t : T ⟶ P) [Etale t]
    {M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))}
    (j : M ⟶ SheafOfModules.unit (ringCatSheaf (EtaleRing P))) (y : Γ(T, ⊤)) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap t) (SDM P) (SDM T)
    let F := Sheaf.modulePullback.{u+1} _ _ g
    ∀ (b : F.obj (SheafOfModules.unit (ringCatSheaf (EtaleRing P))) ≅
        SheafOfModules.unit (ringCatSheaf (EtaleRing T))),
      (∃ z, (F.map j ≫ b.hom).val.app (op (schemeEtaleObj T (𝟙 T))) z =
        schemeEtaleRingEquiv T (𝟙 T) y) →
      ∃ z, j.val.app (op (schemeEtaleObj P t)) z = schemeEtaleRingEquiv P t y := by
  intro g F b h
  let g0 : StackInGroupoids.Hom (schemeStack T) (schemeStack P) := schemeStackMap t
  have hg0 : IsRepresentableWith (HoldsViaSome @Etale) g0 :=
    (schemeEtaleObj P t).isEtale
  have := etalePostcomp_isContinuous (schemeStack_isDeligneMumford P) (schemeStack_isDeligneMumford T) g0 hg0
  let φ := etalePostcompRingCatIso (schemeStack_isDeligneMumford P) (schemeStack_isDeligneMumford T) g0 hg0
  let G := etalePostcompFunctor g0 hg0
  let U_R : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)) :=
    SheafOfModules.unit (ringCatSheaf (EtaleRing P))
  let U_S : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing T)) :=
    SheafOfModules.unit (ringCatSheaf (EtaleRing T))
  let Pm := SheafOfModules.pushforward.{u+1} (F := G) φ.hom
  let W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    schemeEtaleObj T (𝟙 T)
  let V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor := G.obj W
  obtain ⟨e⟩ := etaleModulePullback_iso_pushforward (schemeStack_isDeligneMumford P) (schemeStack_isDeligneMumford T) g0 hg0
  let βlin :=
    ((b.hom.val.app (op W)).hom).comp
      ((e.inv.app U_R).val.app (op W)).hom
  have hWv : W.v = Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor :=
    schemeEtaleComparisonFunctor_id_obj_v T
  have hvChart : HEq ((G.obj W).v) (W.v.vcomp g0) :=
    etalePostcompFunctor_obj_chartMap g0 hg0 W
  have hvEq : W.v.vcomp g0 = (schemeEtaleObj P t).v := by
    change W.v.vcomp g0 = schemeStackMap t
    rw [hWv]
    exact Category.id_comp (obj := StackInGroupoids.{u}) (schemeStackMap t)
  have hv : HEq ((G.obj W).v) (schemeEtaleObj P t).v :=
    hvChart.trans (heq_of_eq hvEq)
  have hobj : (G.obj W) = schemeEtaleObj P t := by
    have obj_eq : ∀ (Y₁ Y₂ : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor),
        Y₁.V = Y₂.V → HEq Y₁.v Y₂.v → Y₁ = Y₂ := by
      intro Y₁ Y₂ hV hv
      cases Y₁ with | mk V₁ v₁ h₁ =>
      cases Y₂ with | mk V₂ v₂ h₂ =>
      dsimp only at hV hv
      subst hV
      have hv' : v₁ = v₂ := eq_of_heq hv
      subst hv'
      rfl
    have hV : (G.obj W).V = (schemeEtaleObj P t).V := by
      rw [etalePostcompFunctor_obj_underlying g0 hg0 W]
      rfl
    exact obj_eq _ _ hV hv
  obtain ⟨z, hz⟩ := h
  let z0 : M.val.obj (op V) := (e.hom.app M).val.app (op W) z
  let x : (ringCatSheaf (EtaleRing P)).obj.obj (op V) := j.val.app (op V) z0
  have hPj : ((Pm.map j).val.app (op W)) z0 = x := by
    rfl
  let yT : (ringCatSheaf (EtaleRing T)).obj.obj (op W) := schemeEtaleRingEquiv T (𝟙 T) y
  have hβx : βlin x = yT := by
    have hnat_mor := e.hom.naturality j
    have hnat_s := Stacks.CategoryTheory.SheafOfModules.comp_val_app_eq
      hnat_mor (op W) z
    have cancel_comp_id : ∀ {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing T))}
        {f : A ⟶ B} {g : B ⟶ A}, f ≫ g = 𝟙 A →
        ∀ (W' : (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)ᵒᵖ)
          (y' : A.val.obj W'), g.val.app W' (f.val.app W' y') = y' := by
      intro A B f g hfg W' y'
      have hc := Stacks.CategoryTheory.SheafOfModules.comp₂_val_app f g W' y'
      rw [← hc, hfg]
      rfl
    have hPj_exp : ((Pm.map j).val.app (op W))
        (((e.hom.app M).val.app (op W)) z) = x := hPj
    have h1 := congrArg
      (fun y' => ((e.inv.app U_R).val.app (op W)) y') hnat_s
    rw [hPj_exp] at h1
    have h2 := cancel_comp_id (e.hom_inv_id_app U_R) (op W)
      (((F.map j).val.app (op W)) z)
    rw [h2] at h1
    have hz' := hz
    rw [Stacks.CategoryTheory.SheafOfModules.comp₂_val_app] at hz'
    rw [h1] at hz'
    exact hz'
  let φW : (ringCatSheaf (EtaleRing T)).obj.obj (op W) →+*
      (ringCatSheaf (EtaleRing P)).obj.obj (op V) :=
    (φ.hom.hom.app (op W)).hom
  let φWinv : (ringCatSheaf (EtaleRing P)).obj.obj (op V) →+*
      (ringCatSheaf (EtaleRing T)).obj.obj (op W) :=
    (φ.inv.hom.app (op W)).hom
  have hφWinv : ∀ t' : (ringCatSheaf (EtaleRing P)).obj.obj (op V), φW (φWinv t') = t' := by
    intro t'
    have h := congrArg (fun m => ((m.hom.app (op W)).hom t'))
      (Iso.inv_hom_id φ)
    exact h
  let oneR : (Pm.obj U_R).val.obj (op W) :=
    show (Pm.obj U_R).val.obj (op W) from
      (1 : (ringCatSheaf (EtaleRing P)).obj.obj (op V))
  let v : (ringCatSheaf (EtaleRing T)).obj.obj (op W) := βlin oneR
  have hmul : ∀ s : (ringCatSheaf (EtaleRing T)).obj.obj (op W),
      βlin (φW s) = s * v := by
    intro s
    have hmap := βlin.map_smul s oneR
    have hsmul1 : s • oneR = φW s := by
      change (φW s) • (1 : (ringCatSheaf (EtaleRing P)).obj.obj (op V)) = φW s
      simp
    have hsmul2 : s • βlin oneR = s * v := by
      simp only [smul_eq_mul, v]
    rw [hsmul1, hsmul2] at hmap
    exact hmap
  let sw : (ringCatSheaf (EtaleRing T)).obj.obj (op W) := φWinv x
  have hxphi : φW sw = x := hφWinv x
  have hyT : yT = sw * v := by
    have h := hβx
    rw [← hxphi] at h
    rw [hmul sw] at h
    exact h.symm
  let rT : ↥((structurePresheaf (schemeStack T).toSchPseudofunctor).obj (op W)) :=
    (representedGlobalSectionsEvaluation T).symm y
  let rT0 : ↥((structurePresheaf (schemeStack P).toSchPseudofunctor).obj
      (op (schemeEtaleObj P t))) :=
    (representedGlobalSectionsEvaluation T).symm y
  let eStruct : (structurePresheaf (schemeStack T).toSchPseudofunctor).obj (op W) =
      (structurePresheaf (schemeStack P).toSchPseudofunctor).obj (op V) :=
    etalePostcomp_structurePresheaf_obj g0 hg0 W
  let rV : ↥((structurePresheaf (schemeStack P).toSchPseudofunctor).obj (op V)) :=
    (eqToHom eStruct).hom rT0
  let tsV : (ringCatSheaf (EtaleRing P)).obj.obj (op V) :=
    (toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor)
      (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op V) rV
  have hring : φW yT = tsV := by
    have h := etalePostcompRingCatIso_hom_app_toSheafify (schemeStack_isDeligneMumford P) (schemeStack_isDeligneMumford T) g0 hg0 W rT
    have hleft : (toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
        (structurePresheaf (schemeStack T).toSchPseudofunctor)).app (op W) rT = yT := by
      exact (schemeEtaleRingEquiv_apply T (𝟙 T) y).symm
    rw [hleft] at h
    change φW yT = tsV at h
    exact h
  have hφy : φW yT = x * φW v := by
    rw [show yT = sw * v from hyT]
    rw [map_mul]
    rw [hxphi]
  let w : (ringCatSheaf (EtaleRing P)).obj.obj (op V) := φW v
  let z' : M.val.obj (op V) := w • z0
  have hjz' : j.val.app (op V) z' = φW yT := by
    calc
      j.val.app (op V) (w • z0)
          = w • (j.val.app (op V) z0) := by
            simp
      _ = w * x := by
            simp only [smul_eq_mul, x]
      _ = x * w :=
            mul_comm (show (EtaleRing P).obj.obj (op V) from w)
              (show (EtaleRing P).obj.obj (op V) from x)
      _ = φW yT := by rw [hφy]
  let V0 := schemeEtaleObj P t
  let θ : V0 ⟶ V := eqToHom hobj.symm
  let zfinal : M.val.obj (op V0) := M.val.map θ.op z'
  refine ⟨zfinal, ?_⟩
  have hnatj : j.val.app (op V0) zfinal =
      ((ringCatSheaf (EtaleRing P)).obj.map θ.op) (j.val.app (op V) z') := by
    have h := PresheafOfModules.naturality_apply j.val θ.op z'
    have hunit :
        ((SheafOfModules.unit (ringCatSheaf (EtaleRing P))).val.map θ.op) (j.val.app (op V) z') =
          ((ringCatSheaf (EtaleRing P)).obj.map θ.op) (j.val.app (op V) z') := rfl
    rw [hunit] at h
    exact h
  have hPmap : ((structurePresheaf (schemeStack P).toSchPseudofunctor).map θ.op) rV = rT0 := by
    have aux : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
        (hA : A = B)
        (h' : (structurePresheaf (schemeStack P).toSchPseudofunctor).obj (op A) =
          (structurePresheaf (schemeStack P).toSchPseudofunctor).obj (op B))
        (r : ↥((structurePresheaf (schemeStack P).toSchPseudofunctor).obj (op A))),
        ((structurePresheaf (schemeStack P).toSchPseudofunctor).map (eqToHom hA).op)
          ((eqToHom h').hom r) = r := by
      rintro A B rfl h' r
      cases h'
      simp
    exact aux hobj.symm eStruct rT0
  have hnat_toSheaf : ((ringCatSheaf (EtaleRing P)).obj.map θ.op)
      ((toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor)
        (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op V) rV) =
      (toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor)
        (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op V0) rT0 := by
    let P_S := structurePresheaf (schemeStack P).toSchPseudofunctor
    let ts := toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor) P_S
    have hnt := ts.naturality θ.op
    have hnat_app : ts.app (op V0) (P_S.map θ.op rV) =
        (sheafify (etaleTopology (schemeStack P).toSchPseudofunctor) P_S).map θ.op
          (ts.app (op V) rV) := by
      have h' := congrArg (fun m : P_S.obj (op V) ⟶
          (sheafify (etaleTopology (schemeStack P).toSchPseudofunctor) P_S).obj (op V0) =>
          m.hom rV) hnt
      change (ConcreteCategory.hom (ts.app (op V0))) (ConcreteCategory.hom (P_S.map θ.op) rV) =
        (ConcreteCategory.hom
          ((sheafify (etaleTopology (schemeStack P).toSchPseudofunctor) P_S).map θ.op))
          (ConcreteCategory.hom (ts.app (op V)) rV) at h'
      exact h'
    have hsm : ((sheafify (etaleTopology (schemeStack P).toSchPseudofunctor) P_S).map θ.op)
        (ts.app (op V) rV) =
        ((ringCatSheaf (EtaleRing P)).obj.map θ.op) (ts.app (op V) rV) := rfl
    rw [← hsm, ← hnat_app, hPmap]
  rw [hnatj, hjz', hring]
  rw [hnat_toSheaf]
  exact (schemeEtaleRingEquiv_apply P t y).symm

end HodgeAtoms.Stack
