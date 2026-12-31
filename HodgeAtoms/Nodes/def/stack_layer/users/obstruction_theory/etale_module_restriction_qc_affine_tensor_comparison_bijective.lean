module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_sections
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.SectionTower
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.NoncommBaseChange
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_restriction_apply
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u u₁ v₁ w u₂ v₂

/-- On a category with a terminal object `T`, for a presheaf of rings `R`, a presheaf of
`R`-modules `P` and an object `Y`: if the base change map `R(Y) ⊗_{R(T)} P(T) → P(Y)`,
`b ⊗ m ↦ b • m|_Y`, is bijective, then for every adjunction `adj₁` from the constant presheaf
functor to evaluation at `T`, the component at `Y` of the counit of the composite of `adj₁`
with the pullback-pushforward adjunction along the constant-ring counit, at `P`, is bijective. -/
private theorem tensorComparison_bijective_of_desc_bijective
    {C : Type u₁} [Category.{v₁} C] {T : C} (hT : Limits.IsTerminal T) (R : Cᵒᵖ ⥤ RingCat.{w})
    {hRA : (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((constantPresheafAdj RingCat.{w} hT).counit.app R)).IsRightAdjoint}
    (P : PresheafOfModules.{w} R) (Y : C)
    (ρ : P.obj (op T) →ₛₗ[((((constantPresheafAdj RingCat.{w} hT).counit.app R).app (op Y)).hom :
        R.obj (op T) →+* R.obj (op Y))] P.obj (op Y))
    (hρ : ∀ m, ρ m = P.map (hT.from Y).op m)
    (hbij : Function.Bijective (Stacks.NoncommChangeOfRings.desc _ ρ))
    (adj₁ : PresheafOfModules.constFunctor
        (Limits.Cocone.mk (R.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj (op T))))) ⊣
        PresheafOfModules.evaluation ((Functor.const Cᵒᵖ).obj (R.obj (op T))) (op T)) :
    Function.Bijective
      (((adj₁.comp (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
          ((constantPresheafAdj RingCat.{w} hT).counit.app R))).counit.app P).app (op Y)) := by
  classical
  let φ := (constantPresheafAdj RingCat.{w} hT).counit.app R
  let K : Cᵒᵖ ⥤ RingCat.{w} := (Functor.const Cᵒᵖ).obj (R.obj (op T))
  let cS : Limits.Cocone K := Limits.Cocone.mk (R.obj (op T)) (𝟙 K)
  let adj₀ : PresheafOfModules.constFunctor cS ⊣ PresheafOfModules.evaluation K (op T) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun M N =>
          { toFun := fun f => f.app (op T)
            invFun := fun g =>
              { app := fun W => g ≫ N.map (hT.from W.unop).op
                naturality := fun {W₁ W₂} u => by
                  ext x
                  have hcomp := PresheafOfModules.map_comp_apply N (hT.from W₁.unop).op u (g x)
                  have hcongr := PresheafOfModules.map_apply_congr (R := K) (M := N)
                    (congrArg Quiver.Hom.op
                      (hT.hom_ext (u.unop ≫ hT.from W₁.unop) (hT.from W₂.unop))) (g x)
                  exact hcongr.symm.trans hcomp }
            left_inv := fun f => by
              apply PresheafOfModules.hom_ext
              intro W
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro x
              have hnat := LinearMap.congr_fun
                (congrArg ModuleCat.Hom.hom (f.naturality (hT.from W.unop).op)) x
              exact hnat.symm
            right_inv := fun g => by
              ext x
              have h1 : (hT.from T).op = 𝟙 (op T) := congrArg Quiver.Hom.op (hT.hom_ext _ _)
              have hcongr := PresheafOfModules.map_apply_congr (R := K) (M := N) h1 (g x)
              have hid : N.map (𝟙 (op T)) (g x) = g x := by
                rw [N.map_id]
                rfl
              exact hcongr.trans hid }
        homEquiv_naturality_left_symm := fun {M₁ M₂ N} f g => by
          apply PresheafOfModules.hom_ext
          intro W
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl
        homEquiv_naturality_right := fun {M N₁ N₂} f g => rfl }
  let adjE : Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{w} φ ⊣
      PresheafOfModules.pushforward.{w} (F := 𝟭 C) φ :=
    Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{w} φ
  let A := adj₁.comp (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ)
  let B := adj₀.comp adjE
  have hcounit : A.counit.app P = (A.leftAdjointUniq B).hom.app _ ≫ B.counit.app P :=
    (Adjunction.leftAdjointUniq_hom_app_counit A B P).symm
  have hφT : (φ.app (op T)).hom = RingHom.id _ := by
    rw [constantPresheafAdj_counit_app_app, show hT.from T = 𝟙 T from hT.hom_ext _ _,
      op_id, R.map_id]
    rfl
  let eT := (ModuleCat.restrictScalarsId' (φ.app (op T)).hom hφT).app (P.obj (op T))
  let tr := (Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{w} φ).map
    ((PresheafOfModules.constFunctor cS).map eT.inv)
  have htr : Function.Bijective (tr.app (op Y)) :=
    ((PresheafOfModules.evaluation R (op Y)).mapIso
      ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{w} φ).mapIso
        ((PresheafOfModules.constFunctor cS).mapIso eT.symm))).toLinearEquiv.bijective
  have hfun : ∀ x, (B.counit.app P).app (op Y) (tr.app (op Y) x) =
      Stacks.NoncommChangeOfRings.desc _ ρ x := by
    intro x
    refine Stacks.NoncommChangeOfRings.induction_on (φ.app (op Y)).hom
      (motive := fun x => (B.counit.app P).app (op Y) (tr.app (op Y) x) =
        Stacks.NoncommChangeOfRings.desc _ ρ x) x
      (fun b m => ?_) (fun x y hx hy => ?_)
    · change b • P.map (hT.from Y).op m = _
      exact (congrArg (fun z => b • z) (hρ m)).symm
    · exact ((congrArg ((B.counit.app P).app (op Y)) ((tr.app (op Y)).hom.map_add x y)).trans
        (((B.counit.app P).app (op Y)).hom.map_add _ _)).trans
        ((congrArg₂ (· + ·) hx hy).trans ((Stacks.NoncommChangeOfRings.desc _ ρ).map_add x y).symm)
  have hB : Function.Bijective ((B.counit.app P).app (op Y)) := by
    have h : (fun x => (B.counit.app P).app (op Y) (tr.app (op Y) x)) =
        (fun x => Stacks.NoncommChangeOfRings.desc _ ρ x) := funext hfun
    have hc : Function.Bijective (fun x => (B.counit.app P).app (op Y) (tr.app (op Y) x)) :=
      (congrArg Function.Bijective h).mpr hbij
    exact (Function.Bijective.of_comp_iff _ htr).mp hc
  have hE : Function.Bijective (((A.leftAdjointUniq B).hom.app
      ((PresheafOfModules.pushforward.{w} (F := 𝟭 C) φ ⋙ PresheafOfModules.evaluation K (op T)).obj
        P)).app (op Y)) :=
    ((PresheafOfModules.evaluation R (op Y)).mapIso
      ((A.leftAdjointUniq B).app _)).toLinearEquiv.bijective
  rw [show (A.counit.app P).app (op Y) = _ from congrArg (fun k => k.app (op Y)) hcounit,
    PresheafOfModules.comp_app]
  exact hB.comp hE

open scoped ChangeOfRings in
/-- Base change transported along ring isomorphisms: let `φ : R₀ → Rₜ` be a ring map, `f : A → B`
a map of commutative rings, identified with `φ` through ring isomorphisms `ι₀ : R₀ ≃ A` and
`ιₜ : Rₜ ≃ B`. Let `ρ : M₀ → N` be `φ`-semilinear, and identify `M₀` with an `A`-module `M` and
`N` with a `B`-module `N'` by additive bijections compatible with the scalars. If some
isomorphism `B ⊗_A M ≅ N'` sends `b ⊗ m` to `b` times the transport of `ρ` applied to `m`, then
the map `Rₜ ⊗_{R₀} M₀ → N`, `r ⊗ m ↦ r • ρ m`, is bijective. -/
private theorem desc_bijective_of_baseChange_iso
    {R₀ Rt : Type u₁} [Ring R₀] [Ring Rt] {A B : Type u₂} [CommRing A] [CommRing B]
    (φ : R₀ →+* Rt) (f : A →+* B) (ι₀ : R₀ ≃+* A) (ιt : Rt ≃+* B)
    (hcomm : ∀ r, ιt (φ r) = f (ι₀ r))
    {M₀ : Type v₁} [AddCommGroup M₀] [Module R₀ M₀] {N : Type v₂} [AddCommGroup N] [Module Rt N]
    {M : Type u₂} [AddCommGroup M] [Module A M] {N' : Type u₂} [AddCommGroup N'] [Module B N']
    (e₀ : M₀ ≃+ M) (he₀ : ∀ (r : R₀) (m : M₀), e₀ (r • m) = ι₀ r • e₀ m)
    (eN : N ≃+ N') (heN : ∀ (r : Rt) (n : N), eN (r • n) = ιt r • eN n)
    (ρ : M₀ →ₛₗ[φ] N)
    (β : (ModuleCat.extendScalars f).obj (ModuleCat.of A M) ≅ ModuleCat.of B N')
    (hβ : ∀ (b : B) (m : M), β.hom (b ⊗ₜ[A, f] m) = b • eN (ρ (e₀.symm m))) :
    Function.Bijective (Stacks.NoncommChangeOfRings.desc φ ρ) := by
  classical
  let E := (ModuleCat.extendScalars f).obj (ModuleCat.of A M)
  let Bf := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let t : B → M → E := fun b m => b ⊗ₜ[A, f] m
  let _ : Module Rt E := Module.compHom E ιt.toRingHom
  have ht_smul : ∀ (s s' : B) (m : M), s • t s' m = t (s * s') m := fun _ _ _ => rfl
  have ht_add : ∀ (b : B) (m m' : M), t b (m + m') = t b m + t b m' :=
    fun b m m' => TensorProduct.tmul_add (R := A) (M := Bf) (N := M) b m m'
  have ht_add' : ∀ (b b' : B) (m : M), t (b + b') m = t b m + t b' m :=
    fun b b' m => TensorProduct.add_tmul (R := A) (M := Bf) (N := M) b b' m
  have h1 : ∀ (a : A) (m : M), t 1 (a • m) = f a • t 1 m := by
    intro a m
    rw [ht_smul, mul_one]
    exact (TensorProduct.smul_tmul (R := A) (M := Bf) (N := M) a (1 : B) m).symm.trans
      (congrArg (fun z => t z m) (mul_one (f a)))
  let ψ : M₀ →ₛₗ[φ] E :=
    { toFun := fun m => t 1 (e₀ m)
      map_add' := fun m m' => by
        rw [map_add, ht_add]
      map_smul' := fun r m => by
        change t 1 (e₀ (r • m)) = ιt (φ r) • t 1 (e₀ m)
        rw [he₀, h1, hcomm] }
  let τ := Stacks.NoncommChangeOfRings.desc φ ψ
  have hτ : ∀ (r : Rt) (m : M₀), τ (Stacks.NoncommChangeOfRings.tmul φ r m) = t (ιt r) (e₀ m) := by
    intro r m
    change ιt r • t 1 (e₀ m) = _
    rw [ht_smul, mul_one]
  let τ' : E →+ Stacks.NoncommChangeOfRings.BaseChange φ M₀ :=
    TensorProduct.liftAddHom (R := A) (M := Bf) (N := M)
      (AddMonoidHom.mk'
        (fun b : Bf => AddMonoidHom.mk'
          (fun m : M => Stacks.NoncommChangeOfRings.tmul φ (ιt.symm b) (e₀.symm m))
          (fun m m' => by rw [map_add, Stacks.NoncommChangeOfRings.tmul_add]))
        (fun b b' => by
          ext m
          change Stacks.NoncommChangeOfRings.tmul φ (ιt.symm (b + b')) (e₀.symm m) =
            Stacks.NoncommChangeOfRings.tmul φ (ιt.symm b) (e₀.symm m) +
              Stacks.NoncommChangeOfRings.tmul φ (ιt.symm b') (e₀.symm m)
          exact (congrArg (fun z => Stacks.NoncommChangeOfRings.tmul φ z (e₀.symm m))
            (ιt.symm.map_add b b')).trans (Stacks.NoncommChangeOfRings.add_tmul φ _ _ _)))
      (fun a (b : B) m => by
        change Stacks.NoncommChangeOfRings.tmul φ (ιt.symm (f a * b)) (e₀.symm m) =
          Stacks.NoncommChangeOfRings.tmul φ (ιt.symm b) (e₀.symm (a • m))
        have ha : a • m = e₀ (ι₀.symm a • e₀.symm m) := by
          rw [he₀, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        have hb : ιt.symm (f a * b) = ιt.symm b * φ (ι₀.symm a) := by
          apply ιt.injective
          rw [RingEquiv.apply_symm_apply, map_mul, RingEquiv.apply_symm_apply, hcomm,
            RingEquiv.apply_symm_apply, mul_comm]
        rw [ha, AddEquiv.symm_apply_apply, hb, Stacks.NoncommChangeOfRings.tmul_smul])
  have hτ' : ∀ (b : B) (m : M), τ' (t b m) =
      Stacks.NoncommChangeOfRings.tmul φ (ιt.symm b) (e₀.symm m) := fun _ _ => rfl
  have hleft : ∀ x, τ' (τ x) = x := by
    intro x
    refine Stacks.NoncommChangeOfRings.induction_on φ (motive := fun x => τ' (τ x) = x) x
      (fun r m => ?_) (fun x y hx hy => ?_)
    · rw [hτ, hτ', RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    · rw [map_add, map_add, hx, hy]
  have hright : ∀ y : E, τ (τ' y) = y := by
    intro y
    refine TensorProduct.inductionOn (R := A) (M := Bf) (N := M)
      (motive := fun y => τ (τ' y) = y) y ?_ ?_
    · intro b m
      exact (congrArg τ (hτ' b m)).trans ((hτ _ _).trans
        (congrArg₂ t (ιt.apply_symm_apply b) (e₀.apply_symm_apply m)))
    · intro y z hy hz
      exact (congrArg τ (map_add τ' y z)).trans ((map_add τ _ _).trans (congrArg₂ (· + ·) hy hz))
  have hτbij : Function.Bijective τ :=
    Function.bijective_iff_has_inverse.mpr ⟨τ', hleft, hright⟩
  have hcompat : ∀ x, eN (Stacks.NoncommChangeOfRings.desc φ ρ x) = β.hom (τ x) := by
    intro x
    refine Stacks.NoncommChangeOfRings.induction_on φ
      (motive := fun x => eN (Stacks.NoncommChangeOfRings.desc φ ρ x) = β.hom (τ x)) x
      (fun r m => ?_) (fun x y hx hy => ?_)
    · rw [hτ, Stacks.NoncommChangeOfRings.desc_tmul, heN]
      exact ((congrArg (fun z => ιt r • z) (congrArg (fun z => eN (ρ z))
        (AddEquiv.symm_apply_apply e₀ m))).symm.trans (hβ (ιt r) (e₀ m)).symm)
    · rw [map_add, map_add, map_add, hx, hy, map_add]
  have hβbij : Function.Bijective β.hom := β.toLinearEquiv.bijective
  have hcomp : Function.Bijective (fun x => eN (Stacks.NoncommChangeOfRings.desc φ ρ x)) := by
    have h : (fun x => eN (Stacks.NoncommChangeOfRings.desc φ ρ x)) = fun x => β.hom (τ x) :=
      funext hcompat
    rw [h]
    exact hβbij.comp hτbij
  exact (Function.Bijective.of_comp_iff' eN.bijective _).mp hcomp

/-- Restriction in the étale module realization from the terminal object of the slice over a
scheme object `W` to an object `T` over `W`, read through the canonical comparison
`h^* f_W^* N ≅ f_T^* N` on global sections, is the unit of the pullback-pushforward adjunction
along the chart map `h : T.U ⟶ W.U`, on global sections. -/
private theorem etaleModuleRealization_terminal_restrict (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    {T T0 : Over V} (k : T ⟶ T0)
    (m : ((etaleModuleRealization X Z g N hN).over V).val.obj (op T0)) :
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let h : T.left.U ⟶ T0.left.U :=
      AlgSpace.ofScheme.preimage (T.left.chart.inv ≫ k.left.hom.φ ≫ T0.left.chart.hom)
    let Q := (Scheme.Modules.pullback (schemeChartToBase T0.left gT)).obj N
    let compIso : (Scheme.Modules.pullback h).obj Q ≅
        (Scheme.Modules.pullback (schemeChartToBase T.left gT)).obj N :=
      (Scheme.Modules.pullbackComp h (schemeChartToBase T0.left gT)).app N ≪≫
        (Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Z (op T0.left) (op T.left) k.left.op
            gT)).app N
    compIso.inv.val.app (op ⊤)
        ((((etaleModuleRealization X Z g N hN).over V).val.map k.op m).down) =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app Q).val.app (op ⊤) m.down := by
  intro gT h Q compIso
  have hisoGen : ∀ {Y₁ X₁ : Scheme.{u}} (k : Y₁ ⟶ X₁) {F G : Y₁.Modules} (e : F ≅ G)
      (y : ((Scheme.Modules.pushforward k).obj F).val.obj (op ⊤)),
      e.inv.val.app (op ⊤) (((Scheme.Modules.pushforward k).map e.hom).val.app (op ⊤) y) = y := by
    intro Y₁ X₁ k F G e y
    change e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) y) = y
    set_option backward.isDefEq.respectTransparency false in
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
      Iso.hom_inv_id, SheafOfModules.id_val, PresheafOfModules.id_app, ConcreteCategory.id_apply]
  rw [etaleModuleRealization_over_map_down X Z g N hN V k m]
  rw [chartRealizationRestrictionApply X Z g N hN (op T0.left) (op T.left) k.left.op m.down]
  exact hisoGen h compIso _

/-- The global-sections equivalence of the étale module realization at `T`, for an arrow
`k : T ⟶ T0` over `V`: remove the universe lift, then apply the inverse of the canonical
comparison `h^* f_{T0}^* N ≅ f_T^* N` on global sections. -/
private noncomputable def realizationSectionEquiv (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    {T T0 : Over V} (k : T ⟶ T0) :
    ((etaleModuleRealization X Z g N hN).over V).val.obj (op T) ≃+
      Γ((Scheme.Modules.pullback (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ k.left.hom.φ ≫ T0.left.chart.hom))).obj
        ((Scheme.Modules.pullback (schemeChartToBase T0.left
          (HodgeAtoms.Stack.ofPresheafHom g.hom :
            (ofAlgSpace X).toSchPseudofunctor.StrongTrans
              (schemeStack Z).toSchPseudofunctor))).obj N), ⊤) :=
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let h : T.left.U ⟶ T0.left.U :=
    AlgSpace.ofScheme.preimage (T.left.chart.inv ≫ k.left.hom.φ ≫ T0.left.chart.hom)
  let Q := (Scheme.Modules.pullback (schemeChartToBase T0.left gT)).obj N
  let compIso : (Scheme.Modules.pullback h).obj Q ≅
      (Scheme.Modules.pullback (schemeChartToBase T.left gT)).obj N :=
    (Scheme.Modules.pullbackComp h (schemeChartToBase T0.left gT)).app N ≪≫
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility _ Z (op T0.left) (op T.left) k.left.op
          gT)).app N
  let secIso := ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).mapIso
    compIso.symm).toLinearEquiv
  AddEquiv.ulift.trans secIso.toAddEquiv

/-- `realizationSectionEquiv` applied to a section: the inverse of the canonical comparison on
global sections, applied to the section with its universe lift removed. -/
private theorem realizationSectionEquiv_apply (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    {T T0 : Over V} (k : T ⟶ T0)
    (n : ((etaleModuleRealization X Z g N hN).over V).val.obj (op T)) :
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let h : T.left.U ⟶ T0.left.U :=
      AlgSpace.ofScheme.preimage (T.left.chart.inv ≫ k.left.hom.φ ≫ T0.left.chart.hom)
    let Q := (Scheme.Modules.pullback (schemeChartToBase T0.left gT)).obj N
    let compIso : (Scheme.Modules.pullback h).obj Q ≅
        (Scheme.Modules.pullback (schemeChartToBase T.left gT)).obj N :=
      (Scheme.Modules.pullbackComp h (schemeChartToBase T0.left gT)).app N ≪≫
        (Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Z (op T0.left) (op T.left) k.left.op
            gT)).app N
    let secIso := ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).mapIso
      compIso.symm).toLinearEquiv
    realizationSectionEquiv X Z g N hN V k n = secIso n.down := by
  intro gT h Q compIso secIso
  rfl

/-- The section identity `etaleModuleRealization_terminal_restrict`, read through
`realizationSectionEquiv`: it sends the restriction of `m` along `k` to the image of `m` under
the unit of the pullback-pushforward adjunction along `h`, on global sections. -/
private theorem etaleModuleRealization_terminal_restrict_ulift (X : AlgSpace.{u})
    (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules)
    (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    {T T0 : Over V} (k : T ⟶ T0)
    (m : ((etaleModuleRealization X Z g N hN).over V).val.obj (op T0)) :
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let h : T.left.U ⟶ T0.left.U :=
      AlgSpace.ofScheme.preimage (T.left.chart.inv ≫ k.left.hom.φ ≫ T0.left.chart.hom)
    let Q := (Scheme.Modules.pullback (schemeChartToBase T0.left gT)).obj N
    realizationSectionEquiv X Z g N hN V k
        ((((etaleModuleRealization X Z g N hN).over V).val.map k.op m)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app Q).val.app (op ⊤) m.down := by
  intro gT h Q
  have base := etaleModuleRealization_terminal_restrict X Z g N hN V k m
  have happ := realizationSectionEquiv_apply X Z g N hN V k
    (((etaleModuleRealization X Z g N hN).over V).val.map k.op m)
  dsimp only at happ
  rw [happ]
  exact base

/-- At an affine-chart object over an affine-chart scheme object, the tensor comparison for the
restricted étale module realization (the component of the counit of the pullback-pushforward
adjunction along the constant-ring counit, at the underlying presheaf of the restricted
realization) is bijective. -/
@[blueprint "etale_module_restriction_qc_affine_tensor_comparison_bijective"]
theorem etaleModuleRestrictionTensorComparisonBijective (X : AlgSpace.{u})
    (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules)
    (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      IsAffine W.U → ∀ (T : Over W), IsAffine T.left.U →
        let φ := (constantPresheafAdj RingCat.{u + 1} Over.mkIdTerminal).counit.app
          (R_sheaf.over W).obj
        ∀ (adj₁ : PresheafOfModules.constFunctor
            (Limits.Cocone.mk ((R_sheaf.over W).obj.obj (op (Over.mk (𝟙 W))))
              (𝟙 ((Functor.const _).obj ((R_sheaf.over W).obj.obj (op (Over.mk (𝟙 W))))))) ⊣
            PresheafOfModules.evaluation
              ((Functor.const _).obj ((R_sheaf.over W).obj.obj (op (Over.mk (𝟙 W)))))
              (op (Over.mk (𝟙 W)))),
        Function.Bijective
          (((adj₁.comp (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) φ)).counit.app
              (M.over W).val).app (op T)) := by
  intro S R_sheaf M W hW T hT φ adj₁
  classical
  let R := (R_sheaf.over W).obj
  let P := ((etaleModuleRealization X Z g N hN).over W).val
  let T0 : Over W := Over.mk (𝟙 W)
  let uT : T ⟶ T0 := (Over.mkIdTerminal (X := W)).from T
  let φT : R.obj (op T0) →+* R.obj (op T) := (φ.app (op T)).hom
  have hφT : φT = (R.map uT.op).hom := by
    change (((constantPresheafAdj RingCat.{u + 1} Over.mkIdTerminal).counit.app R).app (op T)).hom = _
    rw [constantPresheafAdj_counit_app_app]
  let ρ : P.obj (op T0) →ₛₗ[φT] P.obj (op T) :=
    { toFun := fun m => P.map uT.op m
      map_add' := fun m m' => map_add _ m m'
      map_smul' := fun r m => by
        rw [hφT]
        exact P.map_smul uT.op r m }
  refine tensorComparison_bijective_of_desc_bijective Over.mkIdTerminal R P T ρ (fun m => rfl) ?_
    adj₁
  let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let a : T.left ⟶ T0.left := uT.left
  let h : T.left.U ⟶ T0.left.U :=
    AlgSpace.ofScheme.preimage (T.left.chart.inv ≫ uT.left.hom.φ ≫ T0.left.chart.hom)
  let fW := schemeChartToBase T0.left gT
  let Q := (Scheme.Modules.pullback fW).obj N
  have : Q.IsQuasicoherent := Stacks.Modules.isQuasicoherent_pullback fW N hN
  have hchart : ∀ (A : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ ∧ A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 _ := by
    intro A
    exact ⟨by simp, by simp⟩
  let ringEquiv : ∀ (A : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      R_sheaf.obj.obj (op A) ≃+* Γ(A.U, ⊤) := fun A =>
    (RingEquiv.ofRingHom (globalFunctionsMap A.chart.inv.hom) (globalFunctionsMap A.chart.hom.hom)
      (by rw [globalFunctionsMap_comp, (hchart A).1, globalFunctionsMap_id])
      (by rw [globalFunctionsMap_comp, (hchart A).2, globalFunctionsMap_id])).trans
      (representedGlobalSectionsEvaluation A.U)
  let ιW : R.obj (op T0) ≃+* Γ(T0.left.U, ⊤) := ringEquiv T0.left
  let ιT : R.obj (op T) ≃+* Γ(T.left.U, ⊤) := ringEquiv T.left
  have hcomm : ∀ r, ιT (φT r) = h.appTop.hom (ιW r) := by
    intro r
    have hφr : φT r = globalFunctionsMap (a.hom.φ).hom r := by
      rw [hφT]
      rfl
    have hchartY : yoneda.map h ≫ T0.left.chart.inv.hom = T.left.chart.inv.hom ≫ (a.hom.φ).hom := by
      change (AlgSpace.ofScheme.map h).hom ≫ T0.left.chart.inv.hom = _
      have hφ : AlgSpace.ofScheme.map h = T.left.chart.inv ≫ a.hom.φ ≫ T0.left.chart.hom := by
        simp [h, a]
      rw [hφ]
      change ((T.left.chart.inv.hom ≫ (a.hom.φ).hom) ≫ T0.left.chart.hom.hom) ≫ T0.left.chart.inv.hom = _
      rw [Category.assoc, (hchart T0.left).2, Category.comp_id]
    let eW := representedGlobalSectionsEvaluation T0.left.U
    let eT := representedGlobalSectionsEvaluation T.left.U
    have htrans : ∀ s : Γ(T0.left.U, ⊤), globalFunctionsMap (yoneda.map h) (eW.symm s) =
        eT.symm (h.appTop s) := by
      intro s
      apply Subtype.ext
      funext j
      rw [globalFunctionsMap_apply_val]
      change (j.val ≫ h).appTop s = j.val.appTop (h.appTop s)
      rw [Scheme.Hom.comp_appTop]
      rfl
    let t : globalFunctions (yoneda.obj T0.left.U) := globalFunctionsMap T0.left.chart.inv.hom r
    change eT (globalFunctionsMap T.left.chart.inv.hom (φT r)) = h.appTop.hom (eW t)
    rw [hφr]
    erw [globalFunctionsMap_comp_apply, ← hchartY, ← globalFunctionsMap_comp_apply]
    calc eT (globalFunctionsMap (yoneda.map h) t)
        = eT (globalFunctionsMap (yoneda.map h) (eW.symm (eW t))) := by
          rw [RingEquiv.symm_apply_apply]
      _ = eT (eT.symm (h.appTop (eW t))) := by rw [htrans]
      _ = h.appTop.hom (eW t) := eT.apply_symm_apply _
  let e₀ : P.obj (op T0) ≃+ Γ(Q, ⊤) := AddEquiv.ulift
  have he₀ : ∀ (r : R.obj (op T0)) (m : P.obj (op T0)), e₀ (r • m) = ιW r • e₀ m :=
    fun r m => ModuleCat.restrictScalars.smul_def _ r m.down
  have heN : ∀ (r : R.obj (op T)) (n : P.obj (op T)),
      realizationSectionEquiv X Z g N hN W uT (r • n) =
        ιT r • realizationSectionEquiv X Z g N hN W uT n := by
    intro r n
    have h1 := realizationSectionEquiv_apply X Z g N hN W uT (r • n)
    have h2 := realizationSectionEquiv_apply X Z g N hN W uT n
    dsimp only at h1 h2
    rw [h1, h2]
    exact LinearEquiv.map_smul _ (ιT r) n.down
  have : IsAffine T0.left.U := hW
  obtain ⟨β, hβ⟩ := Stacks.PolarizedAlgebraization.exists_pullbackSectionsBaseChangeIso_top h Q
  refine desc_bijective_of_baseChange_iso φT h.appTop.hom ιW ιT hcomm e₀ he₀
    (realizationSectionEquiv X Z g N hN W uT) heN ρ β ?_
  intro b m
  rw [hβ]
  congr 1
  let unitQ := ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app Q).val.app (op ⊤) m
  have hL : ∀ hle, Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection h Q ⊤ ⊤ hle m = unitQ := by
    intro hle
    have hid : (homOfLE hle).op = 𝟙 (op (⊤ : T.left.U.Opens)) :=
      Subsingleton.elim _ _
    unfold Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection
    rw [hid]
    erw [PresheafOfModules.map_id]
    rfl
  have hR : ∀ m0 : P.obj (op T0), realizationSectionEquiv X Z g N hN W uT (ρ m0) =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app Q).val.app (op ⊤) m0.down := by
    intro m0
    have s3 : ρ m0 = P.map uT.op m0 := rfl
    rw [s3]
    have key := etaleModuleRealization_terminal_restrict_ulift X Z g N hN W uT m0
    dsimp only at key
    convert key using 3
  exact (hL _).trans (hR (e₀.symm m)).symm

end HodgeAtoms.Stack
