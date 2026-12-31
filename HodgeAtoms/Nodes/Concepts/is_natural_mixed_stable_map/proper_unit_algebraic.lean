module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Polynomial.Basic
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_closed
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SquareZeroQuotientImmersion
import Mathlib.RingTheory.Polynomial.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `Y` be a universally closed stack over a base scheme `S` and `wL : Spec L ⟶ S` a field
point. For any natural global-unit-valued invariant `g` on the base change `Y ×_S Spec L`, there
exists a nonzero polynomial `f ∈ L[X]` annihilating `g(m)` for every field point `m` of
`Y ×_S Spec L` over `Spec L`. -/
theorem properStack_unit_algebraic_of_fieldPoint {S : Scheme.{0}}
    (Y : StackOver S) (hY : dmFiniteTypeProperStacks.IsUniversallyClosedStack Y)
    (L : Type) [Field L] (wL : Spec (CommRingCat.of L) ⟶ S) :
    let YL := twoFibreProductStack Y.toBase (schemeStackMap wL)
    ∀ (g : ∀ (V : Scheme.{0}), YL.toSchPseudofunctor.obj ⟨op V⟩ → Γ(V, ⊤)ˣ),
      (∀ {V : Scheme.{0}} {x y : YL.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → g V x = g V y) →
      (∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (x : YL.toSchPseudofunctor.obj ⟨op V⟩),
        g V' ((YL.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
          Units.map k.appTop.hom.toMonoidHom (g V x)) →
      ∃ f : Polynomial L, f ≠ 0 ∧
        ∀ (F : Type) [Field F] (j : L →+* F)
          (m : YL.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          m.snd = ⟨⟨Spec.map (CommRingCat.ofHom j)⟩⟩ →
          Polynomial.eval₂ j
            ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (g (Spec (CommRingCat.of F)) m).val)
            f = 0 := by
  intro YL g gnat gpull
  have scheme_nat : ∀ {X Y : Scheme.{0}} (k : Y ⟶ X)
      (φX : Polynomial L →+* Γ(X,⊤)) (φY : Polynomial L →+* Γ(Y,⊤)),
      φY = k.appTop.hom.comp φX →
      Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φY) =
        k ≫ (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φX)) := by
    intro X Y k φX φY h
    rw [← Category.assoc, Scheme.toSpecΓ_naturality k, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    exact h
  let A1 : Scheme.{0} := Spec (CommRingCat.of (Polynomial L))
  let πA : A1 ⟶ Spec (CommRingCat.of L) := Spec.map (CommRingCat.ofHom Polynomial.C)
  let wA : A1 ⟶ S := πA ≫ wL
  let YA : StackInGroupoids.{0} := twoFibreProductStack Y.toBase (schemeStackMap wA)
  have appTop_comp_apply : ∀ {X₁ X₂ X₃ : Scheme.{0}} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (s : Γ(X₃, ⊤)),
      (f₁ ≫ f₂).appTop.hom s = f₁.appTop.hom (f₂.appTop.hom s) := fun f₁ f₂ s => by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have schemeStackMap_obj : ∀ {U W : Scheme.{0}} (f : U ⟶ W) (V : Scheme.{0})
      (x : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩),
      ((schemeStackMap f).app ⟨op V⟩).toFunctor.obj x = ⟨⟨x.down.as ≫ f⟩⟩ := fun f V x =>
    schemeStackMap_app_obj_point f (b := op V) x.down.as
  let toYLObj (V : Scheme.{0}) (p : YA.toSchPseudofunctor.obj ⟨op V⟩) :
      YL.toSchPseudofunctor.obj ⟨op V⟩ :=
    { fst := p.fst
      snd := ⟨⟨p.snd.down.as ≫ πA⟩⟩
      iso := p.iso ≪≫ eqToIso (by
        have h1 := schemeStackMap_obj wA V p.snd
        have h2 := schemeStackMap_obj wL V ⟨⟨p.snd.down.as ≫ πA⟩⟩
        exact h1.trans ((congrArg (fun k => (⟨⟨k⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩))
          (Category.assoc _ _ _).symm).trans h2.symm)) }
  have toYL_map : ∀ {V : Scheme.{0}} {p q : YA.toSchPseudofunctor.obj ⟨op V⟩} (m : p ⟶ q),
      g V (toYLObj V p) = g V (toYLObj V q) := by
    intro V p q m
    have hsnd : p.snd.down.as = q.snd.down.as := Discrete.eq_of_hom m.snd
    let m' : toYLObj V p ⟶ toYLObj V q :=
      { fst := m.fst
        snd := Discrete.eqToHom (congrArg (· ≫ πA) hsnd)
        w := Discrete.hom_eq }
    exact gnat m'
  have toYL_pull : ∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (p : YA.toSchPseudofunctor.obj ⟨op V⟩),
      g V' (toYLObj V' ((YA.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p)) =
        Units.map k.appTop.hom.toMonoidHom (g V (toYLObj V p)) := by
    intro V' V k p
    rw [← gpull k (toYLObj V p)]
    let lhs := toYLObj V' ((YA.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p)
    let rhs := (YL.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj (toYLObj V p)
    have hsnd : lhs.snd = rhs.snd := by
      apply ULift.ext; apply Discrete.ext
      exact Category.assoc k p.snd.down.as πA
    let e : lhs ⟶ rhs :=
      { fst := 𝟙 lhs.fst
        snd := eqToHom hsnd
        w := Discrete.hom_eq }
    exact gnat e
  let xPoly : Γ(A1, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv.hom Polynomial.X
  let deltaRingHom (V : Scheme.{0}) (p : YA.toSchPseudofunctor.obj ⟨op V⟩) :
      Polynomial L →+* Γ(V, ⊤) :=
    Polynomial.eval₂RingHom
      ((p.snd.down.as ≫ πA).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom)
      ((g V (toYLObj V p)).val - p.snd.down.as.appTop.hom xPoly)
  let deltaPt : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ),
      YA.toSchPseudofunctor.obj V → (V.as.unop ⟶ A1) :=
    fun ⟨op W⟩ p =>
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (deltaRingHom W p))
  have deltaRingHom_mk (V : Scheme.{0}) (p : YA.toSchPseudofunctor.obj ⟨op V⟩) :
      deltaRingHom V p = Polynomial.eval₂RingHom
        ((p.snd.down.as ≫ πA).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom)
        ((g V (toYLObj V p)).val - p.snd.down.as.appTop.hom xPoly) := by
    rfl
  have deltaPt_mk (W : Scheme.{0}) (p : YA.toSchPseudofunctor.obj ⟨op W⟩) :
      deltaPt ⟨op W⟩ p = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (deltaRingHom W p)) := by
    rfl
  have deltaPt_map : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {p q : YA.toSchPseudofunctor.obj V},
      (p ⟶ q) → deltaPt V p = deltaPt V q := by
    rintro ⟨⟨W⟩⟩ p q m
    have hsnd : p.snd.down.as = q.snd.down.as := Discrete.eq_of_hom m.snd
    have hg : g W (toYLObj W p) = g W (toYLObj W q) := toYL_map m
    rw [deltaPt_mk W p, deltaPt_mk W q]
    apply congrArg (fun r => W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom r))
    rw [deltaRingHom_mk W p, deltaRingHom_mk W q]
    apply Polynomial.ringHom_ext
    · intro c
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_C]
      rw [hsnd]
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.eval₂_X]
      rw [hg, hsnd]
  have deltaPt_pull : ∀ {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W)
      (p : YA.toSchPseudofunctor.obj V),
      deltaPt W ((YA.toSchPseudofunctor.map v).toFunctor.obj p) = v.as.unop ≫ deltaPt V p := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ v p
    let k := v.as.unop
    have hRH : deltaRingHom Y ((YA.toSchPseudofunctor.map v).toFunctor.obj p) =
        k.appTop.hom.comp (deltaRingHom X p) := by
      rw [deltaRingHom_mk Y ((YA.toSchPseudofunctor.map v).toFunctor.obj p), deltaRingHom_mk X p]
      apply Polynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_C]
        change ((k ≫ p.snd.down.as) ≫ πA).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom c) =
          k.appTop.hom (((p.snd.down.as ≫ πA).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom c)))
        rw [Category.assoc, appTop_comp_apply]
      · rw [RingHom.comp_apply]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.eval₂_X]
        have hpull_eq : g Y (toYLObj Y ((YA.toSchPseudofunctor.map v).toFunctor.obj p)) =
            Units.map k.appTop.hom.toMonoidHom (g X (toYLObj X p)) := @toYL_pull Y X k p
        rw [hpull_eq, map_sub]
        rfl
    rw [deltaPt_mk Y ((YA.toSchPseudofunctor.map v).toFunctor.obj p), deltaPt_mk X p]
    exact scheme_nat k (deltaRingHom X p)
      (deltaRingHom Y ((YA.toSchPseudofunctor.map v).toFunctor.obj p)) hRH
  let δ : StackInGroupoids.Hom YA (schemeStack A1) :=
    schemeStackHomOfPoints deltaPt deltaPt_map deltaPt_pull
  have hXmax : (Ideal.span ({Polynomial.X} : Set (Polynomial L))).IsMaximal := by
    let ev0 : Polynomial L →+* L := Polynomial.eval₂RingHom (RingHom.id L) 0
    have hsurj : Function.Surjective ev0 := fun c => ⟨Polynomial.C c, by simp [ev0]⟩
    have hker : RingHom.ker ev0 = Ideal.span ({Polynomial.X} : Set (Polynomial L)) := by
      ext p
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      change Polynomial.eval 0 p = 0 ↔ Polynomial.X ∣ p
      rw [← sub_zero Polynomial.X, ← map_zero Polynomial.C, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective ev0 hsurj
  let x₀ : A1 := ⟨Ideal.span {Polynomial.X}, hXmax.isPrime⟩
  have hx₀_closed : IsClosed ({x₀} : Set A1) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x₀).mpr hXmax
  let : TopologicalSpace (dmFiniteTypeProperStacks.points YA) :=
    dmFiniteTypeProperStacks.pointsTopology YA
  let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack A1)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack A1)
  have hδ_cont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology YA)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack A1)) (stackPointsMap δ) := by
    have hchoose : Classical.choose (points_map_continuous δ) = stackPointsMap δ := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous δ)).2 p
    rw [← hchoose]
    exact (Classical.choose_spec (points_map_continuous δ)).1
  let pr₂ : StackInGroupoids.Hom YA (schemeStack A1) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} Y.toBase (schemeStackMap wA)
  have hpr₂_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology YA)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack A1)) (stackPointsMap pr₂) := by
    have hchoose : Classical.choose (points_map_continuous pr₂) = stackPointsMap pr₂ := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous pr₂)).2 p
    rw [← hchoose]
    exact universallyClosedStack_twoFibreProductSnd_isClosedMap hY A1 (schemeStackMap wA)
  let eA1 := (isHomeomorph_stackPointsOfScheme_id A1).homeomorph
  let pt₀ : StackPoints (schemeStack A1) := eA1 x₀
  have hpt₀_closed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack A1))
      ({pt₀} : Set (StackPoints (schemeStack A1))) := by
    have : ({pt₀} : Set (StackPoints (schemeStack A1))) = eA1 '' {x₀} := by simp [pt₀]
    rw [this]
    exact eA1.isClosedMap _ hx₀_closed
  let Z : Set (StackPoints YA) := stackPointsMap δ ⁻¹' {pt₀}
  have hZ_closed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology YA) Z :=
    hpt₀_closed.preimage hδ_cont
  let C : Set A1 := eA1 ⁻¹' (stackPointsMap pr₂ '' Z)
  have hC_closed : IsClosed C := (hpr₂_closed _ hZ_closed).preimage eA1.continuous
  have hmk_scheme : ∀ (T : Scheme.{0}) (hT : IsSpecOfField T) (t : T) (f : T ⟶ A1),
      StackPoints.mk (X := schemeStack A1) ⟨T, hT, ⟨⟨f⟩⟩⟩ = eA1 (f t) := by
    intro T hT t f
    have h1 : StackPoints.ofObj (X := schemeStack A1)
        (show (schemeStack A1).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨f⟩⟩) t = eA1 (f t) :=
      StackPoints.ofObj_app_schemeMap
        (Pseudofunctor.StrongTrans.id (schemeStack A1).toSchPseudofunctor) f t
    rw [← h1, StackPoints.ofObj_eq_quot_mk]
    exact StackPoints.mk_eq_of_pullback_iso hT
      ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
      ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
      (T.fromSpecResidueField t) (𝟙 _) (Iso.refl _)
  have hval_zero_of_pt0 : ∀ (T : Scheme.{0}) (hT : IsSpecOfField T) (t : T) (f : T ⟶ A1),
      f t = x₀ → f.appTop.hom xPoly = 0 := by
    intro T hT t f hft
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff T).mp hT
    let : Field K := hK.toField
    let f' : Spec K ⟶ A1 := e.inv ≫ f
    let φ : CommRingCat.of (Polynomial L) ⟶ K :=
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv ≫ f'.appTop ≫ (Scheme.ΓSpecIso K).hom
    have hf'_eq : f' = Spec.map φ := by
      apply ext_to_Spec
      change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv ≫ f'.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv ≫ (Spec.map φ).appTop
      rw [Stacks.AlgebraicGeometry.appTop_spec_map]
      simp only [φ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have hpt : (Spec.map φ) (e.hom t) = x₀ := by
      rw [← hf'_eq]
      change f (e.inv (e.hom t)) = x₀
      have : e.inv (e.hom t) = t := by
        change (e.hom ≫ e.inv) t = t
        rw [Iso.hom_inv_id]; rfl
      rw [this, hft]
    have hker : RingHom.ker φ.hom = Ideal.span {Polynomial.X} := by
      have huniq : (e.hom t).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (e.hom t).isPrime.ne_top
      have hcomap : ((Spec.map φ) (e.hom t)).asIdeal = Ideal.comap φ.hom (e.hom t).asIdeal := rfl
      rw [hpt, huniq] at hcomap
      exact hcomap.symm
    have hX0 : φ.hom Polynomial.X = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hf'_app : f'.appTop.hom xPoly = 0 := by
      have h1 : (Scheme.ΓSpecIso K).hom.hom (f'.appTop.hom xPoly) = φ.hom Polynomial.X := rfl
      rw [hX0] at h1
      have h2 := congrArg (Scheme.ΓSpecIso K).inv.hom h1
      rw [map_zero] at h2
      have h3 : (Scheme.ΓSpecIso K).inv.hom ((Scheme.ΓSpecIso K).hom.hom (f'.appTop.hom xPoly)) =
          f'.appTop.hom xPoly := ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).hom_inv_id _
      exact h3.symm.trans h2
    have h4 : e.inv.appTop.hom (f.appTop.hom xPoly) = 0 := by
      rw [← appTop_comp_apply]
      exact hf'_app
    have h5 := congrArg e.hom.appTop.hom h4
    rw [map_zero, ← appTop_comp_apply, Iso.hom_inv_id, Scheme.Hom.id_appTop] at h5
    exact h5
  have hx₀_notMem : x₀ ∉ C := by
    intro hmem
    obtain ⟨p, hpZ, hpC⟩ := hmem
    obtain ⟨⟨T, hT, q⟩, rfl⟩ := StackPoints.exists_rep p
    obtain ⟨t⟩ := (isSpecOfField_subsingleton hT).2
    let qsnd : T ⟶ A1 := q.snd.down.as
    have hpr : (pr₂.app ⟨op T⟩).toFunctor.obj q = ⟨⟨qsnd⟩⟩ := rfl
    have hδq : (δ.app ⟨op T⟩).toFunctor.obj q = ⟨⟨deltaPt ⟨op T⟩ q⟩⟩ := rfl
    have hsp_pr : stackPointsMap pr₂ (StackPoints.mk ⟨T, hT, q⟩) =
        StackPoints.mk ⟨T, hT, (pr₂.app ⟨op T⟩).toFunctor.obj q⟩ := stackPointsMap_mk pr₂ T hT q
    have hsp_δ : stackPointsMap δ (StackPoints.mk ⟨T, hT, q⟩) =
        StackPoints.mk ⟨T, hT, (δ.app ⟨op T⟩).toFunctor.obj q⟩ := stackPointsMap_mk δ T hT q
    have h1 : eA1 (qsnd t) = eA1 x₀ := by
      rw [← hmk_scheme T hT t qsnd, ← hpr, ← hsp_pr]
      exact hpC
    have h2 : eA1 (deltaPt ⟨op T⟩ q t) = eA1 x₀ := by
      rw [← hmk_scheme T hT t (deltaPt ⟨op T⟩ q), ← hδq, ← hsp_δ]
      exact hpZ
    have hq0 : qsnd.appTop.hom xPoly = 0 :=
      hval_zero_of_pt0 T hT t qsnd (eA1.injective h1)
    have hδ0 : (deltaPt ⟨op T⟩ q).appTop.hom xPoly = 0 :=
      hval_zero_of_pt0 T hT t (deltaPt ⟨op T⟩ q) (eA1.injective h2)
    have hδ_eval : (deltaPt ⟨op T⟩ q).appTop.hom xPoly =
        (g T (toYLObj T q)).val - qsnd.appTop.hom xPoly := by
      dsimp only [deltaPt]
      rw [appTop_comp_apply, Stacks.AlgebraicGeometry.appTop_spec_map]
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, xPoly]
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv.hom Polynomial.X) = Polynomial.X :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv_hom_id _
      rw [hinv, Scheme.toSpecΓ_appTop]
      have hinv2 : (Scheme.ΓSpecIso Γ(T, ⊤)).hom.hom
          ((Scheme.ΓSpecIso Γ(T, ⊤)).inv.hom (deltaRingHom T q Polynomial.X)) =
          deltaRingHom T q Polynomial.X :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(T, ⊤)).inv_hom_id _
      rw [hinv2]
      change (Polynomial.eval₂RingHom _ _) Polynomial.X = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hδ_eval, hq0, sub_zero] at hδ0
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff T).mp hT
    let : Field K := hK.toField
    have hunit : IsUnit ((Scheme.ΓSpecIso K).hom.hom (e.inv.appTop.hom (g T (toYLObj T q)).val)) :=
      ((g T (toYLObj T q)).isUnit.map e.inv.appTop.hom).map (Scheme.ΓSpecIso K).hom.hom
    rw [hδ0, map_zero, map_zero] at hunit
    exact hunit.ne_zero rfl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).mp hC_closed
  have hnotle : ¬ (I ≤ Ideal.span {Polynomial.X}) := by
    intro hle
    exact hx₀_notMem (by rw [hI]; exact hle)
  have hex_f : ∃ f ∈ I, f ∉ Ideal.span ({Polynomial.X} : Set (Polynomial L)) := by
    by_contra h
    push Not at h
    exact hnotle h
  obtain ⟨f, hfI, hfnot⟩ := hex_f
  have hf_ne : f ≠ 0 := fun h0 => hfnot (h0 ▸ Ideal.zero_mem _)
  refine ⟨f, hf_ne, ?_⟩
  intro F _ j m hm
  let c : F := (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (g (Spec (CommRingCat.of F)) m).val
  let φ : Polynomial L →+* F := Polynomial.eval₂RingHom j c
  let v : Spec (CommRingCat.of F) ⟶ A1 := Spec.map (CommRingCat.ofHom φ)
  have hvπ : v ≫ πA = Spec.map (CommRingCat.ofHom j) := by
    dsimp only [v, πA]
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    simp [φ]
  have hmsnd : m.snd.down.as = v ≫ πA := by
    rw [hm, hvπ]
  let p : YA.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩ :=
    { fst := m.fst
      snd := ⟨⟨v⟩⟩
      iso := m.iso ≪≫ eqToIso (by
        have h1 := schemeStackMap_obj wL (Spec (CommRingCat.of F)) m.snd
        have h2 := schemeStackMap_obj wA (Spec (CommRingCat.of F)) ⟨⟨v⟩⟩
        exact h1.trans ((congrArg (fun k =>
          (⟨⟨k⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩))
          (by rw [hmsnd, Category.assoc])).trans h2.symm)) }
  have hp_YL : g (Spec (CommRingCat.of F)) (toYLObj (Spec (CommRingCat.of F)) p) =
      g (Spec (CommRingCat.of F)) m := by
    let e : toYLObj (Spec (CommRingCat.of F)) p ⟶ m :=
      { fst := 𝟙 m.fst
        snd := Discrete.eqToHom hmsnd.symm
        w := Discrete.hom_eq }
    exact gnat e
  have hF : IsSpecOfField (Spec (CommRingCat.of F)) :=
    IsSpecOfField.ofSpec (CommRingCat.of F) (Field.toIsField F)
  let t0 : Spec (CommRingCat.of F) := ⟨⊥, Ideal.isPrime_bot⟩
  have hδ_pt : deltaPt ⟨op (Spec (CommRingCat.of F))⟩ p t0 = x₀ := by
    have hδ_eq : deltaPt ⟨op (Spec (CommRingCat.of F))⟩ p =
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom j 0)) := by
      rw [deltaPt_mk (Spec (CommRingCat.of F)) p]
      rw [← SpecMap_ΓSpecIso_hom (CommRingCat.of F), ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro a
        change (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
            (deltaRingHom (Spec (CommRingCat.of F)) p (Polynomial.C a)) =
          Polynomial.eval₂RingHom j 0 (Polynomial.C a)
        rw [deltaRingHom_mk (Spec (CommRingCat.of F)) p]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_C, RingHom.comp_apply]
        change (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
            ((v ≫ πA).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom a)) = j a
        rw [hvπ, Stacks.AlgebraicGeometry.appTop_spec_map]
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply]
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom a) = a :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of L)).inv_hom_id a
        have h2 : (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (j a)) = j a :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id (j a)
        rw [h1, h2]
      · change (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
            (deltaRingHom (Spec (CommRingCat.of F)) p Polynomial.X) =
          Polynomial.eval₂RingHom j 0 Polynomial.X
        rw [deltaRingHom_mk (Spec (CommRingCat.of F)) p]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_X]
        have hvX : (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (v.appTop.hom xPoly) = c := by
          dsimp only [v, xPoly]
          rw [Stacks.AlgebraicGeometry.appTop_spec_map]
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
            Function.comp_apply]
          have h1 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).hom.hom
              ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv.hom Polynomial.X) =
              Polynomial.X :=
            ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv_hom_id _
          have h2 : (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
              ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (φ Polynomial.X)) = φ Polynomial.X :=
            ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id _
          rw [h1, h2]
          simp [φ]
        rw [hp_YL]
        rw [map_sub]
        change c - (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (v.appTop.hom xPoly) = 0
        rw [hvX]
        exact sub_self c
    rw [hδ_eq]
    apply PrimeSpectrum.ext
    change Ideal.comap (Polynomial.eval₂RingHom j 0) ⊥ = Ideal.span {Polynomial.X}
    ext r
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_span_singleton]
    have hev : Polynomial.eval₂ j 0 r = j (Polynomial.eval 0 r) := by
      rw [Polynomial.eval, Polynomial.hom_eval₂]
      simp
    change Polynomial.eval₂ j 0 r = 0 ↔ Polynomial.X ∣ r
    rw [hev, map_eq_zero_iff j j.injective, ← sub_zero Polynomial.X, ← map_zero Polynomial.C,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hpZ : StackPoints.mk (X := YA) ⟨Spec (CommRingCat.of F), hF, p⟩ ∈ Z := by
    change stackPointsMap δ (StackPoints.mk ⟨Spec (CommRingCat.of F), hF, p⟩) = pt₀
    have hsp : stackPointsMap δ (StackPoints.mk ⟨Spec (CommRingCat.of F), hF, p⟩) =
        StackPoints.mk ⟨Spec (CommRingCat.of F), hF,
          (δ.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj p⟩ :=
      stackPointsMap_mk δ (Spec (CommRingCat.of F)) hF p
    have hδp : (δ.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj p =
        ⟨⟨deltaPt ⟨op (Spec (CommRingCat.of F))⟩ p⟩⟩ := rfl
    rw [hsp, hδp, hmk_scheme _ hF t0 _, hδ_pt]
  have hvC : v t0 ∈ C := by
    change eA1 (v t0) ∈ stackPointsMap pr₂ '' Z
    refine ⟨StackPoints.mk ⟨Spec (CommRingCat.of F), hF, p⟩, hpZ, ?_⟩
    have hsp : stackPointsMap pr₂ (StackPoints.mk ⟨Spec (CommRingCat.of F), hF, p⟩) =
        StackPoints.mk ⟨Spec (CommRingCat.of F), hF,
          (pr₂.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj p⟩ :=
      stackPointsMap_mk pr₂ (Spec (CommRingCat.of F)) hF p
    have hprp : (pr₂.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj p = ⟨⟨v⟩⟩ := rfl
    rw [hsp, hprp, hmk_scheme _ hF t0 v]
  rw [hI] at hvC
  have hf_mem : f ∈ (v t0).asIdeal := hvC hfI
  exact hf_mem

end HodgeAtoms.Stack
