module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_of_lifts
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-! # The map of action quotients of a linearized vector bundle is a vector bundle projection -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

/-- A functor whose composite with a fibration is isomorphic to `b` is isomorphic to one lying
strictly over `b`. -/
private theorem exists_iso_strictly_over {C E B : Type*} [Category* C] [Category* E]
    [Category* B] (p : E ⥤ B) [p.IsFibered] (F : C ⥤ E) (b : C ⥤ B) (comp : F ⋙ p ≅ b) :
    ∃ F' : C ⥤ E, Nonempty (F' ≅ F) ∧ F' ⋙ p = b := by
  let obj : C → E := fun c => Functor.IsPreFibered.pullbackObj (p := p) (a := F.obj c) rfl
    (comp.inv.app c)
  let m : ∀ c, obj c ⟶ F.obj c := fun c =>
    Functor.IsPreFibered.pullbackMap (p := p) rfl (comp.inv.app c)
  have hm : ∀ c, p.IsHomLift (comp.inv.app c) (m c) := fun c =>
    inferInstanceAs (p.IsHomLift (comp.inv.app c)
      (Functor.IsPreFibered.pullbackMap (p := p) rfl (comp.inv.app c)))
  have hiso : ∀ c, IsIso (m c) := fun c => by
    have := hm c
    have : p.IsStronglyCartesian (comp.inv.app c) (m c) := by
      have : p.IsCartesian (comp.inv.app c) (m c) := inferInstanceAs
        (p.IsCartesian (comp.inv.app c)
          (Functor.IsPreFibered.pullbackMap (p := p) rfl (comp.inv.app c)))
      exact inferInstance
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (comp.inv.app c) (m c)
  have hobj : ∀ c, p.obj (obj c) = b.obj c := fun c => by
    have := hm c
    exact IsHomLift.domain_eq p (comp.inv.app c) (m c)
  let ζ : ∀ c, F.obj c ≅ obj c := fun c => have := hiso c; (asIso (m c)).symm
  refine ⟨F.copyObj obj ζ, ⟨(F.isoCopyObj obj ζ).symm⟩,
    CategoryTheory.Functor.ext hobj fun c c' f => ?_⟩
  have hmap : ∀ d, p.map (m d) = eqToHom (hobj d) ≫ comp.inv.app d := fun d => by
    have := hm d
    refine (IsHomLift.fac' p (comp.inv.app d) (m d)).trans ?_
    exact (congrArg (_ ≫ comp.inv.app d ≫ ·) (eqToHom_refl _ rfl)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  have key : (F.copyObj obj ζ).map f ≫ m c' = m c ≫ F.map f := by
    have := hiso c'
    change ((ζ c).inv ≫ F.map f ≫ (ζ c').hom) ≫ m c' = m c ≫ F.map f
    rw [show (ζ c).inv = m c from rfl, show (ζ c').hom = inv (m c') from rfl]
    simp
  have h1 := congrArg p.map key
  rw [p.map_comp, p.map_comp, hmap, hmap] at h1
  have n : comp.inv.app c ≫ p.map (F.map f) = b.map f ≫ comp.inv.app c' := (comp.inv.naturality f).symm
  rw [Category.assoc, n, ← Category.assoc, ← Category.assoc, cancel_mono] at h1
  change p.map ((F.copyObj obj ζ).map f) = _
  rw [← Category.assoc, ← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Fully faithful charts of a category lifted through an equivalence can be chosen strictly over
the base of a fibration. -/
private theorem exists_strict_charts {C W T B : Type*} [Category* C] [Category* W]
    [Category* T] [Category* B] (cW : W ⥤ T) [cW.IsEquivalence] (p : W ⥤ B) [p.IsFibered]
    (q : T ⥤ B) (hW : cW ⋙ q = p) (Ψ : C ⥤ T) [Ψ.Full] [Ψ.Faithful] (b : C ⥤ B)
    (hΨ : Ψ ⋙ q = b) :
    ∃ Ψ' : C ⥤ W, Ψ'.Full ∧ Ψ'.Faithful ∧ Nonempty (Ψ' ⋙ cW ≅ Ψ) ∧ Ψ' ⋙ p = b := by
  let cWe := cW.asEquivalence
  have e₁ : cWe.inverse ⋙ cW ⋙ q ≅ q :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cWe.counitIso q ≪≫
      Functor.leftUnitor q
  have hb₀ : (Ψ ⋙ cWe.inverse) ⋙ p ≅ b :=
    Functor.isoWhiskerLeft (Ψ ⋙ cWe.inverse) (eqToIso hW.symm) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Ψ e₁ ≪≫ eqToIso hΨ
  obtain ⟨Ψ', ⟨ψ⟩, hb⟩ := exists_iso_strictly_over p (Ψ ⋙ cWe.inverse) b hb₀
  let ε : Ψ' ⋙ cW ≅ Ψ := Functor.isoWhiskerRight ψ cW ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Ψ cWe.counitIso ≪≫ Functor.rightUnitor _
  have : (Ψ' ⋙ cW).Full := Functor.Full.of_iso ε.symm
  have : (Ψ' ⋙ cW).Faithful := Functor.Faithful.of_iso ε.symm
  have : Ψ'.Faithful := Functor.Faithful.of_comp Ψ' cW
  exact ⟨Ψ', Functor.Full.of_comp_faithful Ψ' cW, inferInstance, ⟨ε⟩, hb⟩

/-- Charts of a map by the sections of a set-valued functor give its lifts over the charts of the
target, with their restriction rule. -/
private theorem exists_fibreLifts_of_charts {A' D' TA TD V W : Type*} [Category* A']
    [Category* D'] [Category* TA] [Category* TD] [Category* V] [Category* W]
    (mu : A' ⥤ D') (Sec : D' ⥤ Type*) (e : A' ≌ Sec.Elements)
    (he : e.functor ⋙ Functor.Elements.π Sec = mu) (α : TA ⥤ TD)
    (Φ : A'ᵒᵖ ⥤ TA) [Φ.Full] (Ψ : D'ᵒᵖ ⥤ TD) [Ψ.Full] [Ψ.Faithful] (N : Φ ⋙ α ≅ mu.op ⋙ Ψ)
    (g : V ⥤ W) (cV : V ⥤ TA) [cV.IsEquivalence] (cW : W ⥤ TD) [cW.Full] [cW.Faithful]
    (eQ : g ⋙ cW ≅ cV ⋙ α) (Ψ' : D'ᵒᵖ ⥤ W) (ε : Ψ' ⋙ cW ≅ Ψ)
    (hess : ∀ (v : V) (c : D'ᵒᵖ), (g.obj v ≅ Ψ'.obj c) → ∃ a, Nonempty (Φ.obj a ≅ cV.obj v)) :
    ∃ (lift : ∀ c : D'ᵒᵖ, Sec.obj c.unop → V)
      (β : ∀ (c : D'ᵒᵖ) (s : Sec.obj c.unop), g.obj (lift c s) ≅ Ψ'.obj c),
      (∀ (c : D'ᵒᵖ) (v : V) (gam : g.obj v ≅ Ψ'.obj c),
        ∃ (s : Sec.obj c.unop) (m : v ⟶ lift c s), g.map m ≫ (β c s).hom = gam.hom) ∧
      ∀ (c c' : D'ᵒᵖ) (k : c' ⟶ c) (s : Sec.obj c.unop) (s' : Sec.obj c'.unop),
        (∃ m : lift c' s' ⟶ lift c s, g.map m ≫ (β c s).hom = (β c' s').hom ≫ Ψ'.map k) ↔
          Sec.map k.unop s = s' := by
  let x : ∀ c : D'ᵒᵖ, Sec.obj c.unop → Sec.Elements := fun c s => Sec.elementsMk c.unop s
  let a : ∀ c : D'ᵒᵖ, Sec.obj c.unop → A' := fun c s => e.inverse.obj (x c s)
  have hmu : ∀ z : A', (e.functor.obj z).obj = mu.obj z := fun z => Functor.congr_obj he z
  have hmum : ∀ {z z' : A'} (f : z ⟶ z'),
      (e.functor.map f).hom = eqToHom (hmu z) ≫ mu.map f ≫ eqToHom (hmu z').symm :=
    fun f => Functor.congr_hom he f
  let κ : ∀ c s, mu.obj (a c s) ≅ c.unop := fun c s =>
    eqToIso (hmu (a c s)).symm ≪≫ (Functor.Elements.π Sec).mapIso (e.counitIso.app (x c s))
  let lift : ∀ c : D'ᵒᵖ, Sec.obj c.unop → V := fun c s =>
    cV.objPreimage (Φ.obj (op (a c s)))
  let iota0 : ∀ c s, cV.obj (lift c s) ≅ Φ.obj (op (a c s)) := fun c s => cV.objObjPreimageIso _
  let β : ∀ (c : D'ᵒᵖ) (s : Sec.obj c.unop), g.obj (lift c s) ≅ Ψ'.obj c := fun c s =>
    cW.preimageIso (eQ.app _ ≪≫ α.mapIso (iota0 c s) ≪≫ N.app (op (a c s)) ≪≫
      Ψ.mapIso (κ c s).op.symm ≪≫ (ε.app c).symm)
  have hβ : ∀ c s, cW.map (β c s).hom = eQ.hom.app (lift c s) ≫ α.map (iota0 c s).hom ≫
      N.hom.app (op (a c s)) ≫ Ψ.map (κ c s).inv.op ≫ ε.inv.app c :=
    fun c s => cW.map_preimage _
  -- composites of `g` with `β`, read through the charts
  have hg : ∀ (c : D'ᵒᵖ) (s : Sec.obj c.unop) (v : V) (m : v ⟶ lift c s),
      cW.map (g.map m ≫ (β c s).hom) = eQ.hom.app v ≫ α.map (cV.map m ≫ (iota0 c s).hom) ≫
        N.hom.app (op (a c s)) ≫ Ψ.map (κ c s).inv.op ≫ ε.inv.app c := by
    intro c s v m
    have n : cW.map (g.map m) ≫ eQ.hom.app (lift c s) = eQ.hom.app v ≫ α.map (cV.map m) :=
      eQ.hom.naturality m
    rw [cW.map_comp, hβ, α.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% n]
  have hN : ∀ {z z' : A'ᵒᵖ} (n : z ⟶ z'),
      α.map (Φ.map n) ≫ N.hom.app z' = N.hom.app z ≫ Ψ.map (mu.map n.unop).op :=
    fun n => N.hom.naturality n
  refine ⟨lift, β, fun c v gam => ?_, fun c c' k s s' => ?_⟩
  · obtain ⟨a₀, ⟨θ⟩⟩ := hess v c gam
    let J : Ψ.obj (op (mu.obj a₀.unop)) ≅ Ψ.obj c :=
      (N.app a₀).symm ≪≫ α.mapIso θ ≪≫ (eQ.app v).symm ≪≫ cW.mapIso gam ≪≫ ε.app c
    let j : op (mu.obj a₀.unop) ≅ c := Ψ.preimageIso J
    let τ : mu.obj a₀.unop ≅ c.unop := j.unop.symm
    let x₀ := e.functor.obj a₀.unop
    let ζ : x₀.obj ≅ c.unop := eqToIso (hmu a₀.unop) ≪≫ τ
    let s : Sec.obj c.unop := Sec.map ζ.hom x₀.val
    let t : x₀ ≅ x c s := Functor.Elements.isoMk ζ rfl
    let ρ : a₀.unop ≅ a c s := e.unitIso.app a₀.unop ≪≫ e.inverse.mapIso t
    have hρ : e.functor.map ρ.hom ≫ e.counitIso.hom.app (x c s) = t.hom := by
      change e.functor.map (e.unitIso.hom.app a₀.unop ≫ e.inverse.map t.hom) ≫ _ = _
      rw [e.functor.map_comp, Category.assoc]
      have n : e.functor.map (e.inverse.map t.hom) ≫ e.counitIso.hom.app (x c s) =
          e.counitIso.hom.app x₀ ≫ t.hom := e.counitIso.hom.naturality t.hom
      rw [n]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t.hom) (e.functor_unit_comp a₀.unop)).trans (Category.id_comp _))
    have hτ : mu.map ρ.hom ≫ (κ c s).hom = τ.hom := by
      have h1 := congrArg Functor.Elements.Hom.hom hρ
      change (e.functor.map ρ.hom).hom ≫ (e.counitIso.hom.app (x c s)).hom =
        eqToHom (hmu a₀.unop) ≫ τ.hom at h1
      rw [hmum] at h1
      simp only [Category.assoc] at h1
      exact (cancel_epi _).1 h1
    have hτ' : (κ c s).inv ≫ mu.map ρ.inv = τ.inv := by
      rw [← cancel_epi τ.hom, τ.hom_inv_id, ← hτ]
      simp
    obtain ⟨m, hm⟩ := cV.map_surjective (θ.inv ≫ Φ.map ρ.inv.op ≫ (iota0 c s).inv)
    refine ⟨s, m, cW.map_injective ?_⟩
    rw [hg c s v m, hm]
    have h2 : (θ.inv ≫ Φ.map ρ.inv.op ≫ (iota0 c s).inv) ≫ (iota0 c s).hom =
        θ.inv ≫ Φ.map ρ.inv.op := by
      simp
    have h3 : Ψ.map (mu.map ρ.inv).op ≫ Ψ.map (κ c s).inv.op = J.hom := by
      rw [← Ψ.map_comp, ← op_comp, hτ']
      exact Ψ.map_preimage J.hom
    have hNρ : α.map (Φ.map ρ.inv.op) ≫ N.hom.app (op (a c s)) =
        N.hom.app a₀ ≫ Ψ.map (mu.map ρ.inv).op := hN ρ.inv.op
    rw [h2, α.map_comp, Category.assoc, reassoc_of% hNρ, reassoc_of% h3]
    simp only [J, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
      Category.assoc, Iso.hom_inv_id_app]
    rw [Iso.hom_inv_id_app_assoc]
    have h4 : α.map θ.inv ≫ α.map θ.hom = 𝟙 _ := by
      rw [← α.map_comp, θ.inv_hom_id, α.map_id]
    rw [reassoc_of% h4]
    simp
  · have main : ∀ (n : a c s ⟶ a c' s') (m : lift c' s' ⟶ lift c s),
        cV.map m = (iota0 c' s').hom ≫ Φ.map n.op ≫ (iota0 c s).inv →
        (g.map m ≫ (β c s).hom = (β c' s').hom ≫ Ψ'.map k ↔
          mu.map n ≫ (κ c' s').hom = (κ c s).hom ≫ k.unop) := by
      intro n m hm
      have l : cW.map (g.map m ≫ (β c s).hom) = (eQ.hom.app (lift c' s') ≫
          α.map (iota0 c' s').hom ≫ N.hom.app (op (a c' s'))) ≫
            Ψ.map ((mu.map n).op ≫ (κ c s).inv.op) ≫ ε.inv.app c := by
        have h2 : ((iota0 c' s').hom ≫ Φ.map n.op ≫ (iota0 c s).inv) ≫ (iota0 c s).hom =
            (iota0 c' s').hom ≫ Φ.map n.op := by
          simp
        have hNn : α.map (Φ.map n.op) ≫ N.hom.app (op (a c s)) =
            N.hom.app (op (a c' s')) ≫ Ψ.map (mu.map n).op := hN n.op
        rw [hg c s _ m, hm, h2, α.map_comp, Ψ.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hNn]
      have r : cW.map ((β c' s').hom ≫ Ψ'.map k) = (eQ.hom.app (lift c' s') ≫
          α.map (iota0 c' s').hom ≫ N.hom.app (op (a c' s'))) ≫
            Ψ.map ((κ c' s').inv.op ≫ k) ≫ ε.inv.app c := by
        have n' : Ψ.map k ≫ ε.inv.app c = ε.inv.app c' ≫ cW.map (Ψ'.map k) :=
          ε.inv.naturality k
        rw [cW.map_comp, hβ, Ψ.map_comp]
        simp only [Category.assoc]
        rw [n']
      have : IsIso (eQ.hom.app (lift c' s') ≫ α.map (iota0 c' s').hom ≫
          N.hom.app (op (a c' s'))) := inferInstance
      rw [← cW.map_injective.eq_iff, l, r, cancel_epi, cancel_mono, Ψ.map_injective.eq_iff]
      constructor
      · intro h
        have h' : (κ c s).inv ≫ mu.map n = k.unop ≫ (κ c' s').inv := congrArg Quiver.Hom.unop h
        rw [← cancel_mono (κ c' s').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Category.assoc, ← h', Iso.hom_inv_id_assoc]
      · intro h
        refine Quiver.Hom.unop_inj ?_
        change (κ c s).inv ≫ mu.map n = k.unop ≫ (κ c' s').inv
        rw [← cancel_mono (κ c' s').hom, Category.assoc, h, Iso.inv_hom_id_assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have val : ∀ n : a c s ⟶ a c' s',
        ((e.counitIso.inv.app (x c s) ≫ e.functor.map n ≫ e.counitIso.hom.app (x c' s')).hom) =
          (κ c s).inv ≫ mu.map n ≫ (κ c' s').hom := by
      intro n
      change (e.counitIso.inv.app (x c s)).hom ≫ (e.functor.map n).hom ≫
        (e.counitIso.hom.app (x c' s')).hom = _
      rw [hmum]
      simp only [κ, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Functor.mapIso_hom,
        Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc]
      rfl
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn⟩ := Φ.map_surjective ((iota0 c' s').inv ≫ cV.map m ≫ (iota0 c s).hom)
      have h := (main n.unop m (by
        rw [show n.unop.op = n from rfl, hn]
        simp)).1 hm
      let t : x c s ⟶ x c' s' :=
        e.counitIso.inv.app (x c s) ≫ e.functor.map n.unop ≫ e.counitIso.hom.app (x c' s')
      have ht : t.hom = k.unop := by
        rw [val, h, Iso.inv_hom_id_assoc]
      rw [← ht]
      exact t.map_val
    · intro hs
      let t : x c s ⟶ x c' s' := ⟨k.unop, hs⟩
      let n : a c s ⟶ a c' s' := e.inverse.map t
      obtain ⟨m, hm⟩ := cV.map_surjective ((iota0 c' s').hom ≫ Φ.map n.op ≫ (iota0 c s).inv)
      refine ⟨m, (main n m hm).2 ?_⟩
      have ht : e.counitIso.inv.app (x c s) ≫ e.functor.map n ≫
          e.counitIso.hom.app (x c' s') = t := by
        have h : e.functor.map (e.inverse.map t) ≫ e.counitIso.hom.app (x c' s') =
            e.counitIso.hom.app (x c s) ≫ t := e.counitIso.hom.naturality t
        change e.counitIso.inv.app (x c s) ≫ e.functor.map (e.inverse.map t) ≫
          e.counitIso.hom.app (x c' s') = t
        rw [h, Iso.inv_hom_id_app_assoc]
      have h := (val n).symm.trans (congrArg Functor.Elements.Hom.hom ht)
      change (κ c s).inv ≫ mu.map n ≫ (κ c' s').hom = k.unop at h
      rw [← h, Iso.hom_inv_id_assoc]

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- A map of strict diagrams with faithful components induces a faithful functor of total
categories. -/
private theorem faithful_coGrothendieckMap {C : Type*} [Category* C] {K K' : Cᵒᵖ ⥤ Cat}
    (κ : K ⟶ K') (hκ : ∀ c, (κ.app c).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map
      ((𝟭 Cat).toPseudofunctor'.mapNatTrans κ)).Faithful := by
  refine ⟨fun {x y} m₁ m₂ h => ?_⟩
  obtain ⟨b₁, φ₁⟩ := m₁
  obtain ⟨b₂, φ₂⟩ := m₂
  have hb : b₁ = b₂ := congrArg (fun k => k.base) h
  subst hb
  have h2 := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2
  have h3 := (cancel_mono _).1 h2
  have := hκ (op x.base)
  have h4 := (κ.app (op x.base)).toFunctor.map_injective h3
  subst h4
  rfl


/-- Postcomposition of equivariant maps along a faithful map is faithful. -/
private theorem coherentEquivariantMapsPostcomp_faithful
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {D : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (f : A.action ⟶ D.action)
    [(Pseudofunctor.Grothendieck.map f).Faithful] (Q : Mod (Over S) G.X) :
    (coherentEquivariantMapsPostcomp G f Q).Faithful := by
  refine ⟨fun {a b} φ ψ h => ?_⟩
  apply Functor.Fiber.hom_ext
  apply NatTrans.ext
  funext l
  refine (Pseudofunctor.Grothendieck.map f).map_injective ?_
  exact congrArg (fun q : (coherentEquivariantMapsPostcomp G f Q).obj a ⟶
    (coherentEquivariantMapsPostcomp G f Q).obj b =>
      (Functor.Fiber.fiberInclusion.map q).app l) h

/-- Equivariant postcomposition along a faithful map of actions is faithful on the quotients. -/
private theorem stackActionQuotientTotalMap_faithful
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {D : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (f : A.action ⟶ D.action)
    [(Pseudofunctor.Grothendieck.map f).Faithful] :
    (stackActionQuotientTotalMap G f).Faithful := by
  refine faithful_coGrothendieckMap
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G f))
    fun Q => ?_
  have h : (coherentEquivariantMapsFunctorMap G f).app ((torsorTotalSpace G).op.obj Q) =
      (coherentEquivariantMapsPostcomp G f _).toCatHom := by
    rw [coherentEquivariantMapsFunctorMap_def G f]
  change ((coherentEquivariantMapsFunctorMap G f).app
    ((torsorTotalSpace G).op.obj Q)).toFunctor.Faithful
  rw [h]
  exact coherentEquivariantMapsPostcomp_faithful G f _

/-- A map of stacks which is, through equivalences with model categories, a map carrying charts
by the sections of a module to charts of the target is a vector bundle projection. -/
private theorem isStackVectorBundleProjection_of_charts {V W : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom V W) (r : ℕ) {A' D' : Type (u + 1)} [Category.{u} A']
    [Category.{u} D'] {TA TD : Type*} [Category* TA] [Category* TD]
    (mu : A' ⥤ D') (p : D'ᵒᵖ ⥤ Scheme.{u})
    (E : PresheafOfModules.{u} (p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat))
    (hE : ∀ c : D'ᵒᵖ, ∃ L : FiniteLocallyFreeSheaf (p.obj c),
      (∀ t : p.obj c, L.rank t = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget c)
          (p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat)).obj E ≅
        (PresheafOfModules.pushforward₀ (Over.post p (X := c)) _).obj L.obj.bigPresheaf))
    (eA : A' ≌ (opOp D' ⋙ E.presheaf ⋙ forget AddCommGrpCat).Elements)
    (heA : eA.functor ⋙ Functor.Elements.π (opOp D' ⋙ E.presheaf ⋙ forget AddCommGrpCat) = mu)
    (α : TA ⥤ TD) [α.Faithful] (Φ : A'ᵒᵖ ⥤ TA) [Φ.Full] (Ψ : D'ᵒᵖ ⥤ TD) [Ψ.Full]
    [Ψ.Faithful] (N : Φ ⋙ α ≅ mu.op ⋙ Ψ)
    (cV : V.toSchPseudofunctor.CoGrothendieck ⥤ TA) [cV.IsEquivalence]
    (cW : W.toSchPseudofunctor.CoGrothendieck ⥤ TD) [cW.IsEquivalence]
    (eQ : Pseudofunctor.CoGrothendieck.map g ⋙ cW ≅ cV ⋙ α)
    (q : TD ⥤ Scheme.{u}) (hW : cW ⋙ q = Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor)
    (hΨ : Ψ ⋙ q = p)
    (P : TD → Prop) (hP : ∀ {y y' : TD}, (y ⟶ y') → P y' → P y) (hΨP : ∀ c, P (Ψ.obj c))
    (essD : ∀ y : TD, P y → ∃ c, Nonempty (Ψ.obj c ≅ y))
    (essA : ∀ y : TA, P (α.obj y) → ∃ a, Nonempty (Φ.obj a ≅ y))
    (cover : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      ∃ (w' : W.toSchPseudofunctor.CoGrothendieck) (m : w' ⟶ w), P (cW.obj w') ∧
        Flat m.base ∧ LocallyOfFinitePresentation m.base ∧ Surjective m.base) :
    IsStackVectorBundleProjection g r := by
  have : (Pseudofunctor.CoGrothendieck.map g).Faithful := by
    have : (Pseudofunctor.CoGrothendieck.map g ⋙ cW).Faithful := Functor.Faithful.of_iso eQ.symm
    exact Functor.Faithful.of_comp (Pseudofunctor.CoGrothendieck.map g) cW
  have := W.isFiberedInGroupoids
  obtain ⟨Ψ', hfull, hfaith, ⟨ε⟩, hb⟩ := exists_strict_charts cW
    (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) q hW Ψ p hΨ
  have chart : ∀ w : W.toSchPseudofunctor.CoGrothendieck, P (cW.obj w) →
      ∃ c, Nonempty (Ψ'.obj c ≅ w) := by
    intro w hw
    obtain ⟨c, ⟨i⟩⟩ := essD _ hw
    exact ⟨c, ⟨cW.preimageIso (ε.app c ≪≫ i)⟩⟩
  have hsieve : ∀ (c : D'ᵒᵖ) (w : W.toSchPseudofunctor.CoGrothendieck),
      (w ⟶ Ψ'.obj c) → ∃ c', Nonempty (Ψ'.obj c' ≅ w) := fun c w m =>
    chart w (hP (cW.map m ≫ ε.hom.app c) (hΨP c))
  have hcover : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      ∃ (c : D'ᵒᵖ) (m : Ψ'.obj c ⟶ w), Flat m.base ∧
        LocallyOfFinitePresentation m.base ∧ Surjective m.base := by
    intro w
    obtain ⟨w', m, hsec', hflat, hlfp, hsurj⟩ := cover w
    obtain ⟨c, ⟨i⟩⟩ := chart w' hsec'
    let p' := Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor
    refine ⟨c, i.hom ≫ m, ?_⟩
    have hbase : (i.hom ≫ m).base = p'.map i.hom ≫ m.base := p'.map_comp i.hom m
    rw [hbase]
    have : IsIso (p'.map i.hom) := inferInstance
    refine ⟨?_, ?_, ?_⟩
    · rw [MorphismProperty.cancel_left_of_respectsIso @Flat]
      exact hflat
    · rw [MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation]
      exact hlfp
    · rw [MorphismProperty.cancel_left_of_respectsIso @Surjective]
      exact hsurj
  obtain ⟨lift, β, hs, hr⟩ := exists_fibreLifts_of_charts mu
    (opOp D' ⋙ E.presheaf ⋙ forget AddCommGrpCat) eA heA α Φ Ψ N
    (Pseudofunctor.CoGrothendieck.map g) cV cW eQ Ψ' ε
    (fun v c gam => essA _ (hP ((eQ.app v).symm ≪≫ cW.mapIso gam ≪≫ ε.app c).hom (hΨP c)))
  exact isStackVectorBundleProjection_of_lifts g r Ψ' hsieve hcover p hb E hE lift β hs hr

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- Every point of the quotient has a flat surjective cover, locally of finite presentation, by a
point whose torsor has a section. -/
private theorem exists_cover_with_section (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (w : (stackActionQuotient G Y D).X.toSchPseudofunctor.CoGrothendieck) :
    let cW := sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      (stackActionQuotientSlicePresentation G Y D).2.val.functor
    ∃ (w' : (stackActionQuotient G Y D).X.toSchPseudofunctor.CoGrothendieck) (m : w' ⟶ w),
      (∃ t : (cW.obj w').base.base ⟶ ((torsorTotalSpace G).obj (cW.obj w').base).X,
        t ≫ (cW.obj w').base.fiber.π = 𝟙 _) ∧
      Flat m.base ∧ LocallyOfFinitePresentation m.base ∧ Surjective m.base := by
  intro cW
  let PD := stackActionQuotientSlicePresentation G Y D
  let W := (stackActionQuotient G Y D).X
  let proj := stackActionQuotientProjection G D
  let p := Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor
  have hW : cW ⋙ proj ⋙ Over.forget S = p :=
    (congrArg (sliceExtensionTotalComparison PD.1 ⋙ · ⋙ Over.forget S) PD.2.property).trans
      (totalComparison_forget PD.1)
  have := W.isFiberedInGroupoids
  obtain ⟨T, π, hflat, hlfp, hsurj, htriv⟩ := exists_trivializing_cover G Y D (cW.obj w)
  have hw : (proj.obj (cW.obj w)).left = p.obj w := Functor.congr_obj hW w
  let k : T.left ⟶ p.obj w := π.left ≫ eqToHom hw
  let w' := Functor.IsPreFibered.pullbackObj (p := p) (a := w) rfl k
  let m : w' ⟶ w := Functor.IsPreFibered.pullbackMap (p := p) rfl k
  have hm : p.IsHomLift k m :=
    inferInstanceAs (p.IsHomLift k (Functor.IsPreFibered.pullbackMap (p := p) rfl k))
  have hw' : p.obj w' = T.left := IsHomLift.domain_eq p k m
  have hmb : p.map m = eqToHom hw' ≫ k := by
    refine (IsHomLift.fac' p k m).trans ?_
    exact (congrArg (_ ≫ k ≫ ·) (eqToHom_refl _ rfl)).trans (congrArg (_ ≫ ·) (Category.comp_id _))
  have hy' : (proj.obj (cW.obj w')).left = T.left := (Functor.congr_obj hW w').trans hw'
  have hn : (proj.map (cW.map m)).left = eqToHom hy' ≫ π.left := by
    refine (Functor.congr_hom hW m).trans ?_
    rw [hmb]
    simp only [k, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc]
  let l : proj.obj (cW.obj w') ⟶ T := Over.homMk (eqToHom hy') (by
    have h1 := Over.w (proj.map (cW.map m))
    rw [hn, Category.assoc, Over.w π] at h1
    exact h1)
  obtain ⟨ζ⟩ := htriv (cW.obj w') (cW.map m) l (by
    apply Over.OverMorphism.ext
    exact hn.symm)
  refine ⟨w', m, torsor_exists_section G ζ.hom ((trivialTorsorPointedFamily G).sec _)
    ((trivialTorsorPointedFamily G).sec_π _), ?_⟩
  have hbase : m.base = eqToHom hw' ≫ π.left ≫ eqToHom hw := hmb
  rw [hbase]
  refine ⟨?_, ?_, ?_⟩
  · rw [MorphismProperty.cancel_left_of_respectsIso @Flat,
      MorphismProperty.cancel_right_of_respectsIso @Flat]
    exact hflat
  · rw [MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation,
      MorphismProperty.cancel_right_of_respectsIso @LocallyOfFinitePresentation]
    exact hlfp
  · rw [MorphismProperty.cancel_left_of_respectsIso @Surjective,
      MorphismProperty.cancel_right_of_respectsIso @Surjective]
    exact hsurj

/-- **The quotient of a linearized vector bundle.** The map of action quotients of a coherently
linearized rank `r` vector bundle is a rank `r` vector bundle projection. -/
@[blueprint "stack_action_quotient_vector_bundle"]
theorem stackActionQuotientMap_isStackVectorBundleProjection
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) (r : ℕ)
    (h : IsCoherentActionLinearizedVectorBundle G f r) :
    IsStackVectorBundleProjection (stackActionQuotientMap G X Y A D f).left r := by
  obtain ⟨E, hE, eA, heA⟩ := (IsCoherentActionLinearizedVectorBundle.iff G f r).1 h
  obtain ⟨Φ, Ψ, _, _, _, _, hΨ, hsec, -, essA, essD, ⟨N⟩⟩ :=
    exists_stackActionQuotient_labelledCharts G (A := A) (D := D) f X.property.1 Y.property.1
  obtain ⟨eQ, -⟩ := exists_quotientMap_comparison G X Y A D f
  let PA := stackActionQuotientSlicePresentation G X A
  let PD := stackActionQuotientSlicePresentation G Y D
  have := sliceExtensionTotalComparison_isEquivalence PA.1
  have := sliceExtensionTotalComparison_isEquivalence PD.1
  let cV := sliceExtensionTotalComparison PA.1 ⋙ PA.2.val.functor
  let cW := sliceExtensionTotalComparison PD.1 ⋙ PD.2.val.functor
  have : cV.IsEquivalence := inferInstance
  have : cW.IsEquivalence := inferInstance
  have : (Pseudofunctor.Grothendieck.map f).Faithful := by
    rw [← heA]
    infer_instance
  have := stackActionQuotientTotalMap_faithful G f
  have hW : cW ⋙ stackActionQuotientProjection G D ⋙ Over.forget S =
      Pseudofunctor.CoGrothendieck.forget
        (stackActionQuotient G Y D).X.toSchPseudofunctor :=
    (congrArg (sliceExtensionTotalComparison PD.1 ⋙ · ⋙ Over.forget S) PD.2.property).trans
      (totalComparison_forget PD.1)
  have hΨb : Ψ ⋙ stackActionQuotientProjection G D ⋙ Over.forget S =
      actionTotalTestScheme G D := by
    rw [actionTotalTestScheme_eq]
    exact congrArg (· ⋙ Over.forget S) hΨ
  exact isStackVectorBundleProjection_of_charts (stackActionQuotientMap G X Y A D f).left r
    (Pseudofunctor.Grothendieck.map f) (actionTotalTestScheme G D) E hE eA heA
    (stackActionQuotientTotalMap G f) Φ Ψ N cV cW eQ
    (stackActionQuotientProjection G D ⋙ Over.forget S) hW hΨb
    (fun y => ∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X,
      t ≫ y.base.fiber.π = 𝟙 _)
    (fun n ⟨t, ht⟩ => torsor_exists_section G n.base t ht) hsec essD
    (fun y ⟨t, ht⟩ => essA y ⟨t, ht⟩) (exists_cover_with_section G Y D)

end HodgeAtoms.Stack
