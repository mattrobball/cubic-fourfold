module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_etale_presentation_lft
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import StacksFrontier.AlgebraicGeometry.FormalSpace.Affine.EtaleLiftDiagram
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # Étale atlases of stacks over a scheme descend along fppf covers of the base -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
/-- Restriction of an object of a stack along a morphism of test schemes. -/
local notation "res" Z:max g:max z:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj
    z)

set_option quotPrecheck false in
/-- Restriction of a morphism of a stack along a morphism of test schemes. -/
local notation "resm" Z:max g:max m:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.map
    m)

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- A morphism which restricts trivially along `i` still restricts trivially along any morphism
lying over `i`. -/
private theorem resm_resm_eq_id (F : StackInGroupoids.{u}) {V0 V Q0 Q : Scheme.{u}}
    (i : V0 ⟶ V) (v : Q ⟶ V) (j : Q0 ⟶ Q) (k : Q0 ⟶ V0) (w : j ≫ v = k ≫ i)
    (x : F.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x) (h0 : resm F i σ = 𝟙 _) :
    resm F j (resm F v σ) = 𝟙 _ := by
  let e₁ := Cat.Hom.toNatIso (F.toSchPseudofunctor.mapComp' v.op.toLoc j.op.toLoc
    (j ≫ v).op.toLoc rfl)
  let e₂ := Cat.Hom.toNatIso (F.toSchPseudofunctor.mapComp' i.op.toLoc k.op.toLoc
    (j ≫ v).op.toLoc (by rw [w]; rfl))
  have h₁ := e₁.hom.naturality σ
  have h₂ := e₂.hom.naturality σ
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h₁ h₂
  rw [h0, CategoryTheory.Functor.map_id] at h₂
  erw [Category.comp_id] at h₂
  have h₃ := (cancel_mono (e₂.hom.app x)).1 (h₂.trans (Category.id_comp _).symm)
  rw [h₃] at h₁
  erw [Category.id_comp] at h₁
  exact (cancel_epi (e₁.hom.app x)).1 (h₁.symm.trans (Category.comp_id _).symm)

/-- Points of a representing space with isomorphic images are equal. -/
theorem eq_of_equiv_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t) (V : Scheme.{u})
    (p q : R.space.obj (op V))
    (e : (R.equiv (op V)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨p⟩⟩) ≅
      (R.equiv (op V)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨q⟩⟩)) :
    p = q := by
  have := R.isEquivalence (op V)
  exact Pseudofunctor.ofPresheaf.eq_of_hom (P := R.space) ((R.equiv (op V)).preimage e.hom)

/-- A stack in groupoids with a representable étale surjective cover by a scheme has no nontrivial
infinitesimal automorphisms. -/
private theorem aut_eq_id_of_etaleAtlas (F : StackInGroupoids.{u}) {U0 : Scheme.{u}}
    (a0 : StackInGroupoids.Hom (schemeStack U0) F)
    (hE : IsRepresentableWith (HoldsViaSome @Etale) a0)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    {V0 V : Scheme.{u}} (i : V0 ⟶ V) (hi : Stacks.Thickenings.IsThickening i)
    (x : F.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x) (h0 : resm F i σ = 𝟙 _) :
    σ = 𝟙 x := by
  have := F.isGroupoid
  have := F.isStack
  let E := Pseudofunctor.yonedaEquiv.{u + 1} F.toSchPseudofunctor V
  let t : StackInGroupoids.Hom (schemeStack V) F := E.inverse.obj x
  obtain ⟨R, π, hπ⟩ := hE.2.2 V t
  let v : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toBase)
  have : Etale v := hπ
  have : Surjective v := by
    obtain ⟨R', π', hπ'⟩ := hS.2.2 V t
    obtain ⟨e, he⟩ := space_representation_iso_over_base R R'
    let π'' : EtalePresentation R.space := ⟨π'.U, π'.a ≫ e.inv, π'.isEtaleAtlas.comp_iso e.symm⟩
    have hpre : yoneda.preimage (π''.a ≫ R.toBase) = yoneda.preimage (π'.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc]
      have : e.inv ≫ R.toBase = R'.toBase := by rw [← he, Iso.inv_hom_id_assoc]
      rw [this]
    have hsome : HoldsViaSome @Surjective R.toBase := ⟨π'', by rw [hpre]; exact hπ'⟩
    exact (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (Or.inr (Or.inl rfl))
      R.isAlgebraicSpace R.toBase).mp hsome π
  let p : R.space.obj (op π.U) := yonedaEquiv π.a
  let c := (R.equiv (op π.U)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨p⟩⟩)
  have hvp : v = R.toBase.app (op π.U) p := by
    have h := yonedaEquiv.congr_arg (yoneda.map_preimage (π.a ≫ R.toBase))
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp] at h
    exact h
  have hc : c.snd = ((schemeStack V).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm (𝟙 V)) := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (op π.U)).injective ?_
    refine hvp.symm.trans ?_
    change v = v ≫ 𝟙 V
    rw [Category.comp_id]
  let κ : (t.app ⟨op π.U⟩).toFunctor.obj c.snd ≅ res F v x :=
    eqToIso (congrArg (t.app ⟨op π.U⟩).toFunctor.obj hc) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
        (show (schemeStack V).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor from t)
        v.op.toLoc)).app ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm (𝟙 V)) ≪≫
      (F.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso (E.counitIso.app x)
  let σ' : (t.app ⟨op π.U⟩).toFunctor.obj c.snd ⟶ (t.app ⟨op π.U⟩).toFunctor.obj c.snd :=
    κ.hom ≫ resm F v σ ≫ κ.inv
  let d : CategoricalPullback (a0.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor :=
    ⟨c.fst, c.snd, c.iso ≪≫ asIso σ'⟩
  have := R.isEquivalence (op π.U)
  let q : R.space.obj (op π.U) := ((R.equiv (op π.U)).objPreimage d).down.as
  let m : (R.equiv (op π.U)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨q⟩⟩) ≅ d :=
    (R.equiv (op π.U)).objObjPreimageIso d
  let Q0 : Scheme.{u} := Limits.pullback v i
  let j : Q0 ⟶ π.U := Limits.pullback.fst v i
  have hj : Stacks.Thickenings.IsThickening j := by
    have := hi.1
    have : Surjective i := ⟨hi.2⟩
    refine ⟨?_, ?_⟩
    · change IsClosedImmersion (Limits.pullback.fst v i)
      infer_instance
    · change Function.Surjective (Limits.pullback.fst v i)
      have : Surjective (Limits.pullback.fst v i) := inferInstance
      exact this.surj
  have hσ' : resm F j σ' = 𝟙 _ := by
    have h := resm_resm_eq_id F i v j (Limits.pullback.snd v i) Limits.pullback.condition x σ h0
    simp only [σ', Functor.map_comp]
    rw [h, Category.id_comp, ← Functor.map_comp, κ.hom_inv_id, CategoryTheory.Functor.map_id]
  have hres : R.space.map j.op q = R.space.map j.op p := by
    refine eq_of_equiv_iso R Q0 _ _ ?_
    let M := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t j.op
    have mid : M.obj d ≅ M.obj c := by
      refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      have hd := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 t j.op d
      have hc' := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 t j.op c
      have hdc : (F.toSchPseudofunctor.map j.op.toLoc).toFunctor.map d.iso.hom =
          (F.toSchPseudofunctor.map j.op.toLoc).toFunctor.map c.iso.hom := by
        change resm F j (c.iso.hom ≫ σ') = resm F j c.iso.hom
        rw [Functor.map_comp, hσ', Category.comp_id]
      rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      erw [Category.id_comp, Category.comp_id]
      change (M.obj c).iso.hom = (M.obj d).iso.hom
      refine hc'.trans (Eq.trans ?_ hd.symm)
      exact congrArg (fun z => _ ≫ z ≫ _) hdc.symm
    exact (R.naturality j.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨q⟩⟩) ≪≫
      M.mapIso m ≪≫ mid ≪≫
      ((R.naturality j.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨p⟩⟩)).symm
  have hqp : q = p := by
    let g : yoneda.obj π.U ⟶ R.space := yonedaEquiv.symm q
    have hg : yonedaEquiv g = q := yonedaEquiv.apply_symm_apply q
    have het := π.isEtaleAtlas.etale
    have hpb := het.1.isPullback g
    have hpr : Etale (het.1.snd g) := het.2 g (het.1.fst g) (het.1.snd g) hpb
    have hsq : yoneda.map j ≫ π.a = yoneda.map j ≫ g := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, hg]
      exact hres.symm
    let d0 : Q0 ⟶ het.1.pullback g :=
      yoneda.preimage (hpb.lift (yoneda.map j) (yoneda.map j) hsq)
    have hd0 : d0 ≫ het.1.snd g = j := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd]
    have hd0' : yoneda.map d0 ≫ het.1.fst g = yoneda.map j := by
      rw [yoneda.map_preimage, hpb.lift_fst]
    obtain ⟨α, ⟨hα₁, hα₂⟩, -⟩ :=
      Stacks.AlgebraicGeometry.FormalSpace.existsUnique_hom_of_isThickening_of_etale j hj
        (v := 𝟙 π.U) hpr d0 (by rw [hd0, Category.comp_id])
    let e : π.U ⟶ π.U := yoneda.preimage (yoneda.map α ≫ het.1.fst g)
    have he : yoneda.map e ≫ π.a = g := by
      rw [yoneda.map_preimage, Category.assoc, hpb.w, ← Category.assoc, ← Functor.map_comp, hα₂,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hje : j ≫ e = j := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, ← Category.assoc, ← Functor.map_comp, hα₁, hd0']
    have hbase : R.toBase.app (op π.U) q = R.toBase.app (op π.U) p := by
      have h₁ : R.toBase.app (op π.U) q = (pt c.snd : π.U ⟶ V) :=
        Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) m.hom.snd
      exact h₁
    have hev : e ≫ v = v := by
      apply yoneda.map_injective
      have hv' : yoneda.map v = π.a ≫ R.toBase := yoneda.map_preimage _
      rw [Functor.map_comp, hv', ← Category.assoc, he]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, hg]
      exact hbase
    have h1 : e = 𝟙 π.U :=
      (Stacks.AlgebraicGeometry.FormalSpace.existsUnique_hom_of_isThickening_of_etale j hj
        (v := v) (w := v) ‹Etale v› j rfl).unique ⟨hje, hev⟩
        ⟨Category.comp_id _, Category.id_comp _⟩
    rw [h1, CategoryTheory.Functor.map_id, Category.id_comp] at he
    rw [← hg, ← he]
  have m' : c ≅ d := by
    have m₀ := m
    rw [hqp] at m₀
    exact m₀
  have hσ'1 : σ' = 𝟙 _ := by
    have hw : (a0.app ⟨op π.U⟩).toFunctor.map m'.hom.fst ≫ d.iso.hom =
        c.iso.hom ≫ (t.app ⟨op π.U⟩).toFunctor.map m'.hom.snd := m'.hom.w
    have h₁ : m'.hom.fst = 𝟙 c.fst :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj U0)
        ⟨op π.U⟩).subsingleton c.fst c.fst).elim _ _
    have h₂ : m'.hom.snd = 𝟙 c.snd :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj V)
        ⟨op π.U⟩).subsingleton c.snd c.snd).elim _ _
    rw [h₁, h₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hw
    erw [Category.id_comp, Category.comp_id] at hw
    change c.iso.hom ≫ σ' = c.iso.hom at hw
    exact (cancel_epi c.iso.hom).1 (hw.trans (Category.comp_id _).symm)
  have hv1 : resm F v σ = 𝟙 _ := by
    have h : κ.hom ≫ resm F v σ ≫ κ.inv = 𝟙 _ := hσ'1
    have h' := congrArg (fun z => κ.inv ≫ z ≫ κ.hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Category.id_comp] using h'
  have hcover : Sieve.ofArrows (fun _ : PUnit.{u + 1} => π.U) (fun _ => v) ∈
      Scheme.fppfTopology V := by
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck v.singleton_mem_fppfPrecoverage
  exact hom_ext_of_cover F.toSchPseudofunctor Scheme.fppfTopology inferInstance
    (fun _ : PUnit.{u + 1} => π.U) (fun _ => v) hcover σ (𝟙 x)
    (fun _ => by rw [hv1, CategoryTheory.Functor.map_id])

/-- Having no nontrivial infinitesimal automorphisms descends along a flat surjective base change
locally of finite presentation of the base scheme. -/
private theorem aut_eq_id_of_isTwoCartesian {F FW : StackInGroupoids.{u}} {T W : Scheme.{u}}
    (g : W ⟶ T) [Flat g] [LocallyOfFinitePresentation g] [Surjective g]
    (s : StackInGroupoids.Hom F (schemeStack T)) (Φ : StackInGroupoids.Hom FW F)
    (sW : StackInGroupoids.Hom FW (schemeStack W))
    (hsq : IsTwoCartesian Φ sW s (schemeStackMap g))
    (h : ∀ {V0 V : Scheme.{u}} (i : V0 ⟶ V), Stacks.Thickenings.IsThickening i →
      ∀ (x : FW.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x), resm FW i σ = 𝟙 _ → σ = 𝟙 x)
    {V0 V : Scheme.{u}} (i : V0 ⟶ V) (hi : Stacks.Thickenings.IsThickening i)
    (x : F.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x) (h0 : resm F i σ = 𝟙 _) :
    σ = 𝟙 x := by
  have := F.isGroupoid
  have := FW.isGroupoid
  have := F.isStack
  obtain ⟨θ, hθ⟩ := hsq.exists_lift_isEquivalence
  let τ : V ⟶ T := pt ((s.app ⟨op V⟩).toFunctor.obj x)
  let V' : Scheme.{u} := Limits.pullback τ g
  let c : V' ⟶ V := Limits.pullback.fst τ g
  let w₀ : (schemeStack W).toSchPseudofunctor.obj ⟨op V'⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op V')).symm (Limits.pullback.snd τ g)
  have e₀ : (s.app ⟨op V'⟩).toFunctor.obj (res F c x) =
      ((schemeStackMap g).app ⟨op V'⟩).toFunctor.obj w₀ := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (op V')).injective ?_
    have h₁ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
        (show F.toSchPseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor from s)
        c.op.toLoc)).app x).hom
    refine h₁.trans ?_
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
      c.op.toLoc _).trans ?_
    exact Limits.pullback.condition (f := τ) (g := g)
  let z : CategoricalPullback (s.app ⟨op V'⟩).toFunctor
      ((schemeStackMap g).app ⟨op V'⟩).toFunctor := ⟨res F c x, w₀, eqToIso e₀⟩
  let M : ∀ Z : Scheme.{u}, _ := fun Z =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} s (schemeStackMap g) Φ sW θ).app
      ⟨op Z⟩).toFunctor
  have hM : ∀ Z : Scheme.{u}, (M Z).IsEquivalence := fun Z => hθ (op Z)
  have := hM V'
  let y : FW.toSchPseudofunctor.obj ⟨op V'⟩ := (M V').objPreimage z
  let m : (M V').obj y ≅ z := (M V').objObjPreimageIso z
  let ψ : (Φ.app ⟨op V'⟩).toFunctor.obj y ≅ res F c x :=
    (CategoricalPullback.π₁ _ _).mapIso m
  let σ' : (Φ.app ⟨op V'⟩).toFunctor.obj y ⟶ (Φ.app ⟨op V'⟩).toFunctor.obj y :=
    ψ.hom ≫ resm F c σ ≫ ψ.inv
  have subT : ∀ (Z : Scheme.{u}) (a b : (schemeStack T).toSchPseudofunctor.obj ⟨op Z⟩),
      Subsingleton (a ⟶ b) := fun Z a b =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op Z⟩).subsingleton a b
  have subW : ∀ (Z : Scheme.{u}) (a b : (schemeStack W).toSchPseudofunctor.obj ⟨op Z⟩),
      Subsingleton (a ⟶ b) := fun Z a b =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj W) ⟨op Z⟩).subsingleton a b
  let n : (M V').obj y ⟶ (M V').obj y :=
    { fst := σ'
      snd := 𝟙 _
      w := (subT V' _ _).elim _ _ }
  let τ' : y ⟶ y := (M V').preimage n
  have hτ' : (Φ.app ⟨op V'⟩).toFunctor.map τ' = σ' :=
    congrArg CategoricalPullback.Hom.fst ((M V').map_preimage n)
  let V'0 : Scheme.{u} := Limits.pullback c i
  let i' : V'0 ⟶ V' := Limits.pullback.fst c i
  have hi' : Stacks.Thickenings.IsThickening i' := by
    have := hi.1
    have : Surjective i := ⟨hi.2⟩
    refine ⟨?_, ?_⟩
    · change IsClosedImmersion (Limits.pullback.fst c i)
      infer_instance
    · change Function.Surjective (Limits.pullback.fst c i)
      have : Surjective (Limits.pullback.fst c i) := inferInstance
      exact this.surj
  have hσ' : resm F i' σ' = 𝟙 _ := by
    have h' := resm_resm_eq_id F i c i' (Limits.pullback.snd c i) Limits.pullback.condition x σ h0
    simp only [σ', Functor.map_comp]
    rw [h', Category.id_comp, ← Functor.map_comp, ψ.hom_inv_id, CategoryTheory.Functor.map_id]
  have hτ'0 : resm FW i' τ' = 𝟙 _ := by
    have := hM V'0
    refine (M V'0).map_injective (CategoricalPullback.hom_ext ?_ ((subW V'0 _ _).elim _ _))
    change (Φ.app ⟨op V'0⟩).toFunctor.map (resm FW i' τ') =
      (Φ.app ⟨op V'0⟩).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id]
    let nat := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
      (show FW.toSchPseudofunctor.StrongTrans F.toSchPseudofunctor from Φ) i'.op.toLoc)
    have h₁ := nat.hom.naturality τ'
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h₁
    rw [hτ', hσ'] at h₁
    erw [Category.comp_id] at h₁
    exact (cancel_mono (nat.hom.app y)).1 (h₁.trans (Category.id_comp _).symm)
  have hτ'1 : τ' = 𝟙 y := h i' hi' y τ' hτ'0
  have hc1 : resm F c σ = 𝟙 _ := by
    have h₁ : σ' = 𝟙 _ := by rw [← hτ', hτ'1, CategoryTheory.Functor.map_id]
    have h₂ : ψ.hom ≫ resm F c σ ≫ ψ.inv = 𝟙 _ := h₁
    have h' := congrArg (fun z => ψ.inv ≫ z ≫ ψ.hom) h₂
    simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Category.id_comp] using h'
  have : Flat c := inferInstanceAs (Flat (Limits.pullback.fst τ g))
  have : LocallyOfFinitePresentation c :=
    inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.fst τ g))
  have : Surjective c := inferInstanceAs (Surjective (Limits.pullback.fst τ g))
  have hcover : Sieve.ofArrows (fun _ : PUnit.{u + 1} => V') (fun _ => c) ∈
      Scheme.fppfTopology V := by
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck c.singleton_mem_fppfPrecoverage
  exact hom_ext_of_cover F.toSchPseudofunctor Scheme.fppfTopology inferInstance
    (fun _ : PUnit.{u + 1} => V') (fun _ => c) hcover σ (𝟙 x)
    (fun _ => by rw [hc1, CategoryTheory.Functor.map_id])

/-- Without nontrivial infinitesimal automorphisms, an étale presentation of an isomorphism
space is formally unramified over the test scheme. -/
private theorem formallyUnramified_isomToBase_of_aut (F : StackInGroupoids.{u})
    (h : ∀ {V0 V : Scheme.{u}} (i : V0 ⟶ V), Stacks.Thickenings.IsThickening i →
      ∀ (x : F.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x), resm F i σ = 𝟙 _ → σ = 𝟙 x)
    {T : Scheme.{u}} (a b : StackInGroupoids.Hom (schemeStack T) F) (R : SpaceRep a b)
    (π : EtalePresentation R.isomSpace) :
    FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) := by
  have := F.isGroupoid
  apply FormallyUnramified.of_hom_ext
  intro A B φ hφ hker g₁ g₂ hg hf
  let i : Spec B ⟶ Spec A := Spec.map φ
  have hi : Stacks.Thickenings.IsThickening i := by
    refine ⟨IsClosedImmersion.spec_of_surjective φ hφ, fun p => ?_⟩
    have hp : p ∈ Set.range (PrimeSpectrum.comap φ.hom) := by
      rw [range_comap_of_surjective _ _ hφ]
      intro a ha
      refine p.isPrime.mem_of_pow_mem 2 ?_
      have : a ^ 2 ∈ RingHom.ker φ.hom ^ 2 := Ideal.pow_mem_pow ha 2
      rw [hker] at this
      rw [(Submodule.mem_bot _).1 this]
      exact p.asIdeal.zero_mem
    exact hp
  let h₁ : yoneda.obj (Spec A) ⟶ R.isomSpace := yoneda.map g₁ ≫ π.a
  let h₂ : yoneda.obj (Spec A) ⟶ R.isomSpace := yoneda.map g₂ ≫ π.a
  let ι : R.isomSpace ⟶ R.space := equalizer.ι R.toSource R.toBase
  let p₁ : R.space.obj (op (Spec A)) := yonedaEquiv (h₁ ≫ ι)
  let p₂ : R.space.obj (op (Spec A)) := yonedaEquiv (h₂ ≫ ι)
  have hrest : R.space.map i.op p₁ = R.space.map i.op p₂ := by
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    refine congrArg yonedaEquiv ?_
    change yoneda.map i ≫ (yoneda.map g₁ ≫ π.a) ≫ ι = yoneda.map i ≫ (yoneda.map g₂ ≫ π.a) ≫ ι
    simp only [Category.assoc]
    rw [← Category.assoc, ← Category.assoc (yoneda.map i), ← Functor.map_comp, ← Functor.map_comp,
      hg]
  have hbase : ∀ g : Spec A ⟶ π.U,
      R.toBase.app (op (Spec A)) (yonedaEquiv ((yoneda.map g ≫ π.a) ≫ ι)) =
        g ≫ yoneda.preimage (π.a ≫ R.isomToBase) := by
    intro g
    rw [← yonedaEquiv_comp, ← yonedaEquiv_yoneda_map
      (g ≫ yoneda.preimage (π.a ≫ R.isomToBase)), Functor.map_comp, yoneda.map_preimage]
    refine congrArg yonedaEquiv ?_
    simp only [SpaceRep.isomToBase, Category.assoc, ι]
  have hsource : ∀ h' : yoneda.obj (Spec A) ⟶ R.isomSpace,
      R.toSource.app (op (Spec A)) (yonedaEquiv (h' ≫ ι)) =
        R.toBase.app (op (Spec A)) (yonedaEquiv (h' ≫ ι)) := by
    intro h'
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc]
    exact congrArg (fun k => yonedaEquiv (h' ≫ k)) (equalizer.condition R.toSource R.toBase)
  have hB : R.toBase.app (op (Spec A)) p₁ = R.toBase.app (op (Spec A)) p₂ :=
    (hbase g₁).trans (hf.trans (hbase g₂).symm)
  have hS' : R.toSource.app (op (Spec A)) p₁ = R.toSource.app (op (Spec A)) p₂ :=
    (hsource h₁).trans (hB.trans (hsource h₂).symm)
  let c₁ := (R.equiv (op (Spec A))).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A)))) from ⟨⟨p₁⟩⟩)
  let c₂ := (R.equiv (op (Spec A))).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A)))) from ⟨⟨p₂⟩⟩)
  have efst : c₁.fst = c₂.fst := (Pseudofunctor.ofPresheaf.objEquiv (op (Spec A))).injective hS'
  have esnd : c₁.snd = c₂.snd := (Pseudofunctor.ofPresheaf.objEquiv (op (Spec A))).injective hB
  let e₁ : c₁.fst ≅ c₂.fst := eqToIso efst
  let e₂ : c₁.snd ≅ c₂.snd := eqToIso esnd
  let σ : (a.app ⟨op (Spec A)⟩).toFunctor.obj c₁.fst ⟶ (a.app ⟨op (Spec A)⟩).toFunctor.obj c₁.fst :=
    c₁.iso.hom ≫ (b.app ⟨op (Spec A)⟩).toFunctor.map e₂.hom ≫ c₂.iso.inv ≫
      (a.app ⟨op (Spec A)⟩).toFunctor.map e₁.inv
  have sub : ∀ (x y : (schemeStack T).toSchPseudofunctor.obj ⟨op (Spec B)⟩),
      Subsingleton (x ⟶ y) := fun x y =>
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨op (Spec B)⟩).subsingleton x y
  have hσ : resm F i σ = 𝟙 _ := by
    let M := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b i.op
    have μ : M.obj c₁ ≅ M.obj c₂ :=
      ((R.naturality i.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A)))) from ⟨⟨p₁⟩⟩)).symm ≪≫
      eqToIso (congrArg (fun q => (R.equiv (op (Spec B))).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec B)))) from ⟨⟨q⟩⟩)) hrest) ≪≫
      (R.naturality i.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A)))) from ⟨⟨p₂⟩⟩)
    let na := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
      (show (schemeStack T).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor from a) i.op.toLoc)
    let nb := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality
      (show (schemeStack T).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor from b) i.op.toLoc)
    have hμ : (a.app ⟨op (Spec B)⟩).toFunctor.map μ.hom.fst ≫ (M.obj c₂).iso.hom =
        (M.obj c₁).iso.hom ≫ (b.app ⟨op (Spec B)⟩).toFunctor.map μ.hom.snd := μ.hom.w
    have hfst : μ.hom.fst =
        ((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.map e₁.hom :=
      (sub _ _).elim _ _
    have hsnd : μ.hom.snd =
        ((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.map e₂.hom :=
      (sub _ _).elim _ _
    have h₁ : (M.obj c₁).iso.hom = na.hom.app c₁.fst ≫ resm F i c₁.iso.hom ≫ nb.inv.app c₁.snd :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} a b i.op c₁
    have h₂ : (M.obj c₂).iso.hom = na.hom.app c₂.fst ≫ resm F i c₂.iso.hom ≫ nb.inv.app c₂.snd :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} a b i.op c₂
    have hna := na.hom.naturality e₁.hom
    have hnb := nb.inv.naturality e₂.hom
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hna hnb
    rw [h₁, h₂, hfst, hsnd, ← Category.assoc, hna] at hμ
    simp only [Category.assoc] at hμ
    erw [← hnb] at hμ
    rw [cancel_epi] at hμ
    simp only [← Category.assoc] at hμ
    rw [cancel_mono] at hμ
    have h₃ : resm F i (c₁.iso.hom ≫ (b.app ⟨op (Spec A)⟩).toFunctor.map e₂.hom) =
        resm F i ((a.app ⟨op (Spec A)⟩).toFunctor.map e₁.hom ≫ c₂.iso.hom) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact hμ.symm
    have hσ' : σ = (c₁.iso.hom ≫ (b.app ⟨op (Spec A)⟩).toFunctor.map e₂.hom) ≫
        c₂.iso.inv ≫ (a.app ⟨op (Spec A)⟩).toFunctor.map e₁.inv := by
      simp only [σ, Category.assoc]
    rw [hσ', Functor.map_comp, h₃, ← Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  have hσ1 : σ = 𝟙 _ := h i hi _ σ hσ
  have hp : p₁ = p₂ := by
    refine eq_of_equiv_iso R (Spec A) p₁ p₂ (CategoricalPullback.mkIso e₁ e₂ ?_)
    have h₁ : (c₁.iso.hom ≫ (b.app ⟨op (Spec A)⟩).toFunctor.map e₂.hom ≫ c₂.iso.inv ≫
        (a.app ⟨op (Spec A)⟩).toFunctor.map e₁.inv) = 𝟙 _ := hσ1
    have h₂ := congrArg (fun z => z ≫ (a.app ⟨op (Spec A)⟩).toFunctor.map e₁.hom ≫ c₂.iso.hom) h₁
    simp only [Category.assoc, Category.id_comp] at h₂
    rw [← Category.assoc ((a.app ⟨op (Spec A)⟩).toFunctor.map e₁.inv), ← Functor.map_comp,
      e₁.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id,
      Category.comp_id] at h₂
    exact h₂.symm
  have hh : h₁ = h₂ := (cancel_mono ι).1 (yonedaEquiv.injective hp)
  have het := π.isEtaleAtlas.etale
  have hpb := het.1.isPullback h₁
  have hpr : Etale (het.1.snd h₁) := het.2 h₁ (het.1.fst h₁) (het.1.snd h₁) hpb
  have sec : ∀ g : Spec A ⟶ π.U, yoneda.map g ≫ π.a = h₁ →
      ∃ s : Spec A ⟶ het.1.pullback h₁, s ≫ het.1.snd h₁ = 𝟙 _ ∧
        yoneda.map s ≫ het.1.fst h₁ = yoneda.map g := by
    intro g hg'
    have hsq : yoneda.map g ≫ π.a = yoneda.map (𝟙 (Spec A)) ≫ h₁ := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, hg']
    refine ⟨yoneda.preimage (hpb.lift (yoneda.map g) (yoneda.map (𝟙 (Spec A))) hsq), ?_, ?_⟩
    · apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd]
    · rw [yoneda.map_preimage, hpb.lift_fst]
  obtain ⟨s₁, hs₁, hs₁'⟩ := sec g₁ rfl
  obtain ⟨s₂, hs₂, hs₂'⟩ := sec g₂ hh.symm
  have hagree : i ≫ s₁ = i ≫ s₂ := by
    apply yoneda.map_injective
    refine hpb.hom_ext ?_ ?_
    · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hs₁', hs₂',
        ← Functor.map_comp, ← Functor.map_comp, hg]
    · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc, hs₁, hs₂]
  have hs : s₁ = s₂ :=
    (Stacks.AlgebraicGeometry.FormalSpace.existsUnique_hom_of_isThickening_of_etale i hi
      (v := 𝟙 _) hpr (i ≫ s₁) (by rw [Category.assoc, hs₁])).unique ⟨rfl, hs₁⟩
      ⟨hagree.symm, hs₂⟩
  apply yoneda.map_injective
  rw [← hs₁', ← hs₂', hs]

/-- A stack over a scheme which has an étale surjective scheme atlas after a flat surjective base
change locally of finite presentation has an étale surjective scheme atlas. -/
@[blueprint "etale_atlas_fppf_descent"]
theorem exists_etale_atlas_of_isTwoCartesian_fppf {F FW : StackInGroupoids.{u}}
    {T W U0 : Scheme.{u}} (g : W ⟶ T) [Flat g] [LocallyOfFinitePresentation g] [Surjective g]
    (s : StackInGroupoids.Hom F (schemeStack T)) (Φ : StackInGroupoids.Hom FW F)
    (sW : StackInGroupoids.Hom FW (schemeStack W))
    (hsq : IsTwoCartesian Φ sW s (schemeStackMap g))
    (a0 : StackInGroupoids.Hom (schemeStack U0) FW)
    (hE : IsRepresentableWith (HoldsViaSome @Etale) a0)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) F),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  have hg : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) g :=
    ⟨inferInstance, inferInstance⟩
  have hΦ : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) Φ :=
    isRepresentableWith_fst_of_isTwoCartesian hsq
      (schemeMap_isRepresentableWith g (P := @Flat ⊓ @LocallyOfFinitePresentation) hg)
  have hΦs : IsRepresentableWith (HoldsViaSome @Surjective) Φ :=
    isRepresentableWith_fst_of_isTwoCartesian hsq
      (schemeMap_isRepresentableWith g (P := @Surjective) inferInstance)
  have hb : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (a0.vcomp Φ) := by
    refine compositionRepresentable_of_comp (P₁ := @Etale)
      (P₂ := @Flat ⊓ @LocallyOfFinitePresentation) (P₃ := @Flat ⊓ @LocallyOfFinitePresentation)
      (fun k l hk hl => ?_) a0 Φ hE hΦ
    have := hk
    have := hl.1
    have := hl.2
    exact ⟨inferInstance, inferInstance⟩
  have hbs : IsRepresentableWith (HoldsViaSome @Surjective) (a0.vcomp Φ) := by
    refine compositionRepresentable_of_comp (P₁ := @Surjective) (P₂ := @Surjective)
      (P₃ := @Surjective) (fun k l hk hl => ?_) a0 Φ hS hΦs
    have := hk
    have := hl
    exact inferInstance
  obtain ⟨V⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas U0 F (a0.vcomp Φ) hb hbs
  have hF := SmoothAtlas.isAlgebraicStack F V
  have haut : ∀ {V0 V : Scheme.{u}} (i : V0 ⟶ V), Stacks.Thickenings.IsThickening i →
      ∀ (x : F.toSchPseudofunctor.obj ⟨op V⟩) (σ : x ⟶ x), resm F i σ = 𝟙 _ → σ = 𝟙 x :=
    fun i hi x σ h0 => aut_eq_id_of_isTwoCartesian g s Φ sW hsq
      (fun i' hi' y τ h' => aut_eq_id_of_etaleAtlas FW a0 hE hS i' hi' y τ h') i hi x σ h0
  have hDM := etale_atlas_of_unramified_diagonal F hF (fun T' a b R => by
    obtain ⟨π, hπ⟩ := exists_etalePresentation_isomSpace_locallyOfFiniteType F hF a b R
    exact ⟨π, formallyUnramified_isomToBase_of_aut F haut a b R π, hπ⟩)
  exact hDM.exists_etale_atlas

end HodgeAtoms.Stack
