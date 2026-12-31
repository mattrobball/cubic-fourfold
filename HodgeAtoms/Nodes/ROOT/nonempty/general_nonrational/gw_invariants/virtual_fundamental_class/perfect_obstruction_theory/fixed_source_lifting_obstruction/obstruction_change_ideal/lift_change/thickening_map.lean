module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

/-- An étale algebraic-space map to a scheme is étale on some presentation. -/
theorem holdsViaSome_etale_of_isEtaleSpaceHom
    {Z : AlgSpace.{u}} {T : Scheme.{u}}
    (q : Z ⟶ AlgSpace.ofScheme.obj T) (h : IsEtaleSpaceHom q) :
    HoldsViaSome @Etale q.hom := by
  have hhom : homOfStrongTrans (Pseudofunctor.ofPresheafMap.{u + 1} q.hom) = q.hom := by
    ext c x
    rfl
  exact hhom ▸ holdsViaSome_homOfStrongTrans _ ((isEtaleSpaceHom_iff q).mp h)

/-- Sections over a square-zero thickening of a scheme lift uniquely across an
étale-on-a-presentation map to a scheme. -/
theorem existsUnique_section_of_thickening
    {T₀ T : Scheme.{u}} (i : T₀ ⟶ T)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (P : AlgSpace.{u}) (q : P ⟶ AlgSpace.ofScheme.obj T)
    (hq : HoldsViaSome @Etale q.hom) (σ₀ : yoneda.obj T₀ ⟶ P.obj)
    (hσ₀ : σ₀ ≫ q.hom = yoneda.map i) :
    ∃! σ : yoneda.obj T ⟶ P.obj, σ ≫ q.hom = 𝟙 _ ∧ yoneda.map i ≫ σ = σ₀ := by
  have hbij := thickeningEtaleSectionBijective i hi P q hq
  have key2 : ∀ x : P.obj.obj (op T),
      yonedaEquiv.symm (P.obj.map i.op x) = yoneda.map i ≫ yonedaEquiv.symm x :=
    fun x => yonedaEquiv_symm_map i.op x
  have key : ∀ σ : yoneda.obj T ⟶ P.obj,
      yonedaEquiv.symm (P.obj.map i.op (yonedaEquiv σ)) = yoneda.map i ≫ σ := fun σ => by
    rw [key2, Equiv.symm_apply_apply]
  have hsec : ∀ σ : yoneda.obj T ⟶ P.obj, σ ≫ q.hom = 𝟙 _ →
      q.hom.app (op T) (yonedaEquiv σ) = (𝟙 T : (yoneda.obj T).obj (op T)) := by
    intro σ hσ
    rw [← yonedaEquiv_comp, hσ]
    rfl
  have hs₀ : q.hom.app (op T₀) (yonedaEquiv σ₀) =
      (i : (yoneda.obj T).obj (op T₀)) := by
    rw [← yonedaEquiv_comp, hσ₀]
    exact yonedaEquiv_yoneda_map i
  obtain ⟨s, hs⟩ := hbij.2 ⟨yonedaEquiv σ₀, hs₀⟩
  have hs' : P.obj.map i.op s.1 = yonedaEquiv σ₀ := congrArg Subtype.val hs
  refine ⟨yonedaEquiv.symm s.1, ⟨?_, ?_⟩, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, s.2]
    rfl
  · rw [← key2, hs', Equiv.symm_apply_apply]
  · rintro σ ⟨h1, h2⟩
    have hσs : (⟨yonedaEquiv σ, hsec σ h1⟩ : { s' : P.obj.obj (op T) //
        q.hom.app (op T) s' = (𝟙 T : (yoneda.obj T).obj (op T)) }) = s := by
      apply hbij.1
      apply Subtype.ext
      show P.obj.map i.op (yonedaEquiv σ) = P.obj.map i.op s.1
      rw [hs']
      apply yonedaEquiv.symm.injective
      rw [key, h2, Equiv.symm_apply_apply]
    have hv : yonedaEquiv σ = s.1 := congrArg Subtype.val hσs
    rw [← hv, Equiv.symm_apply_apply]

/-- Maps from a square-zero thickening of a scheme lift uniquely along an étale
morphism of algebraic spaces once the restriction and the target map are fixed. -/
theorem existsUnique_lift_of_thickening
    {A Y : AlgSpace.{u}} (p : A ⟶ Y) (hp : IsEtaleSpaceHom p)
    {T₀ T : Scheme.{u}} (i : T₀ ⟶ T)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (x : yoneda.obj T ⟶ Y.obj) (b : yoneda.obj T₀ ⟶ A.obj)
    (hb : b ≫ p.hom = yoneda.map i ≫ x) :
    ∃! a : yoneda.obj T ⟶ A.obj, a ≫ p.hom = x ∧ yoneda.map i ≫ a = b := by
  let ZAlg : AlgSpace.{u} := ⟨pullback x p.hom,
    isAlgebraicSpace_pullback x p.hom (IsAlgebraicSpace.yoneda_obj T) A.property Y.property⟩
  let qZ : ZAlg ⟶ AlgSpace.ofScheme.obj T := ObjectProperty.homMk (pullback.fst x p.hom)
  let sndZ : ZAlg ⟶ A := ObjectProperty.homMk (pullback.snd x p.hom)
  have hpb : IsPullback (pullback.fst x p.hom) (pullback.snd x p.hom) x p.hom :=
    IsPullback.of_hasPullback _ _
  have hqZEt : IsEtaleSpaceHom qZ :=
    isEtaleSpaceHom_of_isPullback_fst qZ sndZ (ObjectProperty.homMk x) p hpb hp
  have hqZ : HoldsViaSome @Etale qZ.hom := holdsViaSome_etale_of_isEtaleSpaceHom qZ hqZEt
  obtain ⟨σ, ⟨hσ1, hσ2⟩, hσu⟩ := existsUnique_section_of_thickening i hi ZAlg qZ hqZ
    (hpb.lift (yoneda.map i) b hb.symm) (hpb.lift_fst _ _ _)
  have hσ1' : σ ≫ pullback.fst x p.hom = 𝟙 _ := hσ1
  refine ⟨σ ≫ pullback.snd x p.hom, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← hpb.w, ← Category.assoc, hσ1', Category.id_comp]
  · rw [← Category.assoc, hσ2, hpb.lift_snd]
  · rintro a ⟨ha1, ha2⟩
    have hlift : yoneda.map i ≫ hpb.lift (𝟙 _) a (by rw [Category.id_comp, ha1]) =
        hpb.lift (yoneda.map i) b hb.symm := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, Category.comp_id, hpb.lift_fst]
      · rw [Category.assoc, hpb.lift_snd, hpb.lift_snd, ha2]
    have hl := hσu (hpb.lift (𝟙 _) a (by rw [Category.id_comp, ha1]))
      ⟨hpb.lift_fst _ _ _, hlift⟩
    rw [← hl, hpb.lift_snd]

/-- Unique lifting along an étale map of algebraic spaces, for a square-zero thickening of spaces
isomorphic to schemes. -/
theorem existsUnique_lift_of_isEtaleSpaceHom {P₀ P Q Z : AlgSpace.{u}} (c : P₀ ⟶ P) (v : Q ⟶ Z)
    (hv : IsEtaleSpaceHom v) {U₀ U : Scheme.{u}} (e₀ : P₀ ≅ AlgSpace.ofScheme.obj U₀)
    (e : P ≅ AlgSpace.ofScheme.obj U) (t : U₀ ⟶ U)
    (ht : AlgSpace.ofScheme.map t = e₀.inv ≫ c ≫ e.hom) (hthick : IsSquareZeroThickening t)
    (x : P ⟶ Z) (b : P₀ ⟶ Q) (h : b ≫ v = c ≫ x) :
    ∃! a : P ⟶ Q, a ≫ v = x ∧ c ≫ a = b := by
  have hsq : (e₀.inv ≫ b) ≫ v = AlgSpace.ofScheme.map t ≫ e.inv ≫ x := by
    rw [ht]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, h]
  obtain ⟨a, ⟨ha₁, ha₂⟩, hu⟩ := existsUnique_lift_of_thickening v hv t hthick (e.inv ≫ x).hom
    (e₀.inv ≫ b).hom (congrArg (fun m => m.hom) hsq)
  let a' : AlgSpace.ofScheme.obj U ⟶ Q := ObjectProperty.homMk a
  have ha₁' : a' ≫ v = e.inv ≫ x := ObjectProperty.hom_ext _ ha₁
  have ha₂' : AlgSpace.ofScheme.map t ≫ a' = e₀.inv ≫ b := ObjectProperty.hom_ext _ ha₂
  refine ⟨e.hom ≫ a', ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ha₁', Iso.hom_inv_id_assoc]
  · rw [ht, Category.assoc, Category.assoc] at ha₂'
    exact (cancel_epi e₀.inv).mp ha₂'
  · rintro d ⟨hd₁, hd₂⟩
    have h₁ : (e.inv ≫ d) ≫ v = e.inv ≫ x := by rw [Category.assoc, hd₁]
    have h₂ : AlgSpace.ofScheme.map t ≫ e.inv ≫ d = e₀.inv ≫ b := by
      rw [ht]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hd₂]
    have h₃ : (e.inv ≫ d).hom = a := hu _
      ⟨congrArg (fun m => m.hom) h₁, congrArg (fun m => m.hom) h₂⟩
    have h₄ : e.inv ≫ d = a' := ObjectProperty.hom_ext _ h₃
    rw [← h₄, Iso.hom_inv_id_assoc]

/-- Two families of thickenings of the same algebraic spaces, the first mapping to a space `Z` and the
second étale over `Z`: there is a unique, hence natural, map from the first family to the second one
over `Z` and under the given spaces. -/
theorem exists_natural_map_of_thickening {C : Type*} [Category C] (P₀ P Q : C ⥤ AlgSpace.{u})
    (c : P₀ ⟶ P) (d : P₀ ⟶ Q) {Z : AlgSpace.{u}} (v : ∀ A, Q.obj A ⟶ Z)
    (hv : ∀ A, IsEtaleSpaceHom (v A)) (hvn : ∀ {A A' : C} (r : A ⟶ A'), Q.map r ≫ v A' = v A)
    (x : ∀ A, P.obj A ⟶ Z) (hxn : ∀ {A A' : C} (r : A ⟶ A'), P.map r ≫ x A' = x A)
    (h : ∀ A, d.app A ≫ v A = c.app A ≫ x A) (U₀ U : C → Scheme.{u})
    (e₀ : ∀ A, P₀.obj A ≅ AlgSpace.ofScheme.obj (U₀ A))
    (e : ∀ A, P.obj A ≅ AlgSpace.ofScheme.obj (U A)) (t : ∀ A, U₀ A ⟶ U A)
    (ht : ∀ A, AlgSpace.ofScheme.map (t A) = (e₀ A).inv ≫ c.app A ≫ (e A).hom)
    (hthick : ∀ A, IsSquareZeroThickening (t A)) :
    ∃ w : ∀ A, P.obj A ⟶ Q.obj A, (∀ A, w A ≫ v A = x A) ∧ (∀ A, c.app A ≫ w A = d.app A) ∧
      ∀ {A A' : C} (r : A ⟶ A'), P.map r ≫ w A' = w A ≫ Q.map r := by
  choose w hw using fun A => existsUnique_lift_of_isEtaleSpaceHom (c.app A) (v A) (hv A) (e₀ A) (e A)
    (t A) (ht A) (hthick A) (x A) (d.app A) (h A)
  refine ⟨w, fun A => (hw A).1.1, fun A => (hw A).1.2, fun {A A'} r => ?_⟩
  have hsq : (d.app A ≫ Q.map r) ≫ v A' = c.app A ≫ x A := by
    rw [Category.assoc, hvn r, h A]
  obtain ⟨a, _, hu⟩ := existsUnique_lift_of_isEtaleSpaceHom (c.app A) (v A') (hv A') (e₀ A) (e A)
    (t A) (ht A) (hthick A) (x A) (d.app A ≫ Q.map r) hsq
  refine (hu _ ⟨?_, ?_⟩).trans (hu _ ⟨?_, ?_⟩).symm
  · rw [Category.assoc, (hw A').1.1, hxn r]
  · rw [← Category.assoc, ← c.naturality r, Category.assoc, (hw A').1.2, d.naturality r]
  · rw [Category.assoc, hvn r, (hw A).1.1]
  · rw [← Category.assoc, (hw A).1.2]

end HodgeAtoms.Stack
