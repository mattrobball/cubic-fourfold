module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

private theorem map_ι_id {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (F : (CoGrothendieck Q)ᵒᵖ ⥤ Type u) (T : Scheme.{u}) (q : Q.obj ⟨op T⟩) (v : F.obj (op at(T,q))) :
    F.map ((CoGrothendieck.ι Q T).map (𝟙 q)).op v = v := by
  rw [CategoryTheory.Functor.map_id]
  exact congrArg (fun k => (ConcreteCategory.hom k) v) (F.map_id (op at(T,q)))

/-- Moving a point along an isomorphism, an arrow and an isomorphism. -/
private theorem comp_eq_of_square {C : Type*} [Category C] {T A B A' B' : C} {s : T ⟶ A} {t : T ⟶ B}
    {s' : T ⟶ A'} {t' : T ⟶ B'} {i : A ⟶ B} {j : B ⟶ A} {f : A ⟶ A'} {i' : A' ⟶ B'} {g : B ⟶ B'}
    (hij : i ≫ j = 𝟙 A) (h₁ : s ≫ i = t) (h₂ : s ≫ f = s') (h₃ : s' ≫ i' = t')
    (hg : g = j ≫ f ≫ i') : t ≫ g = t' := by
  subst h₁ h₂ h₃ hg
  simp only [Category.assoc]
  rw [← Category.assoc i j, hij, Category.id_comp]

/-- **Base change of a stack of points.** Let the objects of `U`, a stack over `M`, be the points of a
family `K` over `M`. Then for a map `x : Q ⟶ M` the objects of the fibre product of `Q` and `U` are
the points of the family pulled back to `Q`. -/
theorem exists_pulled_points {Q M U : StackInGroupoids.{u}}
    (x : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (K : CoGrothendieck M.toSchPseudofunctor ⥤ Scheme.{u}) (b : ∀ z, K.obj z ⟶ z.base)
    (h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base)
    (A : SectionStack K b h π) :
    ∃ A' : SectionStack (CoGrothendieck.map x ⋙ K) (fun z => b ((CoGrothendieck.map x).obj z))
        (fun f => h ((CoGrothendieck.map x).map f)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} x π),
      ∀ (T : Scheme.{u}) (u : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor),
        (A'.point at(T,u)).1 ≫ K.map ((CoGrothendieck.ι _ T).map u.iso.hom) =
          (A.point at(T,u.snd)).1 := by
  obtain ⟨a, n, l, s⟩ := A
  let F := sectionPresheaf (CoGrothendieck.map x ⋙ K) (fun z => b ((CoGrothendieck.map x).obj z))
    (fun f => h ((CoGrothendieck.map x).map f))
  let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} x π
  let r := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} x π
  let cell : p ≫ x ≅ r ≫ π := TauCeti.Stack.twoFiberProduct.iso x π
  let v (w : CoGrothendieck (TauCeti.Stack.twoFiberProduct.{u + 1, u} x π)) :
      (CoGrothendieck.map (p ≫ x)).obj w ⟶ (CoGrothendieck.map (r ≫ π)).obj w :=
    (CoGrothendieck.ι M.toSchPseudofunctor w.base).map
      ((cell.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)
  let a' (w) : F.obj (op ((CoGrothendieck.map p).obj w)) :=
    (sectionPresheaf K b h).map (v w).op (a ((CoGrothendieck.map r).obj w))
  have spec (T : Scheme.{u})
      (u : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor) :
      (a' at(T,u)).1 ≫ K.map ((CoGrothendieck.ι _ T).map u.iso.hom) = (a at(T,u.snd)).1 :=
    (sectionPresheaf_map_comp K b h ((CoGrothendieck.ι _ T).map u.iso.hom) (a at(T,u.snd))).trans
      (Category.id_comp _)
  refine ⟨⟨a', ?_, ?_, ?_⟩, spec⟩
  · intro w w' f
    have h' := presheaf_cell_naturality x π a p r n (coGrothendieckMapIso cell).hom f
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieck_map_comp_map] at h'
    exact h'
  · intro T u u' θ hθ
    let u₁ : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor := u
    let u₂ : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor := u'
    let θ' : u₁.fst ⟶ u₂.fst := θ
    let ψ := u₁.iso.inv ≫ (x.app ⟨op T⟩).toFunctor.map θ' ≫ u₂.iso.hom
    have e₁ : (a' at(T,u)).1 ≫ K.map ((CoGrothendieck.ι _ T).map
        ((x.app ⟨op T⟩).toFunctor.map θ')) = (a' at(T,u')).1 := by
      have e := sectionPresheaf_map_comp _ _ (fun f => h ((CoGrothendieck.map x).map f))
        ((CoGrothendieck.ι _ T).map θ) (a' at(T,u'))
      rw [← coGrothendieck_map_ι_map]
      exact ((congrArg (fun t => t.1 ≫ K.map ((CoGrothendieck.map x).map
        ((CoGrothendieck.ι _ T).map θ))) hθ).symm.trans e).trans (Category.id_comp _)
    have e₂ : (a at(T,u₁.snd)).1 ≫ K.map ((CoGrothendieck.ι _ T).map ψ) = (a at(T,u₂.snd)).1 := by
      refine comp_eq_of_square (i := K.map ((CoGrothendieck.ι _ T).map u₁.iso.hom))
        (j := K.map ((CoGrothendieck.ι _ T).map u₁.iso.inv))
        (i' := K.map ((CoGrothendieck.ι _ T).map u₂.iso.hom)) ?_ (spec T u₁) e₁ (spec T u₂) ?_
      · rw [← K.map_comp, ← CategoryTheory.Functor.map_comp, u₁.iso.hom_inv_id,
          CategoryTheory.Functor.map_id, K.map_id]
      · rw [← K.map_comp, ← K.map_comp, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp]
    obtain ⟨e, he, hu⟩ := l T u₁.snd u₂.snd ψ
      (sectionPresheaf_map_eq K b h _ _ _ (e₂.trans (Category.id_comp _).symm))
    refine ⟨(⟨θ', e, by rw [he, Iso.hom_inv_id_assoc]⟩ : u₁ ⟶ u₂), rfl, fun g hg => ?_⟩
    let g' : u₁ ⟶ u₂ := g
    have hg' : g'.fst = θ' := hg
    refine CategoricalPullback.hom_ext hg' (hu g'.snd ?_)
    change _ = u₁.iso.inv ≫ (x.app ⟨op T⟩).toFunctor.map θ' ≫ u₂.iso.hom
    rw [← hg', g'.w, Iso.inv_hom_id_assoc]
  · intro T q σ
    obtain ⟨u, φ, hu⟩ := s T ((x.app ⟨op T⟩).toFunctor.obj q) σ
    refine ⟨(⟨q, u, φ⟩ : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor),
      Iso.refl _, ?_⟩
    exact (map_ι_id F T q _).trans hu

end HodgeAtoms.Stack
