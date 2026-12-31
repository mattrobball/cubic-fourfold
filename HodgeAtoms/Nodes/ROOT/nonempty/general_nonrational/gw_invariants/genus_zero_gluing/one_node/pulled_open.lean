module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_open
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
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
open TauCeti.Stack.twoFiberProduct (fst snd)

private theorem eq_of_mark {C : Type*} [Category C] {T A A' B B' : C} {p : T ⟶ A} {γ : A ≅ A'}
    {i : A ⟶ B} {δ : B ⟶ B'} {θ : A' ⟶ B'} [IsIso θ] {m : T ⟶ A'} {q : T ⟶ B} {q' : T ⟶ B'}
    (hθ : θ = γ.inv ≫ i ≫ δ) (h₁ : m ≫ θ = q') (h₂ : p ≫ i = q) (h₃ : q ≫ δ = q') :
    p ≫ γ.hom = m := by
  rw [← cancel_mono θ, h₁, ← h₃, ← h₂, hθ]
  simp

private theorem apply_comm {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z}
    (e : f ≫ g = f' ≫ g') (t : X) : g (f t) = g' (f' t) := by
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]

private theorem matched_of_marks {C : Type*} [Category C] {T A A' B B' E : C} {p : T ⟶ A}
    {a : A ⟶ A'} {l : A ⟶ B} {l' : A' ⟶ B'} {a' : B ⟶ B'} {q : T ⟶ E} {e : E ⟶ B'} {f : B' ⟶ E}
    {r : B ⟶ E} {k : T ⟶ A'} {k' : T ⟶ B'} (h₁ : p ≫ a = k) (h₂ : q ≫ e = k') (hk : k ≫ l' = k')
    (n : a ≫ l' = l ≫ a') (hf : e ≫ f = 𝟙 E) (hr : r = a' ≫ f) : p ≫ l ≫ r = q := by
  rw [hr, ← Category.assoc l, ← n, Category.assoc, ← Category.assoc, h₁, ← Category.assoc, hk, ← h₂,
    Category.assoc, hf, Category.comp_id]

/-- The point of the pulled back family at the pulled back section is the mark. -/
theorem sectionStack_pulled_mark {Q M U : StackInGroupoids.{u}}
    (x : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (K : CoGrothendieck M.toSchPseudofunctor ⥤ Scheme.{u}) (b : ∀ z, K.obj z ⟶ z.base)
    (h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base)
    (A : SectionStack K b h π)
    (A' : SectionStack (CoGrothendieck.map x ⋙ K) (fun z => b ((CoGrothendieck.map x).obj z))
      (fun f => h ((CoGrothendieck.map x).map f)) (fst.{u + 1, u} x π))
    (spec : ∀ (T : Scheme.{u})
      (u : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor),
      (A'.point at(T,u)).1 ≫ K.map ((CoGrothendieck.ι _ T).map u.iso.hom) = (A.point at(T,u.snd)).1)
    (σ : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (mk : ∀ z, (sectionPresheaf K b h).obj (op z))
    (hmk : ∀ (T : Scheme.{u}) (m : M.toSchPseudofunctor.obj ⟨op T⟩) (θ : m ≅ val(π,T,val(σ,T,m))),
      (mk at(T,m)).1 ≫ K.map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,val(σ,T,m))).1)
    (t : Q.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} x π)
    (c : t ≫ (fst.{u + 1, u} x π) ≅ 𝟙 _) (d : t ≫ (snd.{u + 1, u} x π) ≅ x ≫ σ)
    (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) :
    (A'.point at(T,val(t,T,q))).1 ≫ (CoGrothendieck.map x ⋙ K).map
        ((CoGrothendieck.ι Q.toSchPseudofunctor T).map ((c.hom.as.app ⟨op T⟩).toNatTrans.app q)) =
      (mk at(T,val(x,T,q))).1 := by
  let u : CategoricalPullback (x.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor := val(t,T,q)
  let γ : u.fst ≅ q :=
    { hom := (c.hom.as.app ⟨op T⟩).toNatTrans.app q
      inv := (c.inv.as.app ⟨op T⟩).toNatTrans.app q
      hom_inv_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app q) c.hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app q) c.inv_hom_id }
  let δ : u.snd ≅ val(σ,T,val(x,T,q)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d ⟨op T⟩)).app q
  let θ : val(x,T,q) ≅ val(π,T,val(σ,T,val(x,T,q))) :=
    ((x.app ⟨op T⟩).toFunctor.mapIso γ).symm ≪≫ u.iso ≪≫ (π.app ⟨op T⟩).toFunctor.mapIso δ
  have e₃ : (A.point at(T,u.snd)).1 ≫ K.map ((CoGrothendieck.ι _ T).map
      ((π.app ⟨op T⟩).toFunctor.map δ.hom)) = (A.point at(T,val(σ,T,val(x,T,q)))).1 := by
    have n := A.natural ((CoGrothendieck.ι _ T).map δ.hom)
    have e := sectionPresheaf_map_comp K b h ((CoGrothendieck.map π).map
      ((CoGrothendieck.ι _ T).map δ.hom)) (A.point at(T,val(σ,T,val(x,T,q))))
    rw [← coGrothendieck_map_ι_map]
    exact ((congrArg (fun t => t.1 ≫ K.map ((CoGrothendieck.map π).map
      ((CoGrothendieck.ι _ T).map δ.hom))) n).symm.trans e).trans (Category.id_comp _)
  let J := CoGrothendieck.ι M.toSchPseudofunctor T ⋙ K
  have fin : (A'.point at(T,u)).1 ≫ (J.mapIso ((x.app ⟨op T⟩).toFunctor.mapIso γ)).hom =
      (mk at(T,val(x,T,q))).1 :=
    eq_of_mark (θ := (J.mapIso θ).hom) (by
      change J.map (_ ≫ _ ≫ _) = _
      rw [J.map_comp, J.map_comp]
      rfl) (hmk T _ θ) (spec T u) e₃
  refine Eq.trans (congrArg (fun k => (A'.point at(T,u)).1 ≫ K.map k) ?_) fin
  exact coGrothendieck_map_ι_map x T γ.hom

/-- **The common open part of two pulled back universal curves.** Let `x : Q ⟶ M₁` and `g : Q ⟶ M₂`
be maps of stacks and `U₁`, `U₂` the stacks of sections of families `K₁`, `K₂` over `M₁`, `M₂`. Over `Q` let
the family of `g` be glued from the family of `x` and a family `K₀` along a section `m` and a section
`m₀`, and let marks of the two families match and avoid `m`. Then the pullbacks of `U₁` and `U₂` to
`Q` have a common open part that contains the pulled back marks. -/
theorem exists_marked_open {Q M₁ M₂ U₁ U₂ : StackInGroupoids.{u}}
    (x : Q.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (g : Q.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (π₁ : U₁.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (σ₁ : M₁.toSchPseudofunctor ⟶ U₁.toSchPseudofunctor)
    (σ₂ : M₂.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor) (r₁ : σ₁ ≫ π₁ ≅ 𝟙 _) (r₂ : σ₂ ≫ π₂ ≅ 𝟙 _)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (b₁ : ∀ z, K₁.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u}) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (k₁ : ∀ z, (sectionPresheaf K₁ b₁ h₁).obj (op z))
    (k₂ : ∀ z, (sectionPresheaf K₂ b₂ h₂).obj (op z))
    (hk₁ : ∀ (T : Scheme.{u}) (m : M₁.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ val(π₁,T,val(σ₁,T,m))),
      (k₁ at(T,m)).1 ≫ K₁.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,val(σ₁,T,m))).1)
    (hk₂ : ∀ (T : Scheme.{u}) (m : M₂.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ val(π₂,T,val(σ₂,T,m))),
      (k₂ at(T,m)).1 ≫ K₂.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,val(σ₂,T,m))).1)
    (K₀ : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}) (b₀ : ∀ z, K₀.obj z ⟶ z.base)
    (h₀ : ∀ {z w} (f : z ⟶ w), IsPullback (K₀.map f) (b₀ z) (b₀ w) f.base)
    (L : CoGrothendieck.map x ⋙ K₁ ⟶ CoGrothendieck.map g ⋙ K₂) (R : K₀ ⟶ CoGrothendieck.map g ⋙ K₂)
    (hL : ∀ z, L.app z ≫ b₂ ((CoGrothendieck.map g).obj z) = b₁ ((CoGrothendieck.map x).obj z))
    (hR : ∀ z, R.app z ≫ b₂ ((CoGrothendieck.map g).obj z) = b₀ z)
    (m : ∀ z, (sectionPresheaf K₁ b₁ h₁).obj (op z)) (m₀ : ∀ z, z.base ⟶ K₀.obj z)
    (nm : ∀ {z w} (f : z ⟶ w), (m z).1 ≫ K₁.map f = f.base ≫ (m w).1)
    (cm : ∀ z, IsClosedImmersion (m z).1) (cm₀ : ∀ z, IsClosedImmersion (m₀ z))
    (cL : ∀ z, IsClosedImmersion (L.app z)) (cR : ∀ z, IsClosedImmersion (R.app z))
    (po : ∀ z, IsPushout (m ((CoGrothendieck.map x).obj z)).1 (m₀ z) (L.app z) (R.app z))
    (hk : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      (k₁ at(T,val(x,T,q))).1 ≫ L.app at(T,q) = (k₂ at(T,val(g,T,q))).1)
    (hne : ∀ (z : CoGrothendieck M₁.toSchPseudofunctor) (s s' : z.base), (k₁ z).1 s ≠ (m z).1 s') :
    ∃ (t₁ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (t₂ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (A : StackInGroupoids.{u})
      (u₁ : A.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion (twoFibreProductStack x π₁).toSchPseudofunctor
        A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion (twoFibreProductStack g π₂).toSchPseudofunctor
        A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ (fst.{u + 1, u} x π₁) ≅ u₂ ≫ (fst.{u + 1, u} g π₂)) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧
      Nonempty (s ≫ u₂ ≅ t₂) ∧ Nonempty (t₁ ≫ (snd.{u + 1, u} x π₁) ≅ x ≫ σ₁) ∧
      Nonempty (t₂ ≫ (snd.{u + 1, u} g π₂) ≅ g ≫ σ₂) := by
  obtain ⟨B₁, e₁⟩ := exists_pulled_points x π₁ K₁ b₁ h₁ A₁
  obtain ⟨B₂, e₂⟩ := exists_pulled_points g π₂ K₂ b₂ h₂ A₂
  let cell₁ : 𝟙 _ ≫ x ≅ (x ≫ σ₁) ≫ π₁ :=
    λ_ x ≪≫ (α_ x σ₁ π₁ ≪≫ whiskerLeftIso x r₁ ≪≫ ρ_ x).symm
  let cell₂ : 𝟙 _ ≫ g ≅ (g ≫ σ₂) ≫ π₂ :=
    λ_ g ≪≫ (α_ g σ₂ π₂ ≪≫ whiskerLeftIso g r₂ ≪≫ ρ_ g).symm
  let t₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} x π₁ (𝟙 _) (x ≫ σ₁) cell₁
  let t₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g π₂ (𝟙 _) (g ≫ σ₂) cell₂
  let c₁ : t₁ ≫ (fst.{u + 1, u} x π₁) ≅ 𝟙 _ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} x π₁ _ _ cell₁
  let c₂ : t₂ ≫ (fst.{u + 1, u} g π₂) ≅ 𝟙 _ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g π₂ _ _ cell₂
  let d₁ : t₁ ≫ (snd.{u + 1, u} x π₁) ≅ x ≫ σ₁ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} x π₁ _ _ cell₁
  let d₂ : t₂ ≫ (snd.{u + 1, u} g π₂) ≅ g ≫ σ₂ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g π₂ _ _ cell₂
  clear_value c₁ c₂ d₁ d₂
  have p₁ := sectionStack_pulled_mark x π₁ K₁ b₁ h₁ A₁ B₁ e₁ σ₁ k₁ hk₁ t₁ c₁ d₁
  have p₂ := sectionStack_pulled_mark g π₂ K₂ b₂ h₂ A₂ B₂ e₂ σ₂ k₂ hk₂ t₂ c₂ d₂
  clear_value t₁ t₂
  clear e₁ e₂ hk₁ hk₂ cell₁ cell₂
  obtain ⟨A, u₁, u₂, s, o₁, o₂, i, j₁, j₂⟩ := exists_open_of_glued
    (P₁ := twoFibreProductStack x π₁) (P₂ := twoFibreProductStack g π₂) (fst.{u + 1, u} x π₁) (fst.{u + 1, u} g π₂)
    (CoGrothendieck.map x ⋙ K₁) (CoGrothendieck.map g ⋙ K₂) K₀
    (fun z => b₁ ((CoGrothendieck.map x).obj z)) (fun z => b₂ ((CoGrothendieck.map g).obj z)) b₀
    (fun f => h₁ ((CoGrothendieck.map x).map f)) (fun f => h₂ ((CoGrothendieck.map g).map f)) h₀
    B₁ B₂ L R hL hR (fun z => m ((CoGrothendieck.map x).obj z)) m₀
    (fun f => nm ((CoGrothendieck.map x).map f)) (fun z => cm _) cm₀ cL cR po t₁ t₂ (c₁ ≪≫ c₂.symm)
    (by
      intro T q
      let J := CoGrothendieck.ι Q.toSchPseudofunctor T ⋙ CoGrothendieck.map g ⋙ K₂
      let a₁ : val((fst.{u + 1, u} x π₁),T,val(t₁,T,q)) ⟶ q := (c₁.hom.as.app ⟨op T⟩).toNatTrans.app q
      let a₂ : val((fst.{u + 1, u} g π₂),T,val(t₂,T,q)) ⟶ q := (c₂.hom.as.app ⟨op T⟩).toNatTrans.app q
      let a₃ : q ⟶ val((fst.{u + 1, u} g π₂),T,val(t₂,T,q)) := (c₂.inv.as.app ⟨op T⟩).toNatTrans.app q
      have a₂₃ : a₂ ≫ a₃ = 𝟙 _ :=
        congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app q) c₂.hom_inv_id
      exact matched_of_marks (e := J.map a₂) (f := J.map a₃) (a' := J.map a₁)
        (p₁ T q) (p₂ T q) (hk T q) (L.naturality ((CoGrothendieck.ι _ T).map a₁))
        (by rw [← J.map_comp, a₂₃, J.map_id]) (J.map_comp a₁ a₃))
    (by
      rintro T q t ⟨s', hs⟩
      let a₁ : val((fst.{u + 1, u} x π₁),T,val(t₁,T,q)) ⟶ q := (c₁.hom.as.app ⟨op T⟩).toNatTrans.app q
      let f := (CoGrothendieck.map x).map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map a₁)
      refine hne at(T,val(x,T,q)) t (f.base s') ?_
      have e₁ : K₁.map f ((B₁.point at(T,val(t₁,T,q))).1 t) = (k₁ at(T,val(x,T,q))).1 t :=
        (apply_comm ((p₁ T q).trans (Category.id_comp _).symm) t).trans rfl
      exact e₁.symm.trans ((congrArg (K₁.map f) hs.symm).trans (apply_comm (nm f) s')))
  exact ⟨t₁, t₂, A, u₁, u₂, s, o₁, o₂, i, j₁, j₂, ⟨d₁⟩, ⟨d₂⟩⟩

end HodgeAtoms.Stack
