module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.route.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

/-- The cell of the inverse isomorphism of maps of stacks is the inverse cell. -/
private theorem cellAt_inverse {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) [IsGroupoid (Y.obj V)] :
    cellAt e.inv V x = CategoryTheory.inv (cellAt e.hom V x) :=
  IsIso.eq_inv_of_hom_inv_id
    (congrArg (fun m => (m.as.app V).toNatTrans.app x) e.hom_inv_id)

/-- Naturality of a two-cell of stacks, at an arrow. -/
private theorem cellAt_naturality {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X.obj V} (m : x ⟶ y) :
    (a.app V).toFunctor.map m ≫ cellAt e.hom V y =
      cellAt e.hom V x ≫ (b.app V).toFunctor.map m :=
  (e.hom.as.app V).toNatTrans.naturality m

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The square of the second chart is that of the first one, conjugated. -/
private theorem square_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {g₁a g₂a g₁b g₂b qs qt ra rb ua₁ ub₁ ua₂ ub₂ ps pt pa pb : A}
    (Γ₁ : qs ⟶ qt) (Γ₂ : ra ⟶ rb) (Qa₁ : qs ⟶ ua₁) (Qa₂ : ra ⟶ ua₂) (Qb₁ : qt ⟶ ub₁)
    (Qb₂ : rb ⟶ ub₂) (w₁a : g₁a ⟶ ua₁) (w₂a : g₂a ⟶ ua₂) (w₁b : g₁b ⟶ ub₁)
    (w₂b : g₂b ⟶ ub₂) (G₁ : g₁a ⟶ g₁b) (G₂ : g₂a ⟶ g₂b) (Xa : g₁a ⟶ g₂a) (Xb : g₁b ⟶ g₂b)
    {va₁ vb₁ va₂ vb₂ : A} (U₁a : ua₁ ⟶ va₁) (U₁b : ub₁ ⟶ vb₁) (U₂a : ua₂ ⟶ va₂)
    (U₂b : ub₂ ⟶ vb₂) (S₁ : qs ⟶ ps) (S₂ : qt ⟶ pt) (R₁ : ra ⟶ pa) (R₂ : rb ⟶ pb)
    (Pa₁ : ps ⟶ va₁) (Pb₁ : pt ⟶ vb₁) (Pa₂ : pa ⟶ va₂) (Pb₂ : pb ⟶ vb₂)
    (Ka : va₂ ⟶ va₁) (Kb : vb₂ ⟶ vb₁)
    (Γ₁i : qt ⟶ qs) (Γ₂i : rb ⟶ ra) (S₂i : pt ⟶ qt) (R₂i : pb ⟶ rb)
    (hΓ₁ : Γ₁ ≫ Γ₁i = 𝟙 _) (hΓ₂ : Γ₂ ≫ Γ₂i = 𝟙 _) (hS₂ : S₂ ≫ S₂i = 𝟙 _)
    (hR₂ : R₂ ≫ R₂i = 𝟙 _)
    (h₁ : Qa₁ ≫ inv w₁a ≫ G₁ ≫ w₁b = Γ₁ ≫ Qb₁) (h₂ : Qa₂ ≫ inv w₂a ≫ G₂ ≫ w₂b = Γ₂ ≫ Qb₂)
    (hX : G₁ ≫ Xb = Xa ≫ G₂) (s₁ : Qa₁ ≫ U₁a = S₁ ≫ Pa₁) (s₂ : Qb₁ ≫ U₁b = S₂ ≫ Pb₁)
    (r₁ : Qa₂ ≫ U₂a = R₁ ≫ Pa₂) (r₂ : Qb₂ ≫ U₂b = R₂ ≫ Pb₂)
    (ka : Ka = inv U₂a ≫ inv w₂a ≫ inv Xa ≫ w₁a ≫ U₁a)
    (kb : Kb = inv U₂b ≫ inv w₂b ≫ inv Xb ≫ w₁b ≫ U₁b) :
    R₂i ≫ Γ₂i ≫ R₁ =
      (Pb₂ ≫ Kb ≫ inv Pb₁) ≫ (S₂i ≫ Γ₁i ≫ S₁) ≫ (Pa₁ ≫ inv Ka ≫ inv Pa₂) := by
  obtain rfl : Γ₁i = inv Γ₁ := IsIso.eq_inv_of_hom_inv_id hΓ₁
  obtain rfl : Γ₂i = inv Γ₂ := IsIso.eq_inv_of_hom_inv_id hΓ₂
  obtain rfl : S₂i = inv S₂ := IsIso.eq_inv_of_hom_inv_id hS₂
  obtain rfl : R₂i = inv R₂ := IsIso.eq_inv_of_hom_inv_id hR₂
  have eS₁ : S₁ = Qa₁ ≫ U₁a ≫ inv Pa₁ := by rw [reassoc_of% s₁, IsIso.hom_inv_id, Category.comp_id]
  have eS₂ : S₂ = Qb₁ ≫ U₁b ≫ inv Pb₁ := by rw [reassoc_of% s₂, IsIso.hom_inv_id, Category.comp_id]
  have eR₁ : R₁ = Qa₂ ≫ U₂a ≫ inv Pa₂ := by rw [reassoc_of% r₁, IsIso.hom_inv_id, Category.comp_id]
  have eR₂ : R₂ = Qb₂ ≫ U₂b ≫ inv Pb₂ := by rw [reassoc_of% r₂, IsIso.hom_inv_id, Category.comp_id]
  have eΓ₁ : Γ₁ = Qa₁ ≫ inv w₁a ≫ G₁ ≫ w₁b ≫ inv Qb₁ := by
    rw [← Category.comp_id Γ₁, ← IsIso.hom_inv_id Qb₁, ← reassoc_of% h₁]
  have eΓ₂ : Γ₂ = Qa₂ ≫ inv w₂a ≫ G₂ ≫ w₂b ≫ inv Qb₂ := by
    rw [← Category.comp_id Γ₂, ← IsIso.hom_inv_id Qb₂, ← reassoc_of% h₂]
  have eG : G₂ = inv Xa ≫ G₁ ≫ Xb := by rw [hX, IsIso.inv_hom_id_assoc]
  subst eS₁ eS₂ eR₁ eR₂ eΓ₁ eΓ₂ eG ka kb
  simp only [IsIso.inv_comp, IsIso.inv_inv, Category.assoc, IsIso.hom_inv_id_assoc,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id,
    Category.id_comp]

/-- Cancel the action comparisons of the two charts against each other. -/
private theorem transport_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {x₁ x₂ x₃ y₁ z₁ yk zk w₁ w₂ w₃ u₁ u₂ v₂ z₂ : A}
    (A₁ : x₂ ⟶ y₁) (c₁ : y₁ ⟶ z₁) (B₁ : z₁ ⟶ x₁) (S₁ : w₁ ⟶ x₁)
    (T₁ : w₂ ⟶ w₁) (S₂i : x₂ ⟶ w₂) (S₃i : x₃ ⟶ w₃) (Ak : x₃ ⟶ yk) (ck : yk ⟶ zk) (Bk : zk ⟶ x₁) (Tk : w₃ ⟶ w₁)
    (A₂ : u₂ ⟶ v₂) (c₂ : v₂ ⟶ z₂) (B₂ : z₂ ⟶ u₁) (M₂ : u₂ ⟶ x₂) (M₁ : x₁ ⟶ u₁)
    (N : v₂ ⟶ yk) (P : z₂ ⟶ zk)
    (_R₁ : A₁ ≫ c₁ ≫ B₁ = S₂i ≫ T₁ ≫ S₁) (Rk : Ak ≫ ck ≫ Bk = S₃i ≫ Tk ≫ S₁)
    (R₂ : A₂ ≫ c₂ ≫ B₂ = M₂ ≫ (S₂i ≫ T₁ ≫ S₁) ≫ M₁)
    (nat : N ≫ ck = c₂ ≫ P) (hB : B₂ = P ≫ Bk ≫ M₁) :
    (inv M₂ ≫ A₂ ≫ N ≫ inv Ak) ≫ S₃i ≫ Tk = S₂i ≫ T₁ := by
  have h : A₂ ≫ c₂ ≫ P ≫ Bk = M₂ ≫ S₂i ≫ T₁ ≫ S₁ := by
    apply (cancel_mono M₁).1
    rw [hB] at R₂
    simpa only [Category.assoc] using R₂
  apply (cancel_mono S₁).1
  apply (cancel_epi M₂).1
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Rk, IsIso.inv_hom_id_assoc, reassoc_of% nat]
  exact h

/-- Every torus point over the same base translates a point of the principal cover. -/
private theorem exists_translate {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (s : (a.principalCover q).X.toSchPseudofunctor.obj V)
    (g : V.as.unop ⟶ (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left)
    (hg : g ≫ (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.hom =
      s.snd.down.as ≫ a.pair.torsorObject.E.hom) :
    ∃ x : (twoFibreProductStack (a.principalProjection q).left
        (a.principalProjection q).left).toSchPseudofunctor.obj V,
      x.fst = s ∧
        (((a.cechGroupTransition q).app V).toFunctor.obj x).down.as = g := by
  let T := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
  let E := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let e : V.as.unop ⟶ E.left := s.snd.down.as
  let W0 : Over (Spec (CommRingCat.of k)) := Over.mk (e ≫ E.hom)
  let gm : W0 ⟶ T.X := Over.homMk g hg
  let em : W0 ⟶ E := Over.homMk e rfl
  let y : V.as.unop ⟶ (T.X ⊗ E).left := (CartesianMonoidalCategory.lift gm em).left
  have hy₁ : y ≫ (fst T.X E).left = g := by
    change (CartesianMonoidalCategory.lift gm em ≫ fst T.X E).left = gm.left
    rw [CartesianMonoidalCategory.lift_fst]
  have hy₂ : y ≫ (snd T.X E).left = e := by
    change (CartesianMonoidalCategory.lift gm em ≫ snd T.X E).left = em.left
    rw [CartesianMonoidalCategory.lift_snd]
  have inv_act : (y ≫ γ[T.X, E].left) ≫ π.left = e ≫ π.left := by
    have h := congrArg Over.Hom.left (IsFppfGTorsor.actOver (G := T.X) (π := π))
    change γ[T.X, E].left ≫ π.left = (snd T.X E).left ≫ π.left at h
    rw [Category.assoc, h, ← Category.assoc, hy₂]
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  have mark : ((schemeStackMap π.left).app V).toFunctor.obj s.snd =
      ((schemeStackMap π.left).app V).toFunctor.obj ⟨⟨y ≫ γ[T.X, E].left⟩⟩ :=
    congrArg (fun m => ULift.up (Discrete.mk m)) inv_act.symm
  let s' : (a.principalCover q).X.toSchPseudofunctor.obj V :=
    ⟨s.fst, ⟨⟨y ≫ γ[T.X, E].left⟩⟩, s.iso ≪≫ eqToIso mark⟩
  let x : (twoFibreProductStack (a.principalProjection q).left
      (a.principalProjection q).left).toSchPseudofunctor.obj V := ⟨s, s', Iso.refl _⟩
  refine ⟨x, rfl, ?_⟩
  have law := (fppfTorsorCechTranslationLaws (G := T.X) π z V x).2.2 y rfl hy₂
  change (((fppfTorsorCechTranslation (G := T.X) π z).app V).toFunctor.obj x).down.as ≫
    (fst T.X E).left = g
  exact (congrArg (· ≫ (fst T.X E).left) law).symm.trans hy₁

/-- Turn the cancelled action comparisons into the square of an arrow of the chart. -/
private theorem finish_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {qs₂ qs qs₃ x₂ x₃ : A} (S₂ : qs₂ ⟶ x₂) (S₂i : x₂ ⟶ qs₂) (T₁ : qs₂ ⟶ qs) (T₃ : qs ⟶ qs₃)
    (Ti : qs₃ ⟶ qs) (S₃ : qs₃ ⟶ x₃) (S₃i : x₃ ⟶ qs₃) (M : x₂ ⟶ x₃)
    (h₂ : S₂ ≫ S₂i = 𝟙 _) (h₃ : Ti ≫ T₃ = 𝟙 _)
    (key : M ≫ S₃i ≫ Ti = S₂i ≫ T₁) (h₄ : S₃ ≫ S₃i = 𝟙 _) :
    (T₁ ≫ T₃) ≫ S₃ = S₂ ≫ M := by
  obtain rfl : S₂i = inv S₂ := IsIso.eq_inv_of_hom_inv_id h₂
  obtain rfl : S₃i = inv S₃ := IsIso.eq_inv_of_hom_inv_id h₄
  obtain rfl : Ti = inv T₃ := by
    rw [← IsIso.inv_eq_of_hom_inv_id h₃, IsIso.inv_inv]
  have h : T₁ = S₂ ≫ M ≫ inv S₃ ≫ inv T₃ := by rw [key, IsIso.hom_inv_id_assoc]
  rw [h]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc]

/-- On a common cover of two charts with one projection to the original stack,
the kernel pair point of the first chart agrees with the one given by the group
coordinate of the second chart. -/
private theorem overlap_points_iso {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Q Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}} {atlas : St X.X ⟶ St Q}
    (actCell : (act.smul ≫ atlas : St (groupSchemeActionProduct G X).X ⟶ St Q) ≅
      groupSchemeActionProjectionPseudofunctor G X ≫ atlas)
    {g₁ : St Z ⟶ St Z₁} {g₂ : St Z ⟶ St Z₂} {f₁ : St Z₁ ⟶ St Q} {f₂ : St Z₂ ⟶ St Q}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : St W ⟶ St P₁} {u₂ : St W ⟶ St P₂}
    (sq₁ : (q₁ ≫ f₁ : St P₁ ⟶ St Q) ≅ p₁ ≫ atlas)
    (sq₂ : (q₂ ≫ f₂ : St P₂ ⟶ St Q) ≅ p₂ ≫ atlas)
    (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂)
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (hκ : ∀ V x, (atlas.app V).toFunctor.map (cellAt κ.hom V x) =
      cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x))
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act)
    (route₁ : ∀ V y, (atlas.app V).toFunctor.map (cellAt O₁.afterAction.hom V y) ≫
        cellAt actCell.hom V ((O₁.transition.app V).toFunctor.obj y) ≫
        (atlas.app V).toFunctor.map (cellAt O₁.before.inv V y) =
      cellAt sq₁.inv V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁).app V).toFunctor.obj y) ≫
        (f₁.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q₁ q₁).inv V y) ≫
        cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁).app V).toFunctor.obj y))
    (route₂ : ∀ V y, (atlas.app V).toFunctor.map (cellAt O₂.afterAction.hom V y) ≫
        cellAt actCell.hom V ((O₂.transition.app V).toFunctor.obj y) ≫
        (atlas.app V).toFunctor.map (cellAt O₂.before.inv V y) =
      cellAt sq₂.inv V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₂ q₂).app V).toFunctor.obj y) ≫
        (f₂.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q₂ q₂).inv V y) ≫
        cellAt sq₂.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂).app V).toFunctor.obj y))
    (cart : IsTwoCartesianWithCell (F := Z₁) (X := Q) (F' := P₁) (X' := X.X) f₁ atlas q₁ p₁ sq₁)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (ay by' : W.toSchPseudofunctor.obj V)
    (ee : (π.app V).toFunctor.obj ay ⟶ (π.app V).toFunctor.obj by')
    (k₁ : (twoFibreProductStack q₁ q₁).toSchPseudofunctor.obj V)
    (k₂ : (twoFibreProductStack q₂ q₂).toSchPseudofunctor.obj V)
    (α₁ : k₁.fst ⟶ (u₁.app V).toFunctor.obj ay) (β₁ : k₁.snd ⟶ (u₁.app V).toFunctor.obj by')
    (α₂ : k₂.fst ⟶ (u₂.app V).toFunctor.obj ay) (β₂ : k₂.snd ⟶ (u₂.app V).toFunctor.obj by')
    (c₁ : (q₁.app V).toFunctor.map α₁ ≫ cellAt σ₁.inv V ay ≫ (g₁.app V).toFunctor.map ee ≫
        cellAt σ₁.hom V by' = k₁.iso.hom ≫ (q₁.app V).toFunctor.map β₁)
    (c₂ : (q₂.app V).toFunctor.map α₂ ≫ cellAt σ₂.inv V ay ≫ (g₂.app V).toFunctor.map ee ≫
        cellAt σ₂.hom V by' = k₂.iso.hom ≫ (q₂.app V).toFunctor.map β₂)
    (s₃ : P₁.toSchPseudofunctor.obj V)
    (xi : (q₁.app V).toFunctor.obj k₁.fst ≅ (q₁.app V).toFunctor.obj s₃)
    (coord : Nonempty (((actFst X.toBase).app V).toFunctor.obj ((O₂.transition.app V).toFunctor.obj k₂) ⟶
      ((actFst X.toBase).app V).toFunctor.obj
        ((O₁.transition.app V).toFunctor.obj ⟨k₁.fst, s₃, xi⟩))) :
    Nonempty (k₁ ⟶ (⟨k₁.fst, s₃, xi⟩ :
      (twoFibreProductStack q₁ q₁).toSchPseudofunctor.obj V)) := by
  have gQ : IsGroupoid (Q.toSchPseudofunctor.obj V) := Q.isGroupoid V.as.unop
  have gM : IsGroupoid (X.X.toSchPseudofunctor.obj V) := X.X.isGroupoid V.as.unop
  have gZ : IsGroupoid (Z₁.toSchPseudofunctor.obj V) := Z₁.isGroupoid V.as.unop
  obtain ⟨gm⟩ := coord
  let x : (twoFibreProductStack q₁ q₁).toSchPseudofunctor.obj V := ⟨k₁.fst, s₃, xi⟩
  let s₁ := k₁.fst
  let s₂ := k₁.snd
  let τk := (O₁.transition.app V).toFunctor.obj x
  let τ₂ := (O₂.transition.app V).toFunctor.obj k₂
  let m₁ : (p₁.app V).toFunctor.obj s₁ ⟶ (p₂.app V).toFunctor.obj k₂.fst :=
    (p₁.app V).toFunctor.map α₁ ≫ CategoryTheory.inv (cellAt κ.hom V ay) ≫
      CategoryTheory.inv ((p₂.app V).toFunctor.map α₂)
  let m₂ : (p₂.app V).toFunctor.obj k₂.snd ⟶ (p₁.app V).toFunctor.obj s₂ :=
    (p₂.app V).toFunctor.map β₂ ≫ cellAt κ.hom V by' ≫
      CategoryTheory.inv ((p₁.app V).toFunctor.map β₁)
  let P : τ₂.snd ⟶ τk.snd :=
    cellAt O₂.before.inv V k₂ ≫ CategoryTheory.inv m₁ ≫ cellAt O₁.before.hom V x
  have thin {a b : (schemeStack S).toSchPseudofunctor.obj V} (m n : a ⟶ b) : m = n :=
    Discrete.hom_eq (X := a.down) (Y := b.down)
  let n : τ₂ ⟶ τk := ⟨gm, P, thin _ _⟩
  have nat := cellAt_naturality actCell V n
  have mapid {P₀ Z₀ : StackInGroupoids.{0}} (f : St Z₀ ⟶ St Q) {a b : Z₀.toSchPseudofunctor.obj V}
      (m : a ⟶ b) (m' : b ⟶ a) (h : m ≫ m' = 𝟙 _) :
      (f.app V).toFunctor.map m ≫ (f.app V).toFunctor.map m' = 𝟙 _ :=
    ((f.app V).toFunctor.map_comp m m').symm.trans
      ((congrArg (f.app V).toFunctor.map h).trans ((f.app V).toFunctor.map_id a))
  have cell_id {A B : SchPseudofunctor.{0}} {a b : A ⟶ B} (e : a ≅ b) (w : A.obj V) :
      cellAt e.hom V w ≫ cellAt e.inv V w = 𝟙 _ :=
    congrArg (fun m => (m.as.app V).toNatTrans.app w) e.hom_inv_id
  have E := square_chase (A := Q.toSchPseudofunctor.obj V)
    ((f₁.app V).toFunctor.map k₁.iso.hom) ((f₂.app V).toFunctor.map k₂.iso.hom)
    ((f₁.app V).toFunctor.map ((q₁.app V).toFunctor.map α₁))
    ((f₂.app V).toFunctor.map ((q₂.app V).toFunctor.map α₂))
    ((f₁.app V).toFunctor.map ((q₁.app V).toFunctor.map β₁))
    ((f₂.app V).toFunctor.map ((q₂.app V).toFunctor.map β₂))
    ((f₁.app V).toFunctor.map (cellAt σ₁.hom V ay))
    ((f₂.app V).toFunctor.map (cellAt σ₂.hom V ay))
    ((f₁.app V).toFunctor.map (cellAt σ₁.hom V by'))
    ((f₂.app V).toFunctor.map (cellAt σ₂.hom V by'))
    ((f₁.app V).toFunctor.map ((g₁.app V).toFunctor.map ee))
    ((f₂.app V).toFunctor.map ((g₂.app V).toFunctor.map ee))
    (cellAt χ.hom V ((π.app V).toFunctor.obj ay)) (cellAt χ.hom V ((π.app V).toFunctor.obj by'))
    (cellAt sq₁.hom V ((u₁.app V).toFunctor.obj ay))
    (cellAt sq₁.hom V ((u₁.app V).toFunctor.obj by'))
    (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj ay))
    (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj by'))
    (cellAt sq₁.hom V s₁) (cellAt sq₁.hom V s₂) (cellAt sq₂.hom V k₂.fst)
    (cellAt sq₂.hom V k₂.snd)
    ((atlas.app V).toFunctor.map ((p₁.app V).toFunctor.map α₁))
    ((atlas.app V).toFunctor.map ((p₁.app V).toFunctor.map β₁))
    ((atlas.app V).toFunctor.map ((p₂.app V).toFunctor.map α₂))
    ((atlas.app V).toFunctor.map ((p₂.app V).toFunctor.map β₂))
    ((atlas.app V).toFunctor.map (cellAt κ.hom V ay))
    ((atlas.app V).toFunctor.map (cellAt κ.hom V by'))
    ((f₁.app V).toFunctor.map k₁.iso.inv) ((f₂.app V).toFunctor.map k₂.iso.inv)
    (cellAt sq₁.inv V s₂) (cellAt sq₂.inv V k₂.snd)
    (mapid (P₀ := P₁) f₁ _ _ k₁.iso.hom_inv_id) (mapid (P₀ := P₂) f₂ _ _ k₂.iso.hom_inv_id)
    (cell_id sq₁ _) (cell_id sq₂ _)
    (by
      have h := congrArg (fun m => (f₁.app V).toFunctor.map m) c₁
      erw [(f₁.app V).toFunctor.map_comp, (f₁.app V).toFunctor.map_comp,
        (f₁.app V).toFunctor.map_comp, (f₁.app V).toFunctor.map_comp] at h
      have iv : (f₁.app V).toFunctor.map (cellAt σ₁.inv V ay) =
          CategoryTheory.inv ((f₁.app V).toFunctor.map (cellAt σ₁.hom V ay)) :=
        IsIso.eq_inv_of_hom_inv_id (mapid (P₀ := P₁) f₁ _ _ (cell_id σ₁ ay))
      rw [iv] at h
      exact h)
    (by
      have h := congrArg (fun m => (f₂.app V).toFunctor.map m) c₂
      erw [(f₂.app V).toFunctor.map_comp, (f₂.app V).toFunctor.map_comp,
        (f₂.app V).toFunctor.map_comp, (f₂.app V).toFunctor.map_comp] at h
      have iv : (f₂.app V).toFunctor.map (cellAt σ₂.inv V ay) =
          CategoryTheory.inv ((f₂.app V).toFunctor.map (cellAt σ₂.hom V ay)) :=
        IsIso.eq_inv_of_hom_inv_id (mapid (P₀ := P₂) f₂ _ _ (cell_id σ₂ ay))
      rw [iv] at h
      exact h)
    (cellAt_naturality χ V ee)
    (cellAt_naturality sq₁ V α₁) (cellAt_naturality sq₁ V β₁)
    (cellAt_naturality sq₂ V α₂) (cellAt_naturality sq₂ V β₂)
    (by
      refine (hκ V ay).trans ?_
      have iv : (f₂.app V).toFunctor.map (cellAt σ₂.inv V ay) =
          CategoryTheory.inv ((f₂.app V).toFunctor.map (cellAt σ₂.hom V ay)) :=
        IsIso.eq_inv_of_hom_inv_id (mapid (P₀ := P₂) f₂ _ _ (cell_id σ₂ ay))
      rw [cellAt_inverse sq₂ V, cellAt_inverse χ V, iv])
    (by
      refine (hκ V by').trans ?_
      have iv : (f₂.app V).toFunctor.map (cellAt σ₂.inv V by') =
          CategoryTheory.inv ((f₂.app V).toFunctor.map (cellAt σ₂.hom V by')) :=
        IsIso.eq_inv_of_hom_inv_id (mapid (P₀ := P₂) f₂ _ _ (cell_id σ₂ by'))
      rw [cellAt_inverse sq₂ V, cellAt_inverse χ V, iv])
  have mapM {a b c d : X.X.toSchPseudofunctor.obj V} (m : a ⟶ b) (m' : c ⟶ b) (m'' : c ⟶ d)
      [IsIso m'] :
      (atlas.app V).toFunctor.map (m ≫ CategoryTheory.inv m' ≫ m'') =
        (atlas.app V).toFunctor.map m ≫
          CategoryTheory.inv ((atlas.app V).toFunctor.map m') ≫
          (atlas.app V).toFunctor.map m'' := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv]
  have M₂ : (atlas.app V).toFunctor.map m₂ =
      (atlas.app V).toFunctor.map ((p₂.app V).toFunctor.map β₂) ≫
        (atlas.app V).toFunctor.map (cellAt κ.hom V by') ≫
        CategoryTheory.inv ((atlas.app V).toFunctor.map ((p₁.app V).toFunctor.map β₁)) :=
    ((atlas.app V).toFunctor.map_comp _ _).trans (congrArg _
      (((atlas.app V).toFunctor.map_comp _ _).trans (congrArg _ ((atlas.app V).toFunctor.map_inv _))))
  have M₁ : (atlas.app V).toFunctor.map m₁ =
      (atlas.app V).toFunctor.map ((p₁.app V).toFunctor.map α₁) ≫
        CategoryTheory.inv ((atlas.app V).toFunctor.map (cellAt κ.hom V ay)) ≫
        CategoryTheory.inv ((atlas.app V).toFunctor.map ((p₂.app V).toFunctor.map α₂)) :=
    ((atlas.app V).toFunctor.map_comp _ _).trans (congrArg _
      (((atlas.app V).toFunctor.map_comp _ _).trans (congr_arg₂ (· ≫ ·)
        ((atlas.app V).toFunctor.map_inv _) ((atlas.app V).toFunctor.map_inv _))))
  have E' := E.trans (congr_arg₂ (fun a b => a ≫ _ ≫ b) M₂.symm M₁.symm)
  have hB : cellAt O₂.before.inv V k₂ = P ≫ cellAt O₁.before.inv V x ≫ m₁ := by
    have i₁ : cellAt O₁.before.hom V x ≫ cellAt O₁.before.inv V x = 𝟙 _ := cell_id O₁.before x
    simp only [P, Category.assoc]
    erw [reassoc_of% i₁, IsIso.inv_hom_id, Category.comp_id]
  have key := transport_chase (A := Q.toSchPseudofunctor.obj V)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((atlas.app V).toFunctor.map m₂) ((atlas.app V).toFunctor.map m₁)
    ((atlas.app V).toFunctor.map ((act.smul.app V).toFunctor.map n))
    ((atlas.app V).toFunctor.map P) (route₁ V k₁) (route₁ V x) ((route₂ V k₂).trans E') nat
    ((congrArg (fun m => (atlas.app V).toFunctor.map m) hB).trans
      (((atlas.app V).toFunctor.map_comp _ _).trans
        (congrArg _ ((atlas.app V).toFunctor.map_comp _ _))))
  let mX : (p₁.app V).toFunctor.obj s₂ ⟶ (p₁.app V).toFunctor.obj s₃ :=
    CategoryTheory.inv m₂ ≫ cellAt O₂.afterAction.hom V k₂ ≫
      (act.smul.app V).toFunctor.map n ≫ CategoryTheory.inv (cellAt O₁.afterAction.hom V x)
  let δ : (q₁.app V).toFunctor.obj s₂ ⟶ (q₁.app V).toFunctor.obj s₃ := k₁.iso.inv ≫ xi.hom
  have compat : (f₁.app V).toFunctor.map δ ≫ cellAt sq₁.hom V s₃ =
      cellAt sq₁.hom V s₂ ≫ (atlas.app V).toFunctor.map mX := by
    have h : (atlas.app V).toFunctor.map mX =
        CategoryTheory.inv ((atlas.app V).toFunctor.map m₂) ≫
          (atlas.app V).toFunctor.map (cellAt O₂.afterAction.hom V k₂) ≫
          (atlas.app V).toFunctor.map ((act.smul.app V).toFunctor.map n) ≫
          CategoryTheory.inv ((atlas.app V).toFunctor.map (cellAt O₁.afterAction.hom V x)) := by
      simp only [mX, Functor.map_comp, Functor.map_inv]
    have hxi : (f₁.app V).toFunctor.map δ =
        (f₁.app V).toFunctor.map k₁.iso.inv ≫ (f₁.app V).toFunctor.map xi.hom :=
      (f₁.app V).toFunctor.map_comp _ _
    rw [h, hxi]
    exact finish_chase _ _ _ _ _ _ _ _ (cell_id sq₁ s₂) (mapid (P₀ := P₁) f₁ _ _ xi.inv_hom_id)
      key (cell_id sq₁ s₃)
  obtain ⟨β, hβ₁, hβ₂⟩ := (isTwoCartesianWithCell_iff_points.1 cart).2.1 V s₂ s₃ δ mX compat
  exact ⟨⟨𝟙 s₁, β, by
    erw [(q₁.app V).toFunctor.map_id, Category.id_comp, hβ₁]
    exact (k₁.iso.hom_inv_id_assoc xi.hom).symm⟩⟩

/-- On a common cover of two stable pairs with one projection to the original
stack, the Čech transitions of the two torsors have the same group coordinate. -/
theorem goodPairCommonGroupCoordinate {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let I := EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension
    let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
    let u₀ := fun a : I => (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (StackOver.twoFibreProductSnd q a.classifying).left (schemeStackMap a.pair.torsorObject.π.left) :
        StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left))
    let t₀ := fun a : I => schemeStackMap a.pair.torsorObject.E.hom
    let cover := fun a : I => (a.principalProjection q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp atlas) ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas))
      (a c : I)
      (p₁ : StackInGroupoids.Hom (a.principalCover q).X M.X)
      (e₁ : (p₁ ≫ M.toBase : St (a.principalCover q).X ⟶ St (schemeStack S)) ≅ u₀ a ≫ t₀ a)
      (sq₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.principalCover q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        ((cover a).vcomp (a.toQuotient q).left) (p₁.vcomp atlas))
      (after₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct (cover a) (cover a)).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover a) (cover a)).vcomp p₁)
        ((a.cechActionTransition q M p₁ e₁).val.vcomp act.smul))
      (p₂ : StackInGroupoids.Hom (c.principalCover q).X M.X)
      (e₂ : (p₂ ≫ M.toBase : St (c.principalCover q).X ⟶ St (schemeStack S)) ≅ u₀ c ≫ t₀ c)
      (sq₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (c.principalCover q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        ((cover c).vcomp (c.toQuotient q).left) (p₂.vcomp atlas))
      (after₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct (cover c) (cover c)).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover c) (cover c)).vcomp p₂)
        ((c.cechActionTransition q M p₂ e₂).val.vcomp act.smul)),
      IsTwoCartesianWithCell (a.toQuotient q).left atlas (cover a) p₁ sq₁ →
      a.atlasRouteEquality X act p₁ e₁ sq₁ after₁ actAtlasCell →
      c.atlasRouteEquality X act p₂ e₂ sq₂ after₂ actAtlasCell →
      let f₁ := (a.toQuotient q).left
      let f₂ := (c.toQuotient q).left
      ∀ {Z W : StackInGroupoids.{0}} {g₁ : St Z ⟶ St (a.mixed q).X} {g₂ : St Z ⟶ St (c.mixed q).X}
        {π : StackInGroupoids.Hom W Z} {u₁ : St W ⟶ St (a.principalCover q).X}
        {u₂ : St W ⟶ St (c.principalCover q).X}
        (χ : (g₁ ≫ f₁ : St Z ⟶ St (stackActionQuotient T X.stack X.action).X) ≅ g₂ ≫ f₂)
        (σ₁ : (π ≫ g₁ : St W ⟶ St (a.mixed q).X) ≅ u₁ ≫ cover a)
        (σ₂ : (π ≫ g₂ : St W ⟶ St (c.mixed q).X) ≅ u₂ ≫ cover c)
        (κ : (u₂ ≫ p₂ : St W ⟶ St M.X) ≅ u₁ ≫ p₁),
      (∀ V x, (atlas.app V).toFunctor.map (cellAt κ.hom V x) =
      cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x)) →
      ∀ (l₁ : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack (cover a) (cover a)))
      (l₂ : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack (cover c) (cover c)))
      (a₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} (cover a) (cover a) ≅
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₁)
      (b₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover a) (cover a) ≅
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₁)
      (a₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} (cover c) (cover c) ≅
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₂)
      (b₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover c) (cover c) ≅
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₂),
      (∀ V y, ((cover a).app V).toFunctor.map (cellAt a₁.hom V y) ≫
          cellAt σ₁.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
          (g₁.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ₁.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
        cellAt (twoFibreProductComm.{0, 1} (cover a) (cover a)).hom V ((l₁.app V).toFunctor.obj y) ≫
          ((cover a).app V).toFunctor.map (cellAt b₁.hom V y)) →
      (∀ V y, ((cover c).app V).toFunctor.map (cellAt a₂.hom V y) ≫
          cellAt σ₂.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
          (g₂.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ₂.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
        cellAt (twoFibreProductComm.{0, 1} (cover c) (cover c)).hom V ((l₂.app V).toFunctor.obj y) ≫
          ((cover c).app V).toFunctor.map (cellAt b₂.hom V y)) →
      l₂.vcomp (c.cechGroupTransition q) = l₁.vcomp (a.cechGroupTransition q) := by
  intro S T M q I atlas u₀ t₀ cover act actAtlasCell a c p₁ e₁ sq₁ after₁ p₂ e₂ sq₂ after₂
    cart route₁ route₂ f₁ f₂ Z W g₁ g₂ π u₁ u₂ χ σ₁ σ₂ κ hκ l₁ l₂ a₁ b₁ a₂ b₂ c₁ c₂
  have R₁ := markedActionOverlap_route X a act p₁ e₁ sq₁ after₁ actAtlasCell route₁
  have R₂ := markedActionOverlap_route X c act p₂ e₂ sq₂ after₂ actAtlasCell route₂
  have F₁ := markedActionOverlap_fst a q M act p₁ e₁ after₁
  have F₂ := markedActionOverlap_fst c q M act p₂ e₂ after₂
  let O₁ := a.markedActionOverlap q M act p₁ e₁ after₁
  let O₂ := c.markedActionOverlap q M act p₂ e₂ after₂
  apply strongTrans_eq_of_pt (P := yoneda.obj T.X.left)
  intro V y
  let Qs := (stackActionQuotient T X.stack X.action).X
  have gQ : IsGroupoid (Qs.toSchPseudofunctor.obj (.mk (op V))) := Qs.isGroupoid V
  have gM : IsGroupoid (M.X.toSchPseudofunctor.obj (.mk (op V))) := M.X.isGroupoid V
  let U : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op V)
  let ay := ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app U).toFunctor.obj y
  let k₁ := (l₁.app U).toFunctor.obj y
  let k₂ := (l₂.app U).toFunctor.obj y
  let s₁ := k₁.fst
  let τ₂ := (O₂.transition.app U).toFunctor.obj k₂
  have val {x z : (schemeStack S).toSchPseudofunctor.obj U} (m : x ⟶ z) :
      x.down.as = z.down.as := Discrete.eq_of_hom (X := x.down) (Y := z.down) m
  have coord₂ : τ₂.fst = ((c.cechGroupTransition q).app U).toFunctor.obj k₂ :=
    congrArg (fun h => (h.app U).toFunctor.obj k₂) F₂
  let g := (((c.cechGroupTransition q).app U).toFunctor.obj k₂).down.as
  have hg : g ≫ T.X.hom = s₁.snd.down.as ≫ a.pair.torsorObject.E.hom := by
    have h₁ : τ₂.fst.down.as ≫ T.X.hom =
        ((M.toBase.app U).toFunctor.obj τ₂.snd).down.as := val τ₂.iso.hom
    have h₂ := val ((M.toBase.app U).toFunctor.map (cellAt O₂.before.hom U k₂))
    have h₃ := val ((M.toBase.app U).toFunctor.map
      ((p₂.app U).toFunctor.map (cellAt a₂.hom U y)))
    have h₄ := val ((M.toBase.app U).toFunctor.map (cellAt κ.hom U ay))
    have h₅ := val ((M.toBase.app U).toFunctor.map
      ((p₁.app U).toFunctor.map (cellAt a₁.hom U y)))
    have h₆ := val (cellAt e₁.hom U s₁)
    have h₀ : g = τ₂.fst.down.as := congrArg (fun z => z.down.as) coord₂.symm
    rw [h₀]
    exact h₁.trans (h₂.symm.trans (h₃.trans (h₄.trans (h₅.symm.trans h₆))))
  obtain ⟨x, hx, hxg⟩ := exists_translate a q U s₁ g hg
  obtain ⟨xf, s₃, xi⟩ := x
  change xf = s₁ at hx
  subst hx
  let x : (twoFibreProductStack (cover a) (cover a)).toSchPseudofunctor.obj U := ⟨s₁, s₃, xi⟩
  let τk := (O₁.transition.app U).toFunctor.obj x
  have coordk : τk.fst = ((a.cechGroupTransition q).app U).toFunctor.obj x :=
    congrArg (fun h => (h.app U).toFunctor.obj x) F₁
  have same : τ₂.fst = τk.fst := by
    rw [coord₂, coordk]
    exact ULift.down_injective (Discrete.ext hxg.symm)
  obtain ⟨θ⟩ := overlap_points_iso (act := act) (atlas := atlas) actAtlasCell sq₁ sq₂ χ σ₁ σ₂ κ hκ
    O₁ O₂ R₁ R₂ cart U ay _ (cellAt (twoFibreProductComm.{0, 1} π π).hom U y) k₁ k₂
    (cellAt a₁.hom U y) (cellAt b₁.hom U y) (cellAt a₂.hom U y) (cellAt b₂.hom U y)
    (c₁ U y) (c₂ U y) s₃ xi ⟨eqToHom same⟩
  have fin := ((a.cechGroupTransition q).app U).toFunctor.map θ
  have fin' : (((a.cechGroupTransition q).app U).toFunctor.obj k₁).down.as =
      (((a.cechGroupTransition q).app U).toFunctor.obj x).down.as :=
    Discrete.eq_of_hom fin
  exact (fin'.trans hxg).symm

end HodgeAtoms
