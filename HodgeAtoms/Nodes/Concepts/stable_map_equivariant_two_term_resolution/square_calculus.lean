module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_calculus

public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms.Stack
universe u

/-- Identifying `f^* g^* h^* M` with the pullback along `l = f ≫ g ≫ h` through `k = g ≫ h`
agrees with doing so through `m = f ≫ g`. -/
theorem pullbackComp_assoc_of_eq {A B C D : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    {k : B ⟶ D} {m : A ⟶ C} {l : A ⟶ D} (hk : g ≫ h = k) (hm : f ≫ g = m) (hl : f ≫ k = l)
    (hl' : m ≫ h = l) (M : D.Modules) :
    (Scheme.Modules.pullback f).map
        ((pullbackComp g h).hom.app M ≫ (pullbackCongr hk).hom.app M) ≫
        (pullbackComp f k).hom.app M ≫ (pullbackCongr hl).hom.app M =
      ((pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
        (pullbackCongr hm).hom.app ((Scheme.Modules.pullback h).obj M)) ≫
        (pullbackComp m h).hom.app M ≫ (pullbackCongr hl').hom.app M := by
  subst hk hm hl
  have h1 : ∀ {A D : Scheme.{u}} (f : A ⟶ D) (M : D.Modules),
      (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
    intro A D f M; simp [pullbackCongr]
  rw [h1, h1, h1, Category.comp_id, Category.comp_id, Category.comp_id,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]
  simp [pullbackCongr]

/-- The comparison of pullbacks along one map with itself is the identity. -/
theorem pullbackCongr_rfl_inv_app {A D : Scheme.{u}} (f : A ⟶ D) (M : D.Modules) :
    (pullbackCongr (rfl : f = f)).inv.app M = 𝟙 _ := by
  simp [pullbackCongr]

/-- A cancellation of isomorphisms around three commuting triangles. -/
theorem squareCoherence_aux {C : Type*} [Category C] {J L K E A G U V : C}
    (j : J ≅ L) (g : K ≅ L) (e : E ≅ K) (ca : A ≅ J) (b : A ⟶ G) (v : G ≅ L) (u : U ≅ G)
    (c : U ≅ V) (d : V ≅ L) (cr : E ≅ V) (h₁ : u.hom ≫ v.hom = c.hom ≫ d.hom)
    (h₂ : e.hom ≫ g.hom = cr.hom ≫ d.hom) (h₃ : b ≫ v.hom = ca.hom ≫ j.hom) :
    j.hom ≫ g.inv ≫ e.inv = ca.inv ≫ b ≫ u.inv ≫ c.hom ≫ cr.inv := by
  have k₁ : u.inv ≫ c.hom = v.hom ≫ d.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have k₂ : g.inv ≫ e.inv = d.inv ≫ cr.inv := by
    rw [← Iso.trans_inv, ← Iso.trans_inv]
    exact congrArg Iso.inv (Iso.ext (α := e ≪≫ g) (β := cr ≪≫ d) h₂)
  rw [k₂, reassoc_of% k₁, reassoc_of% h₃, Iso.inv_hom_id_assoc]

/-- Restriction to sections of maps between pullbacks composes along squares placed side by
side. -/
theorem squarePullback_comp {R S T Z Y X : Scheme.{u}} {r : R ⟶ Z} {s : S ⟶ Y} {t : T ⟶ X}
    {a₁ : R ⟶ S} {a₂ : S ⟶ T} {h₁ : Z ⟶ Y} {h₂ : Y ⟶ X} {k : Z ⟶ X} (hk : k = h₁ ≫ h₂)
    (w₁ : CommSq a₁ r s h₁) (w₂ : CommSq a₂ s t h₂) (w : CommSq (a₁ ≫ a₂) r t k)
    {M : X.Modules} {N : Y.Modules} {O : Z.Modules}
    (P : (Scheme.Modules.pullback h₂).obj M ⟶ N) (Q : (Scheme.Modules.pullback h₁).obj N ⟶ O) :
    (pullbackCompIsoOfCommSq w).hom.app M ≫ (Scheme.Modules.pullback r).map
        ((pullbackCongr hk).hom.app M ≫ (pullbackComp h₁ h₂).inv.app M ≫
          (Scheme.Modules.pullback h₁).map P ≫ Q) =
      (pullbackComp a₁ a₂).inv.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullback a₁).map ((pullbackCompIsoOfCommSq w₂).hom.app M ≫
          (Scheme.Modules.pullback s).map P) ≫
          (pullbackCompIsoOfCommSq w₁).hom.app N ≫ (Scheme.Modules.pullback r).map Q := by
  have n₁ : (Scheme.Modules.pullback a₁).map ((Scheme.Modules.pullback s).map P) ≫
      (pullbackCompIsoOfCommSq w₁).hom.app N =
      (pullbackCompIsoOfCommSq w₁).hom.app ((Scheme.Modules.pullback h₂).obj M) ≫
        (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback h₁).map P) :=
    (pullbackCompIsoOfCommSq w₁).hom.naturality P
  have key : (pullbackCompIsoOfCommSq w).hom.app M ≫ (Scheme.Modules.pullback r).map
        ((pullbackCongr hk).hom.app M ≫ (pullbackComp h₁ h₂).inv.app M) =
      (pullbackComp a₁ a₂).inv.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullback a₁).map ((pullbackCompIsoOfCommSq w₂).hom.app M) ≫
          (pullbackCompIsoOfCommSq w₁).hom.app ((Scheme.Modules.pullback h₂).obj M) := by
    have l₁ : (r ≫ h₁) ≫ h₂ = r ≫ k := by rw [hk, Category.assoc]
    have l₂ : a₁ ≫ s ≫ h₂ = r ≫ k := by rw [← w.w, Category.assoc, w₂.w]
    have A₁ := pullbackComp_assoc_of_eq rfl w₁.w l₂ l₁ M
    have A₂ := pullbackComp_assoc_of_eq hk.symm rfl rfl l₁ M
    have A₃ := pullbackComp_assoc_of_eq w₂.w rfl l₂ w.w M
    have c : (pullbackCongr hk.symm).inv.app M = (pullbackCongr hk).hom.app M := by
      subst hk; simp [pullbackCongr]
    have z := squareCoherence_aux
      ((pullbackComp (a₁ ≫ a₂) t).app M ≪≫ (pullbackCongr w.w).app M)
      ((pullbackComp r k).app M ≪≫ (pullbackCongr rfl).app M)
      ((Scheme.Modules.pullback r).mapIso
        ((pullbackComp h₁ h₂).app M ≪≫ (pullbackCongr hk.symm).app M))
      ((pullbackComp a₁ a₂).app ((Scheme.Modules.pullback t).obj M) ≪≫
        (pullbackCongr rfl).app ((Scheme.Modules.pullback t).obj M))
      ((Scheme.Modules.pullback a₁).map
        ((pullbackComp a₂ t).hom.app M ≫ (pullbackCongr w₂.w).hom.app M))
      ((pullbackComp a₁ (s ≫ h₂)).app M ≪≫ (pullbackCongr l₂).app M)
      ((Scheme.Modules.pullback a₁).mapIso
        ((pullbackComp s h₂).app M ≪≫ (pullbackCongr rfl).app M))
      ((pullbackComp a₁ s).app ((Scheme.Modules.pullback h₂).obj M) ≪≫
        (pullbackCongr w₁.w).app ((Scheme.Modules.pullback h₂).obj M))
      ((pullbackComp (r ≫ h₁) h₂).app M ≪≫ (pullbackCongr l₁).app M)
      ((pullbackComp r h₁).app ((Scheme.Modules.pullback h₂).obj M) ≪≫
        (pullbackCongr rfl).app ((Scheme.Modules.pullback h₂).obj M))
      A₁ A₂ A₃
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_inv,
      pullbackCongr_rfl_inv_app, c, Category.id_comp, Category.assoc,
      Functor.map_comp] at z
    simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
    exact z
  calc _ = ((pullbackCompIsoOfCommSq w).hom.app M ≫ (Scheme.Modules.pullback r).map
        ((pullbackCongr hk).hom.app M ≫ (pullbackComp h₁ h₂).inv.app M)) ≫
          (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback h₁).map P) ≫
          (Scheme.Modules.pullback r).map Q := by
        simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [key, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
          reassoc_of% n₁]

/-- Restriction to a section along identity maps is the identity comparison. -/
theorem squarePullback_id {S Y : Scheme.{u}} {s : S ⟶ Y} {k : Y ⟶ Y} (hk : k = 𝟙 Y)
    (w : CommSq (𝟙 S) s s k) (M : Y.Modules) :
    (pullbackCompIsoOfCommSq w).hom.app M ≫ (Scheme.Modules.pullback s).map
        ((pullbackCongr hk).hom.app M ≫ (pullbackId Y).hom.app M) =
      (pullbackId S).hom.app ((Scheme.Modules.pullback s).obj M) := by
  subst hk
  have h1 : (pullbackCongr (rfl : 𝟙 Y = 𝟙 Y)).hom.app M = 𝟙 _ := by simp [pullbackCongr]
  have e : (pullbackComp (𝟙 S) s).hom.app M ≫ (pullbackCongr (Category.id_comp s)).hom.app M =
      (pullbackId S).hom.app ((Scheme.Modules.pullback s).obj M) := by
    apply (cancel_epi ((pullbackComp (𝟙 S) s).inv.app M)).1
    simpa only [Iso.inv_hom_id_app_assoc, pullbackCongr, eqToIso.hom, eqToHom_app]
      using (pseudofunctor_right_unitality_app s M).symm
  rw [h1, Category.id_comp, ← pullbackComp_id_hom, pullbackCompIsoOfCommSq_hom_app, ← e]
  simp [pullbackCongr]

/-- Base change of direct images composes along squares placed side by side, for any name of the
composite of the upper maps. -/
theorem directImageSquare_comp {X X' X'' S S' S'' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {f'' : X'' ⟶ S''} {a₁ : S'' ⟶ S'} {a₂ : S' ⟶ S} {h₁ : X'' ⟶ X'} {h₂ : X' ⟶ X} {k : X'' ⟶ X}
    (hk : k = h₁ ≫ h₂) (w₁ : CommSq h₁ f'' f' a₁) (w₂ : CommSq h₂ f' f a₂)
    (w : CommSq k f'' f (a₁ ≫ a₂)) {M : X.Modules} {N : X'.Modules} {O : X''.Modules}
    (P : (Scheme.Modules.pullback h₂).obj M ⟶ N) (Q : (Scheme.Modules.pullback h₁).obj N ⟶ O) :
    (pushforwardBaseChange w).app M ≫ (pushforward f'').map
        ((pullbackCongr hk).hom.app M ≫ (pullbackComp h₁ h₂).inv.app M ≫
          (Scheme.Modules.pullback h₁).map P ≫ Q) =
      (pullbackComp a₁ a₂).inv.app ((pushforward f).obj M) ≫
        (Scheme.Modules.pullback a₁).map ((pushforwardBaseChange w₂).app M ≫
          (pushforward f').map P) ≫
          (pushforwardBaseChange w₁).app N ≫ (pushforward f'').map Q := by
  subst hk
  have h1 : (pullbackCongr (rfl : h₁ ≫ h₂ = h₁ ≫ h₂)).hom.app M = 𝟙 _ := by simp [pullbackCongr]
  rw [h1, Category.id_comp]
  exact directImageBaseChange_comp w₂ w₁ w M N O P Q

/-- Base change of direct images along identity maps is the identity comparison, for any name of
the upper identity. -/
theorem directImageSquare_id {X S : Scheme.{u}} {f : X ⟶ S} {k : X ⟶ X} (hk : k = 𝟙 X)
    (w : CommSq k f f (𝟙 S)) (M : X.Modules) :
    (pushforwardBaseChange w).app M ≫ (pushforward f).map
        ((pullbackCongr hk).hom.app M ≫ (pullbackId X).hom.app M) =
      (pullbackId S).hom.app ((pushforward f).obj M) := by
  subst hk
  have h1 : (pullbackCongr (rfl : 𝟙 X = 𝟙 X)).hom.app M = 𝟙 _ := by simp [pullbackCongr]
  rw [h1, Category.id_comp]
  exact directImageBaseChange_id w M

end HodgeAtoms.Stack
