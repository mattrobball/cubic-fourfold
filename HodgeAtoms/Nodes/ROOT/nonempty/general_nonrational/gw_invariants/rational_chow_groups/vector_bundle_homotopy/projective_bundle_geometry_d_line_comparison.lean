module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At a test point the comparison of the two pulled-back targets is a cast. -/
theorem pullbackHom_eqToHom {W Y : StackInGroupoids.{u}} {m₁ m₂ : W ⟶ Y} (h : m₁ = m₂)
    (F : StackFiniteLocallyFreeModule Y) (y : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom
        (M₀ := stackFiniteLocallyFree_pullback m₁ F) (M₁ := stackFiniteLocallyFree_pullback m₂ F)
        (eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h)) y =
      eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).pullback y) h) := by
  subst h
  exact stackFiniteLocallyFree_pullbackHom_id _ y

/-- The comparison isomorphism of a module at two equal arrows cancels. -/
theorem pullbackIso_hom_inv_congr {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    {a b : Y.toSchPseudofunctor.CoGrothendieck} {q₁ q₂ : a ⟶ b} (h : q₁ = q₂)
    (s₁ : Γ((Scheme.Modules.pullback q₁.base).obj (F.pullback b).obj, ⊤))
    (s₂ : Γ((Scheme.Modules.pullback q₂.base).obj (F.pullback b).obj, ⊤)) (hs : HEq s₁ s₂) :
    (F.pullbackIso b).hom.app (op (Over.mk q₁)) ((F.pullbackIso b).inv.app (op (Over.mk q₂)) s₂) =
      s₁ := by
  subst h
  cases hs
  exact congrArg (fun a => a.app (op (Over.mk q₁)) s₁) (F.pullbackIso b).inv_hom_id

/-- The two ways of mapping an arrow along a composite of stack morphisms agree. -/
theorem coGrothendieck_map_map_eq {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    {a b : W.toSchPseudofunctor.CoGrothendieck} (q : a ⟶ b) :
    (Pseudofunctor.CoGrothendieck.map (g ≫ p)).map q =
      (Pseudofunctor.CoGrothendieck.map p).map ((Pseudofunctor.CoGrothendieck.map g).map q) := by
  have h := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq g p).symm q
  change (Pseudofunctor.CoGrothendieck.map p).map ((Pseudofunctor.CoGrothendieck.map g).map q) =
    eqToHom rfl ≫ (Pseudofunctor.CoGrothendieck.map (g ≫ p)).map q ≫ eqToHom rfl at h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- At a test point the composition comparison is the identity. -/
theorem pullbackHom_compIso_hom {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (F : StackFiniteLocallyFreeModule Y) (y : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom
        (M₀ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F))
        (M₁ := stackFiniteLocallyFree_pullback (g ≫ p) F)
        (stackFiniteLocallyFree_pullbackCompIso g p F).hom y =
      𝟙 ((stackFiniteLocallyFree_pullback (g ≫ p) F).pullback y) := by
  let M₀ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F)
  let M₁ := stackFiniteLocallyFree_pullback (g ≫ p) F
  let c := (stackFiniteLocallyFree_pullbackCompIso g p F).hom
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor y.base)
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  ext s
  let q := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom
  have h1 : ((Scheme.bigPresheafFunctor y.base).map
      (stackFiniteLocallyFree_pullbackHom (M₀ := M₀) (M₁ := M₁) c y).hom).app T s =
      ((Scheme.Modules.pullback q.base).map
        (stackFiniteLocallyFree_pullbackHom (M₀ := M₀) (M₁ := M₁) c y).hom).app ⊤ s :=
    Scheme.bigPresheafFunctor_map_app_apply _ T.unop s
  have h2 := stackFiniteLocallyFree_pullbackHom_arrowApp (M₀ := M₀) (M₁ := M₁) c q s
  have h3 := congrArg (fun a => (M₁.pullbackIso y).hom.app (op (Over.mk q))
      (a.hom ((M₀.pullbackIso y).inv.app (op (Over.mk q)) s)))
    (stackFiniteLocallyFree_pullbackCompIso_hom_app g p F
      (op (Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber T.unop.hom)))
  have h4 := pullbackIso_hom_inv_congr F (coGrothendieck_map_map_eq g p q) s s HEq.rfl
  have h5 : ((Scheme.bigPresheafFunctor y.base).map (𝟙 (M₁.pullback y).obj)).app T s = s :=
    congrArg (fun a => a.app T s) ((Scheme.bigPresheafFunctor y.base).map_id (M₁.pullback y).obj)
  exact (h1.trans (h2.trans (h3.trans h4))).trans h5.symm

/-- At a test point the inverse composition comparison is the identity. -/
theorem pullbackHom_compIso_inv {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (F : StackFiniteLocallyFreeModule Y) (y : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom
        (M₀ := stackFiniteLocallyFree_pullback (g ≫ p) F)
        (M₁ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F))
        (stackFiniteLocallyFree_pullbackCompIso g p F).inv y =
      𝟙 ((stackFiniteLocallyFree_pullback (g ≫ p) F).pullback y) := by
  let M₀ := stackFiniteLocallyFree_pullback (g ≫ p) F
  let M₁ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F)
  let c := stackFiniteLocallyFree_pullbackCompIso g p F
  have h1 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₀) (M₁ := M₁) (M₂ := M₀) c.inv c.hom y
  have h2 : stackFiniteLocallyFree_pullbackHom (M₀ := M₀) (M₁ := M₀) (c.inv ≫ c.hom) y =
      𝟙 (M₀.pullback y) :=
    (congrArg (fun a => stackFiniteLocallyFree_pullbackHom (M₀ := M₀) (M₁ := M₀) a y)
      c.inv_hom_id).trans (stackFiniteLocallyFree_pullbackHom_id M₀ y)
  have h3 := congrArg (stackFiniteLocallyFree_pullbackHom (M₀ := M₀) (M₁ := M₁) c.inv y ≫ ·)
    (pullbackHom_compIso_hom g p F y)
  exact (Category.comp_id _).symm.trans (h3.symm.trans (h1.symm.trans h2))

/-- The pointwise map of the left side of a tautological comparison. -/
theorem pullbackHom_comparison {W Z Y Q : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Q) (v : Q ⟶ Y) (h : g ≫ p = q ≫ v) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (y : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom
        (M₀ := stackFiniteLocallyFree_pullback g M)
        (M₁ := stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback v F))
        (stackFiniteLocallyFree_pullbackMap g inc ≫
          (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
          eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h) ≫
          (stackFiniteLocallyFree_pullbackCompIso q v F).inv) y =
      stackFiniteLocallyFree_pullbackHom inc ((Pseudofunctor.CoGrothendieck.map g).obj y) ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).pullback y) h) := by
  let M₀ := stackFiniteLocallyFree_pullback g M
  let M₁ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F)
  let M₂ := stackFiniteLocallyFree_pullback (g ≫ p) F
  let M₃ := stackFiniteLocallyFree_pullback (q ≫ v) F
  let M₄ := stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback v F)
  let c : M₂.carrier ⟶ M₃.carrier :=
    eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h)
  let i₁ := (stackFiniteLocallyFree_pullbackCompIso g p F).hom
  let i₂ := (stackFiniteLocallyFree_pullbackCompIso q v F).inv
  have h1 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₀) (M₁ := M₁) (M₂ := M₄)
    (stackFiniteLocallyFree_pullbackMap g inc) (i₁ ≫ c ≫ i₂) y
  have h2 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₁) (M₁ := M₂) (M₂ := M₄) i₁ (c ≫ i₂) y
  have h3 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₂) (M₁ := M₃) (M₂ := M₄) c i₂ y
  have h4 := h3.trans ((congrArg₂ (· ≫ ·) (pullbackHom_eqToHom h F y)
    (pullbackHom_compIso_inv q v F y)).trans (Category.comp_id _))
  have h5 := h2.trans ((congrArg₂ (· ≫ ·) (pullbackHom_compIso_hom g p F y) h4).trans
    (Category.id_comp _))
  exact h1.trans (congrArg₂ (· ≫ ·) (stackFiniteLocallyFree_pullbackHom_pullbackMap g inc y) h5)

/-- Same comparison when both maps lie over the same stack. -/
theorem pullbackHom_comparison_same {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Y) (h : g ≫ p = q) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (y : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom
        (M₀ := stackFiniteLocallyFree_pullback g M) (M₁ := stackFiniteLocallyFree_pullback q F)
        (stackFiniteLocallyFree_pullbackMap g inc ≫
          (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
          eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h)) y =
      stackFiniteLocallyFree_pullbackHom inc ((Pseudofunctor.CoGrothendieck.map g).obj y) ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).pullback y) h) := by
  let M₀ := stackFiniteLocallyFree_pullback g M
  let M₁ := stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_pullback p F)
  let M₂ := stackFiniteLocallyFree_pullback (g ≫ p) F
  let M₃ := stackFiniteLocallyFree_pullback q F
  let c : M₂.carrier ⟶ M₃.carrier :=
    eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h)
  let i₁ := (stackFiniteLocallyFree_pullbackCompIso g p F).hom
  have h1 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₀) (M₁ := M₁) (M₂ := M₃)
    (stackFiniteLocallyFree_pullbackMap g inc) (i₁ ≫ c) y
  have h2 := stackFiniteLocallyFree_pullbackHom_comp (M₀ := M₁) (M₁ := M₂) (M₂ := M₃) i₁ c y
  have h5 := h2.trans ((congrArg₂ (· ≫ ·) (pullbackHom_compIso_hom g p F y)
    (pullbackHom_eqToHom h F y)).trans (Category.id_comp _))
  exact h1.trans (congrArg₂ (· ≫ ·) (stackFiniteLocallyFree_pullbackHom_pullbackMap g inc y) h5)

end HodgeAtoms.Stack
