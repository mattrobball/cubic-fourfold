module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleMul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.fibre.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall

/-- Abstract specialization of a generic associativity chase to two `PointedContractingA1Action`s
without unfolding the underlying stacks. -/
private lemma specialize_assoc_law {X : Scheme.{0}}
    (Z' Z : StackInGroupoids.{0})
    (q' : Z'.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q' Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F' : ∀ T : Over X, Q'.obj ⟨op T⟩ ⥤ Z'.toSchPseudofunctor.obj ⟨op T.left⟩)
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P' : ∀ (T : Over X), Γ(T.left, ⊤) → Q'.obj ⟨op T⟩ ⥤ Q'.obj ⟨op T⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (μ' : ∀ (T : Over X) (r t : Γ(T.left, ⊤)), P' T (r * t) ≅ P' T t ⋙ P' T r)
    (μ : ∀ (T : Over X) (r t : Γ(T.left, ⊤)), P T (r * t) ≅ P T t ⋙ P T r)
    (G : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (B' : PointedContractingA1Action (schemeStack X) Z' q' (schemeStackMap (𝟙 X)))
    (B : PointedContractingA1Action (schemeStack X) Z q (schemeStackMap (𝟙 X)))
    (κ' : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F' T ⋙ B'.m T.left r ≅ P' T r ⋙ F' T)
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F T ⋙ B.m T.left r ≅ P T r ⋙ F T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      B'.m T r ⋙ (G.app ⟨op T⟩).toFunctor ≅ (G.app ⟨op T⟩).toFunctor ⋙ B.m T r)
    (Coh : ∀ (A : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
          Z'.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z'.toSchPseudofunctor.obj ⟨op T⟩)
        (M : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
          Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T⟩)
        (_ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F' T ⋙ A T.left r ≅ P' T r ⋙ F' T)
        (_ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F T ⋙ M T.left r ≅ P T r ⋙ F T)
        (_ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
          A T r ⋙ (G.app ⟨op T⟩).toFunctor ≅ (G.app ⟨op T⟩).toFunctor ⋙ M T r), Prop)
    (hcoh : Coh B'.m B.m κ' κ θ)
    (cmp' : ∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : Q'.obj ⟨op W⟩),
      (B'.assocIso W.left r t).hom.app ((F' W).obj x) ≫
        (B'.m W.left r).map ((κ' W t).hom.app x) ≫
        (κ' W r).hom.app ((P' W t).obj x) =
      (κ' W (r * t)).hom.app x ≫ (F' W).map ((μ' W r t).hom.app x))
    (cmp : ∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : Q.obj ⟨op W⟩),
      (B.assocIso W.left r t).hom.app ((F W).obj x) ≫
        (B.m W.left r).map ((κ W t).hom.app x) ≫
        (κ W r).hom.app ((P W t).obj x) =
      (κ W (r * t)).hom.app x ≫ (F W).map ((μ W r t).hom.app x))
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (z : Z'.toSchPseudofunctor.obj ⟨op T⟩)
    (hgen :
      ∀ (A : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
          Z'.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z'.toSchPseudofunctor.obj ⟨op T⟩)
        (M : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
          Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T⟩)
        (α : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)), A T (r * t) ≅ A T t ⋙ A T r)
        (β : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)), M T (r * t) ≅ M T t ⋙ M T r)
        (κ'₀ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F' T ⋙ A T.left r ≅ P' T r ⋙ F' T)
        (κ₀ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F T ⋙ M T.left r ≅ P T r ⋙ F T)
        (θ₀ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
          A T r ⋙ (G.app ⟨op T⟩).toFunctor ≅ (G.app ⟨op T⟩).toFunctor ⋙ M T r),
        Coh A M κ'₀ κ₀ θ₀ →
        (∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : Q'.obj ⟨op W⟩),
          (α W.left r t).hom.app ((F' W).obj x) ≫
            (A W.left r).map ((κ'₀ W t).hom.app x) ≫
            (κ'₀ W r).hom.app ((P' W t).obj x) =
          (κ'₀ W (r * t)).hom.app x ≫ (F' W).map ((μ' W r t).hom.app x)) →
        (∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : Q.obj ⟨op W⟩),
          (β W.left r t).hom.app ((F W).obj x) ≫
            (M W.left r).map ((κ₀ W t).hom.app x) ≫
            (κ₀ W r).hom.app ((P W t).obj x) =
          (κ₀ W (r * t)).hom.app x ≫ (F W).map ((μ W r t).hom.app x)) →
        (θ₀ T (r * t)).hom.app z ≫
            (β T r t).hom.app ((G.app ⟨op T⟩).toFunctor.obj z) =
          (G.app ⟨op T⟩).toFunctor.map ((α T r t).hom.app z) ≫
            (θ₀ T r).hom.app ((A T t).obj z) ≫
            (M T r).map ((θ₀ T t).hom.app z)) :
    (θ T (r * t)).hom.app z ≫
        (B.assocIso T r t).hom.app ((G.app ⟨op T⟩).toFunctor.obj z) =
      (G.app ⟨op T⟩).toFunctor.map ((B'.assocIso T r t).hom.app z) ≫
        (θ T r).hom.app ((B'.m T t).obj z) ≫
        (B.m T r).map ((θ T t).hom.app z) :=
  hgen B'.m B.m B'.assocIso B.assocIso κ' κ θ hcoh cmp' cmp

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

/-- Objectwise action of `D.G_phi` on an included fibre object. -/
lemma G_phi_obj_fibFunctor {T : Scheme.{0}} (g : T ⟶ X)
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_phi.app ⟨op T⟩).toFunctor.obj ((S'.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk g)).obj ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x) := by
  rfl

/-- The action comparison at an included fibre object is the pointwise comparison. -/
private lemma G_eqActMod_compare_law {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_eqActMod T r).hom.app ((S'.fibFunctor (Over.mk g)).obj x) ≫
      (S.compareM (Over.mk g) r).hom.app ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.compareM (Over.mk g) r).hom.app x) ≫
      (S.fibFunctor (Over.mk g)).map ((D.F_scaleCommIso (Over.mk g) r).hom.app x) := by
  have cancel {C : Type 1} [Category.{0} C] {a b c d : C}
      (i : a ⟶ b) (j : b ⟶ c) (k : d ≅ c) :
      (i ≫ j ≫ k.inv) ≫ k.hom = i ≫ j := by simp
  rw [D.G_eqActMod_hom_app]
  let W := Over.mk g
  have e := cancel
    ((D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.compareM W r).hom.app x))
    ((S.fibFunctor W).map ((D.F_scaleCommIso W r).hom.app x))
    ((S.compareM W r).app ((D.F.app ⟨op W⟩).toFunctor.obj x))
  exact e

/-- Public statement of `G_eqActMod_compare_law` with explicit `eqToHom` transports. -/
lemma G_eqActMod_compare_law_eq {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_eqActMod T r).hom.app ((S'.fibFunctor (Over.mk g)).obj x) ≫
      eqToHom (congrArg (S.quotientAction.m T r).obj (D.G_phi_obj_fibFunctor g x)) ≫
      (S.compareM (Over.mk g) r).hom.app ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.compareM (Over.mk g) r).hom.app x) ≫
      eqToHom (D.G_phi_obj_fibFunctor g ((S'.scaleQ (Over.mk g) r).obj x)) ≫
      (S.fibFunctor (Over.mk g)).map ((D.F_scaleCommIso (Over.mk g) r).hom.app x) := by
  have helper {C : Type 1} [Category.{0} C] {a b c d : C}
      {u₁ : a ⟶ b} {u₂ : b ⟶ c} {v₁ : a ⟶ d} {v₂ : d ⟶ c}
      (h : u₁ ≫ u₂ = v₁ ≫ v₂) :
      u₁ ≫ eqToHom rfl ≫ u₂ = v₁ ≫ eqToHom rfl ≫ v₂ := by
    simpa using h
  exact helper (D.G_eqActMod_compare_law g r x)

set_option cleanup.letToHave false in
/-- The generic associativity chase for an action comparison. -/
private lemma G_eqActMod_assoc_general_law
    (A : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
      S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩ ⥤ S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩)
    (B : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
      S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T⟩)
    (α : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)),
      A T (r * t) ≅ A T t ⋙ A T r)
    (β : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)),
      B T (r * t) ≅ B T t ⋙ B T r)
    (κ' : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      S'.fibFunctor T ⋙ A T.left r ≅ S'.scaleQ T r ⋙ S'.fibFunctor T)
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      S.fibFunctor T ⋙ B T.left r ≅ S.scaleQ T r ⋙ S.fibFunctor T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      A T r ⋙ (D.G_phi.app ⟨op T⟩).toFunctor ≅
        (D.G_phi.app ⟨op T⟩).toFunctor ⋙ B T r)
    (coh : ∀ {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩),
    (θ T r).hom.app ((S'.fibFunctor (Over.mk g)).obj x) ≫
      (κ (Over.mk g) r).hom.app ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((κ' (Over.mk g) r).hom.app x) ≫
      (S.fibFunctor (Over.mk g)).map ((D.F_scaleCommIso (Over.mk g) r).hom.app x))
    (cmp' : ∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : S'.Q.obj ⟨op W⟩),
      (α W.left r t).hom.app ((S'.fibFunctor W).obj x) ≫
        (A W.left r).map ((κ' W t).hom.app x) ≫
        (κ' W r).hom.app ((S'.scaleQ W t).obj x) =
      (κ' W (r * t)).hom.app x ≫
        (S'.fibFunctor W).map ((S'.scaleQMulIso W r t).hom.app x))
    (cmp : ∀ (W : Over X) (r t : Γ(W.left, ⊤)) (x : S.Q.obj ⟨op W⟩),
      (β W.left r t).hom.app ((S.fibFunctor W).obj x) ≫
        (B W.left r).map ((κ W t).hom.app x) ≫
        (κ W r).hom.app ((S.scaleQ W t).obj x) =
      (κ W (r * t)).hom.app x ≫
        (S.fibFunctor W).map ((S.scaleQMulIso W r t).hom.app x))
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (z : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (θ T (r * t)).hom.app z ≫
        (β T r t).hom.app ((D.G_phi.app ⟨op T⟩).toFunctor.obj z) =
      (D.G_phi.app ⟨op T⟩).toFunctor.map ((α T r t).hom.app z) ≫
        (θ T r).hom.app ((A T t).obj z) ≫
        (B T r).map ((θ T t).hom.app z) := by
  have paste {C : Type 1} [Category.{0} C] {A B₀ C₀ D₀ E F G H I J K L N : C}
      {d : A ⟶ B₀} {a : B₀ ⟶ C₀} {a' : A ⟶ D₀} {e : D₀ ⟶ E} {b : E ⟶ C₀}
      {i : A ⟶ I} {v : I ⟶ J} {k : B₀ ⟶ J} {w : J ⟶ G}
      {t' : E ⟶ H} {b₀ : H ⟶ F} {p : D₀ ⟶ K} {q : K ⟶ N} {z : I ⟶ N}
      {e' : K ⟶ H} {j : H ⟶ L} {v' : N ⟶ L} {w' : L ⟶ G}
      (kt : C₀ ≅ F) (kr : F ≅ G)
      (h₁ : d ≫ k = i ≫ v) (h₂ : a ≫ kt.hom ≫ kr.hom = k ≫ w)
      (h₃ : b ≫ kt.hom = t' ≫ b₀) (h₄ : a' ≫ p ≫ q = i ≫ z)
      (h₅ : p ≫ e' = e ≫ t') (h₆ : e' ≫ j = q ≫ v')
      (h₇ : b₀ ≫ kr.hom = j ≫ w') (h₈ : v ≫ w = z ≫ v' ≫ w') :
      d ≫ a = a' ≫ e ≫ b := by
    apply (cancel_mono kt.hom).mp
    apply (cancel_mono kr.hom).mp
    simp only [Category.assoc]
    rw [h₂, ← Category.assoc d, h₁, Category.assoc, h₈, ← Category.assoc b, h₃,
      Category.assoc t', h₇, ← Category.assoc e, ← h₅, Category.assoc p,
      ← Category.assoc e', h₆, Category.assoc q, ← Category.assoc p,
      ← Category.assoc a', h₄, Category.assoc]
  obtain ⟨g, x, rfl⟩ := S'.fiber_exists_eq z
  let W := Over.mk g
  let y := (D.F.app ⟨op W⟩).toFunctor.obj x
  let G := (D.G_phi.app ⟨op T⟩).toFunctor
  let R := B T r
  have square {C E : Type 1} [Category.{0} C] [Category.{0} E] (P : C ⥤ E)
      {a b c d : C} {u : a ⟶ b} {v : b ⟶ d} {w : a ⟶ c} {k : c ⟶ d}
      (h : u ≫ v = w ≫ k) : P.map u ≫ P.map v = P.map w ≫ P.map k :=
    (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))
  have pentagon {C E : Type 1} [Category.{0} C] [Category.{0} E] (P : C ⥤ E)
      {a b c d e : C} {u : a ⟶ b} {v : b ⟶ c} {l : c ⟶ d} {w : a ⟶ e} {k : e ⟶ d}
      (h : u ≫ v ≫ l = w ≫ k) : P.map u ≫ P.map v ≫ P.map l = P.map w ≫ P.map k := by
    rw [← P.map_comp, ← P.map_comp, ← P.map_comp, h]
  have h₃ := square R (coh g t x)
  have h₄ := pentagon G (cmp' W r t x)
  have h₅ := (θ T r).hom.naturality ((κ' W t).hom.app x)
  have h₇ := (κ W r).hom.naturality ((D.F_scaleCommIso W t).hom.app x)
  have h₈ := congrArg (S.fibFunctor W).map (D.F_scaleCommIso_mul W r t x)
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp] at h₅ h₇ h₈
  have hmap := (D.G_phi_map_fibFunctor g ((S'.scaleQMulIso W r t).hom.app x)).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  have h₄' := h₄.trans (congrArg (G.map ((κ' W (r * t)).hom.app x) ≫ ·) hmap)
  exact paste (R.mapIso ((κ W t).app y))
    ((κ W r).app ((S.scaleQ W t).obj y))
    (coh g (r * t) x) (cmp W r t y) h₃ h₄' h₅
    (coh g r ((S'.scaleQ W t).obj x)) h₇ h₈

/-- Associativity of the action on the extended stack is respected by `G_eqActMod`. -/
lemma G_eqActMod_assoc_law
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (z : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.G_eqActMod T (r * t)).hom.app z ≫
        (S.quotientAction.assocIso T r t).hom.app ((D.G_phi.app ⟨op T⟩).toFunctor.obj z) =
      (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.quotientAction.assocIso T r t).hom.app z) ≫
        (D.G_eqActMod T r).hom.app ((S'.quotientAction.m T t).obj z) ≫
        (S.quotientAction.m T r).map ((D.G_eqActMod T t).hom.app z) :=
  specialize_assoc_law S'.Z.X S.Z.X S'.Z.toBase S.Z.toBase S'.Q S.Q
    S'.fibFunctor S.fibFunctor S'.scaleQ S.scaleQ S'.scaleQMulIso S.scaleQMulIso
    D.G_phi S'.quotientAction S.quotientAction S'.compareM S.compareM D.G_eqActMod
    (fun _ _ κ'₀ κ₀ θ₀ =>
      ∀ {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤)) (x : S'.Q.obj ⟨op (Over.mk g)⟩),
        (θ₀ T r).hom.app ((S'.fibFunctor (Over.mk g)).obj x) ≫
          (κ₀ (Over.mk g) r).hom.app ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
        (D.G_phi.app ⟨op T⟩).toFunctor.map ((κ'₀ (Over.mk g) r).hom.app x) ≫
          (S.fibFunctor (Over.mk g)).map ((D.F_scaleCommIso (Over.mk g) r).hom.app x))
    (fun g => D.G_eqActMod_compare_law g)
    S'.atlas_mul_comparison S.atlas_mul_comparison T r t z
    (fun A M α β κ'₀ κ₀ θ₀ coh cmp' cmp =>
      D.G_eqActMod_assoc_general_law A M α β κ'₀ κ₀ θ₀ coh cmp' cmp T r t z)

private lemma G_phi_naturality_app {T' T : Scheme.{0}} (f : T' ⟶ T)
    (a : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.G_phi.naturality f.op.toLoc).hom.toNatTrans.app a = D.G_phiPsi f a := by
  rfl

private lemma G_phi_naturality_mk {T' T : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (z : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_phi.naturality f.op.toLoc).hom.toNatTrans.app ((S'.fibFunctor (Over.mk g)).obj z) =
      eqToHom (congrArg (D.G_phi.app ⟨op T'⟩).toFunctor.obj
        (S'.pull_obj_fibOver (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) z)) ≫
      (S.fibFunctor (Over.mk (f ≫ g))).map
        ((D.F.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app z) ≫
      eqToHom (S.pull_obj_fibOver (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
        ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj z)).symm :=
  (D.G_phi_naturality_app f ((S'.fibFunctor (Over.mk g)).obj z)).trans (D.G_phiPsi_mk f g z)

/-- Public naturality formula for `D.G_phi` on an included fibre object with explicit `eqToHom`s. -/
lemma G_phi_naturality_mk_eq {T' T : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (z : S'.Q.obj ⟨op (Over.mk g)⟩) :
    let W := Over.mk g
    let V := Over.mk (f ≫ g)
    let j : V ⟶ W := Over.homMk f rfl
    (D.G_phi.naturality f.op.toLoc).hom.toNatTrans.app ((S'.fibFunctor W).obj z) =
      eqToHom (congrArg (D.G_phi.app ⟨op T'⟩).toFunctor.obj (S'.pull_obj_fibFunctor f g z)) ≫
      eqToHom (D.G_phi_obj_fibFunctor (f ≫ g) ((S'.Q.map j.op.toLoc).toFunctor.obj z)) ≫
      (S.fibFunctor V).map ((D.F.naturality j.op.toLoc).hom.toNatTrans.app z) ≫
      eqToHom (S.pull_obj_fibFunctor f g ((D.F.app ⟨op W⟩).toFunctor.obj z)).symm ≫
      eqToHom (congrArg (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (D.G_phi_obj_fibFunctor g z).symm) := by
  intro W V j
  have helper {C : Type 1} [Category.{0} C] {a b c d : C}
      {u : a ⟶ d} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d}
      (h : u = f₁ ≫ f₂ ≫ f₃) :
      u = f₁ ≫ eqToHom rfl ≫ f₂ ≫ f₃ ≫ eqToHom rfl := by
    simpa using h
  exact helper (D.G_phi_naturality_mk f g z)

/-- Public morphism formula for `D.G_phi` on an included fibre morphism with explicit `eqToHom`s. -/
lemma G_phi_map_fibFunctor_eq {T : Scheme.{0}} (g : T ⟶ X)
    {z₁ z₂ : S'.Q.obj ⟨op (Over.mk g)⟩} (u : z₁ ⟶ z₂) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.fibFunctor (Over.mk g)).map u) =
      eqToHom (D.G_phi_obj_fibFunctor g z₁) ≫
      (S.fibFunctor (Over.mk g)).map ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.map u) ≫
      eqToHom (D.G_phi_obj_fibFunctor g z₂).symm := by
  have helper {C : Type 1} [Category.{0} C] {a b : C} {l r : a ⟶ b} (h : l = r) :
      l = eqToHom rfl ≫ r ≫ eqToHom rfl := by
    simpa using h
  exact helper ((D.G_phi_map_fibFunctor g u).trans ((Category.id_comp _).trans (Category.comp_id _)))

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
