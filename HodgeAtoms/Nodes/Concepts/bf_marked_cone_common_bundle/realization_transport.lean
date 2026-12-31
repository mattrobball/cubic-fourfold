module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_iso

public section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace HodgeAtoms.Stack

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{1}} {S : Sheaf K RingCat.{1}}

set_option backward.isDefEq.respectTransparency false in
/-- Reindex two realizations along a morphism of ringed sites. The resulting
isomorphism identifies the scalar values of every pair of matching points. -/
theorem markedRealizationTransport (F : C ⥤ D) [F.IsContinuous J K]
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{1} J K).obj S)
    (M : SheafOfModules.{1} S) (N : SheafOfModules.{1} R)
    {U : Scheme.{0}} {P : D ⥤ Over U} {Q : C ⥤ Over U} (i : Q ≅ F ⋙ P)
    (L : QuasicoherentSheaf U)
    (r : ∀ V, S.obj.obj (op V) ≃+* Γ((P.obj V).left, ⊤))
    (t : ∀ V, R.obj.obj (op V) ≃+* Γ((Q.obj V).left, ⊤))
    (a : ∀ V, M.val.obj (op V) ≃+ Γ((pullback (P.obj V).hom).obj L.obj, ⊤))
    (b : ∀ V, N.val.obj (op V) ≃+ Γ((pullback (Q.obj V).hom).obj L.obj, ⊤))
    (hr : ∀ V c, (i.hom.app V).left.appTop.hom
      (r (F.obj V) ((φ.hom.app (op V)).hom c)) = t V c)
    (ha : ∀ {V W} (f : W ⟶ V) x, a W (M.val.map f.op x) =
        bigSectionsRestrict L.obj (P.map f) (a V x))
    (hb : ∀ {V W} (f : W ⟶ V) x, b W (N.val.map f.op x) =
        bigSectionsRestrict L.obj (Q.map f) (b V x))
    (h₁ : ∀ V (c : S.obj.obj (op V)) s, a V (c • s) = r V c • a V s)
    (h₂ : ∀ V (c : R.obj.obj (op V)) s, b V (c • s) = t V c • b V s) :
    ∃ e : (SheafOfModules.pushforward.{1} φ).obj M ≅ N,
      (∀ V s, b V (e.hom.val.app (op V) s) =
        bigSectionsRestrict L.obj (i.hom.app V) (a (F.obj V) s)) ∧
      ∀ {V W : C} (f : W ⟶ V)
        (x : P.obj (F.obj V) ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X)
        (s : M.val.obj (op (F.obj W))) (y : S.obj.obj (op (F.obj W))) (z : R.obj.obj (op W)),
        r (F.obj W) y = (relativeSpecSymmetricAlgebraPullbackHomEquiv L (P.obj (F.obj W))
          (P.map (F.map f) ≫ x)).app ⊤ (a (F.obj W) s) →
        t W z = (relativeSpecSymmetricAlgebraPullbackHomEquiv L (Q.obj W)
          (Q.map f ≫ i.hom.app V ≫ x)).app ⊤ (b W (e.hom.val.app (op W) s)) →
        (φ.hom.app (op W)).hom z = y := by
  obtain ⟨e, he, hv⟩ := markedRealizationIso ((SheafOfModules.pushforward.{1} φ).obj M) N i L
    (fun V c => r (F.obj V) ((φ.hom.app (op V)).hom c)) (fun V => t V)
    (fun V => a (F.obj V)) b hr (fun f => ha (F.map f)) hb
    (fun V c => h₁ (F.obj V) ((φ.hom.app (op V)).hom c)) h₂
  refine ⟨e, he, ?_⟩
  intro V W f x s y z hy hz
  apply (r (F.obj W)).injective
  have inj : Function.Injective (i.hom.app W).left.appTop.hom :=
    (ConcreteCategory.bijective_of_isIso (i.hom.app W).left.appTop).1
  apply inj
  rw [hr, hz, hy]
  exact hv f x s

end HodgeAtoms.Stack
