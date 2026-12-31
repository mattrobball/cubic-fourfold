module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A stack morphism whose represented pullbacks over schemes have monomorphic projections induces
fully faithful functors on scheme fibres. -/
@[blueprint "represented_mono_fibrewise_fully_faithful"]
theorem representedMono_fibrewise_fullyFaithful
    {V Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom V Y)
    (hrep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ R : SpaceRep i t, Mono R.toBase)
    (S : Scheme.{u}) :
    (i.app ⟨Opposite.op S⟩).toFunctor.Faithful ∧
      (i.app ⟨Opposite.op S⟩).toFunctor.Full := by
  have hfaithful : (i.app ⟨Opposite.op S⟩).toFunctor.Faithful := by
    refine ⟨?_⟩
    intro a a' α α' h
    let w := pointTrans Y.toSchPseudofunctor S ((i.app ⟨op S⟩).toFunctor.obj a')
    obtain ⟨R, _⟩ := hrep S w
    let p₀ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ :=
      ⟨⟨𝟙 S⟩⟩
    let e : (i.app ⟨op S⟩).toFunctor.obj a' ≅ (w.app ⟨op S⟩).toFunctor.obj p₀ :=
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app _).symm
    let d' : CategoricalPullback (i.app ⟨op S⟩).toFunctor (w.app ⟨op S⟩).toFunctor :=
      ⟨a', p₀, e⟩
    let d₀ : CategoricalPullback (i.app ⟨op S⟩).toFunctor (w.app ⟨op S⟩).toFunctor :=
      ⟨a, p₀, (i.app ⟨op S⟩).toFunctor.mapIso (asIso α) ≪≫ e⟩
    let m : d₀ ⟶ d' := ⟨α, 𝟙 p₀, by
      simp [d₀, d', Iso.trans_hom, Functor.mapIso_hom]⟩
    let m' : d₀ ⟶ d' := ⟨α', 𝟙 p₀, by
      rw [← h]
      simp [d₀, d', Iso.trans_hom, Functor.mapIso_hom]⟩
    exact congrArg CategoricalPullback.Hom.fst
      ((R.subsingleton_hom (op S) d₀ d').elim m m')
  have hfull : (i.app ⟨Opposite.op S⟩).toFunctor.Full := by
    refine ⟨?_⟩
    intro a a' α
    let w := pointTrans Y.toSchPseudofunctor S ((i.app ⟨op S⟩).toFunctor.obj a')
    obtain ⟨R, hRmono⟩ := hrep S w
    let p₀ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ :=
      ⟨⟨𝟙 S⟩⟩
    let e : (i.app ⟨op S⟩).toFunctor.obj a' ≅ (w.app ⟨op S⟩).toFunctor.obj p₀ :=
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app _).symm
    let c₀ : CategoricalPullback (i.app ⟨op S⟩).toFunctor (w.app ⟨op S⟩).toFunctor :=
      ⟨a', p₀, e⟩
    let c : CategoricalPullback (i.app ⟨op S⟩).toFunctor (w.app ⟨op S⟩).toFunctor :=
      ⟨a, p₀, asIso α ≪≫ e⟩
    have hproj (d : CategoricalPullback (i.app ⟨op S⟩).toFunctor (w.app ⟨op S⟩).toFunctor) :
        R.toBase.app (op S) (R.pointOf d) = pt (yoneda.obj S) d.snd := by
      obtain ⟨ed⟩ := R.pointOf_eq_iff.1 (R.pointOf_objOf (R.pointOf d))
      exact hom_eq (yoneda.obj S) ed.hom.snd
    have hmonoApp : Mono (R.toBase.app (op S)) :=
      (NatTrans.mono_iff_mono_app R.toBase).mp hRmono (op S)
    have hInjective : Function.Injective (R.toBase.app (op S)) :=
      (mono_iff_injective (R.toBase.app (op S))).mp hmonoApp
    have hpoint : R.pointOf c = R.pointOf c₀ := hInjective (by
      rw [hproj c, hproj c₀])
    obtain ⟨eLift⟩ := R.pointOf_eq_iff.mp hpoint
    refine ⟨eLift.hom.fst, ?_⟩
    have hsnd : eLift.hom.snd = 𝟙 _ := by
      rcases eLift.hom.snd with ⟨⟨_⟩⟩
      rfl
    apply (cancel_mono e.hom).1
    simpa [hsnd, c, c₀, Iso.trans_hom, Functor.mapIso_hom] using eLift.hom.w
  exact ⟨hfaithful, hfull⟩

end HodgeAtoms.Stack
