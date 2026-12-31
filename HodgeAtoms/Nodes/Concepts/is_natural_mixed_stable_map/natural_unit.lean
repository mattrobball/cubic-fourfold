module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Natural units descend along a fibrewise equivalence. -/
theorem naturalUnit_of_fiberwiseEquiv {X Y : SchPseudofunctor.{0}} (e : X ⟶ Y)
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence)
    (z : ∀ U : Scheme.{0}, X.obj ⟨op U⟩ → Γ(U, ⊤)ˣ)
    (hz : ∀ (U : Scheme.{0}) {x y : X.obj ⟨op U⟩}, (x ⟶ y) → z U x = z U y)
    (hk : ∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : X.obj ⟨op U⟩),
      z V ((X.map k.op.toLoc).toFunctor.obj x) = Units.map k.appTop.hom.toMonoidHom (z U x)) :
    ∃ w : ∀ U : Scheme.{0}, Y.obj ⟨op U⟩ → Γ(U, ⊤)ˣ,
      (∀ (U : Scheme.{0}) {x y : Y.obj ⟨op U⟩}, (x ⟶ y) → w U x = w U y) ∧
      (∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : Y.obj ⟨op U⟩),
        w V ((Y.map k.op.toLoc).toFunctor.obj x) = Units.map k.appTop.hom.toMonoidHom (w U x)) ∧
      ∀ (U : Scheme.{0}) (x : X.obj ⟨op U⟩), w U ((e.app ⟨op U⟩).toFunctor.obj x) = z U x := by
  let E (U : Scheme.{0}) := (e.app ⟨op U⟩).toFunctor.asEquivalence
  refine ⟨fun U y => z U ((E U).inverse.obj y), ?_, ?_, ?_⟩
  · intro U x y f
    exact hz U ((E U).inverse.map f)
  · intro V U k y
    rw [← hk]
    apply hz
    apply (E V).functor.preimage
    exact (E V).counit.app _ ≫ (Y.map k.op.toLoc).toFunctor.map ((E U).counitIso.inv.app y) ≫
      (e.naturality k.op.toLoc).inv.toNatTrans.app _
  · intro U x
    exact hz U ((E U).unitIso.inv.app x)

end HodgeAtoms.Stack
