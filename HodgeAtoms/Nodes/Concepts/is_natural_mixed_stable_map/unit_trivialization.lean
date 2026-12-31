module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_restrict
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_unit
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open TauCeti.Stack.twoFiberProduct

/-- Above a lifted base point the values of a natural unit are realized on the
corresponding fibre of the trivializing product. -/
theorem naturalUnit_trivialized_fibre {S E D B : Scheme.{0}} (Y : StackOver S)
    (w : E ⟶ S) (π : E ⟶ B) (t : D ⟶ E)
    {X : StackInGroupoids.{0}} (m : StackInGroupoids.Hom X (schemeStack B)) :
    let L := twoFibreProductStack m (schemeStackMap π)
    let R := twoFibreProductStack Y.toBase (schemeStackMap w)
    let YD := twoFibreProductStack Y.toBase (schemeStackMap (t ≫ w))
    ∀ (e : StackInGroupoids.Hom L R),
      (∀ U : Scheme.{0}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) →
      Pseudofunctor.StrongTrans.Modification
        (e.vcomp (snd.{1, 0} Y.toBase (schemeStackMap w))) (snd.{1, 0} m (schemeStackMap π)) →
      ∀ (z : ∀ V : Scheme.{0}, X.toSchPseudofunctor.obj ⟨op V⟩ → Γ(V, ⊤)ˣ),
      (∀ (V : Scheme.{0}) {x y : X.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → z V x = z V y) →
      (∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (x : X.toSchPseudofunctor.obj ⟨op V⟩),
        z V' ((X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
          Units.map k.appTop.hom.toMonoidHom (z V x)) →
      ∃ h : ∀ V : Scheme.{0}, YD.toSchPseudofunctor.obj ⟨op V⟩ → Γ(V, ⊤)ˣ,
        (∀ {V : Scheme.{0}} {x y : YD.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y) ∧
        (∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (x : YD.toSchPseudofunctor.obj ⟨op V⟩),
          h V' ((YD.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
            Units.map k.appTop.hom.toMonoidHom (h V x)) ∧
        ∀ (V : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op V⟩) (b : V ⟶ D),
          ((m.app ⟨op V⟩).toFunctor.obj x).down.as = b ≫ t ≫ π →
          ∃ y : YD.toSchPseudofunctor.obj ⟨op V⟩, y.snd = ⟨⟨b⟩⟩ ∧ h V y = z V x := by
  intro L R YD e he i z hz hk
  obtain ⟨g, hgn, hgp, hge⟩ := naturalUnit_of_fiberwiseEquiv e he
    (fun V x => z V x.fst) (fun V _ _ a => hz V a.fst) (fun k x => hk k x.fst)
  obtain ⟨h, hn, hp, hv⟩ := naturalUnit_restrict_scheme Y w t g hgn hgp
  refine ⟨h, hn, hp, ?_⟩
  intro V x b hb
  let p : L.toSchPseudofunctor.obj ⟨op V⟩ :=
    { fst := x
      snd := ⟨⟨b ≫ t⟩⟩
      iso := eqToIso (by
        refine Eq.trans ?_ (schemeStackMap_app_obj_point π (b := op V) (b ≫ t)).symm
        apply ULift.ext
        apply Discrete.ext
        exact hb.trans (Category.assoc _ _ _).symm) }
  have hs : ((e.app ⟨op V⟩).toFunctor.obj p).snd.down.as = b ≫ t :=
    Discrete.eq_of_hom ((i.app ⟨op V⟩).toNatTrans.app p)
  obtain ⟨y, hy, hval⟩ := hv V _ b hs
  exact ⟨y, hy, hval.trans (hge V p)⟩

end HodgeAtoms.Stack
