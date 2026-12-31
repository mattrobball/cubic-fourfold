module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.invariant_pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.invertible_oka_coherent

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- The unit law for a pullback isomorphism `Φ` between pullbacks of an invariant ideal sheaf's
invertible sheaf, from its compatibility with the ideal sheaf inclusion `i` and the unit
isomorphisms of the structure sheaf. -/
private theorem unit_law_of_compat {P X : Scheme} (a q : P ⟶ X) [Flat a] [Flat q]
    (u : X ⟶ P) (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    {E : X.Modules} (i : E ⟶ 𝟙_ X.Modules) [Mono i]
    (Φ : (pullback a).obj E ⟶ (pullback q).obj E)
    (hΦ : Φ ≫ (pullback q).map i ≫ (pullbackObjUnitIso q).hom =
      (pullback a).map i ≫ (pullbackObjUnitIso a).hom) :
    (pullbackId X).inv.app E ≫ (pullbackCongr hua.symm).hom.app E ≫
      (pullbackComp u a).inv.app E ≫ (pullback u).map Φ ≫
      (pullbackComp u q).hom.app E ≫ (pullbackCongr huq).hom.app E ≫
      (pullbackId X).hom.app E = 𝟙 E := by
  let α : 𝟭 X.Modules ⟶ pullback a ⋙ pullback u :=
    (pullbackId X).inv ≫ (pullbackCongr hua.symm).hom ≫ (pullbackComp u a).inv
  let β : pullback q ⋙ pullback u ⟶ 𝟭 X.Modules :=
    (pullbackComp u q).hom ≫ (pullbackCongr huq).hom ≫ (pullbackId X).hom
  have key : α.app (𝟙_ X.Modules) ≫ (pullback u).map (pullbackObjUnitIso a).hom ≫
      (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules) =
      𝟙 (𝟙_ X.Modules) := by
    have h1 : (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
        (pullback u).map (pullbackObjUnitIso a).hom =
        (pullbackObjUnitIso (u ≫ a)).hom ≫ (pullbackObjUnitIso u).inv := by
      have hc := pullbackObjUnitIso_comp (X := X) (Y := P) (Z := X) u a
      rw [← cancel_mono (pullbackObjUnitIso u).hom]
      rw [Category.assoc, hc]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : (pullbackObjUnitIso u).inv ≫ (pullback u).map (pullbackObjUnitIso q).inv ≫
        (pullbackComp u q).hom.app (𝟙_ X.Modules) =
        (pullbackObjUnitIso (u ≫ q)).inv :=
      pullbackObjUnitIso_inv_comp u q
    have h3 : (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
        (pullbackObjUnitIso (u ≫ a)).hom = (pullbackObjUnitIso (𝟙 X)).hom :=
      pullbackObjUnitIso_congr hua.symm
    have h4 : (pullbackObjUnitIso (𝟙 X)).hom =
        (pullbackId X).hom.app (𝟙_ X.Modules) := pullbackObjUnitIso_id X
    have h5 : (pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
        (pullbackId X).hom.app (𝟙_ X.Modules) = (pullbackObjUnitIso (u ≫ q)).hom := by
      rw [← h4]
      exact pullbackObjUnitIso_congr huq
    have hA : (pullbackId X).inv.app (𝟙_ X.Modules) ≫
        (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
        (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
        (pullback u).map (pullbackObjUnitIso a).hom = (pullbackObjUnitIso u).inv := by
      have hA2 : (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
          (pullback u).map (pullbackObjUnitIso a).hom =
          (pullbackObjUnitIso (𝟙 X)).hom ≫ (pullbackObjUnitIso u).inv := by
        rw [h1, ← Category.assoc, h3]
      rw [show (pullbackId X).inv.app (𝟙_ X.Modules) ≫
          (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
          (pullback u).map (pullbackObjUnitIso a).hom =
        (pullbackId X).inv.app (𝟙_ X.Modules) ≫
          ((pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
            (pullback u).map (pullbackObjUnitIso a).hom) from rfl]
      rw [hA2, ← Category.assoc, h4, Iso.inv_hom_id_app, Category.id_comp]
    have hmain : α.app (𝟙_ X.Modules) ≫ (pullback u).map (pullbackObjUnitIso a).hom ≫
        (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules) =
        (pullbackId X).inv.app (𝟙_ X.Modules) ≫
          (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
          (pullback u).map (pullbackObjUnitIso a).hom ≫
          (pullback u).map (pullbackObjUnitIso q).inv ≫
          (pullbackComp u q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
          (pullbackId X).hom.app (𝟙_ X.Modules) := by
      simp only [α, β, NatTrans.comp_app, Category.assoc]
    rw [hmain]
    have hchain : (pullbackId X).inv.app (𝟙_ X.Modules) ≫
          (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
          (pullback u).map (pullbackObjUnitIso a).hom ≫
          (pullback u).map (pullbackObjUnitIso q).inv ≫
          (pullbackComp u q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
          (pullbackId X).hom.app (𝟙_ X.Modules) =
        ((pullbackId X).inv.app (𝟙_ X.Modules) ≫
          (pullbackCongr hua.symm).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp u a).inv.app (𝟙_ X.Modules) ≫
          (pullback u).map (pullbackObjUnitIso a).hom) ≫
        ((pullback u).map (pullbackObjUnitIso q).inv ≫
          (pullbackComp u q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
          (pullbackId X).hom.app (𝟙_ X.Modules)) := by
      simp only [Category.assoc]
    rw [hchain, hA]
    calc (pullbackObjUnitIso u).inv ≫
          (pullback u).map (pullbackObjUnitIso q).inv ≫
          (pullbackComp u q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
          (pullbackId X).hom.app (𝟙_ X.Modules)
        = ((pullbackObjUnitIso u).inv ≫
            (pullback u).map (pullbackObjUnitIso q).inv ≫
            (pullbackComp u q).hom.app (𝟙_ X.Modules)) ≫
          ((pullbackCongr huq).hom.app (𝟙_ X.Modules) ≫
            (pullbackId X).hom.app (𝟙_ X.Modules)) := by
            simp only [Category.assoc]
      _ = (pullbackObjUnitIso (u ≫ q)).inv ≫ (pullbackObjUnitIso (u ≫ q)).hom := by rw [h2, h5]
      _ = 𝟙 (𝟙_ X.Modules) := Iso.inv_hom_id _
  have hΦ' : Φ ≫ (pullback q).map i =
      (pullback a).map i ≫ (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv := by
    calc Φ ≫ (pullback q).map i
        = (Φ ≫ (pullback q).map i ≫ (pullbackObjUnitIso q).hom) ≫
            (pullbackObjUnitIso q).inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((pullback a).map i ≫ (pullbackObjUnitIso a).hom) ≫
            (pullbackObjUnitIso q).inv := by rw [hΦ]
      _ = (pullback a).map i ≫ (pullbackObjUnitIso a).hom ≫
            (pullbackObjUnitIso q).inv := by rw [Category.assoc]
  have hΨi : (α.app E ≫ (pullback u).map Φ ≫ β.app E) ≫ i = i := by
    have hβnat : (pullback q ⋙ pullback u).map i ≫ β.app (𝟙_ X.Modules) =
        β.app E ≫ i := β.naturality i
    have hαnat : i ≫ α.app (𝟙_ X.Modules) =
        α.app E ≫ (pullback a ⋙ pullback u).map i := α.naturality i
    calc (α.app E ≫ (pullback u).map Φ ≫ β.app E) ≫ i
        = α.app E ≫ (pullback u).map Φ ≫ (β.app E ≫ i) := by simp only [Category.assoc]
      _ = α.app E ≫ (pullback u).map Φ ≫
            ((pullback q ⋙ pullback u).map i ≫ β.app (𝟙_ X.Modules)) := by rw [← hβnat]
      _ = α.app E ≫ ((pullback u).map Φ ≫ (pullback u).map ((pullback q).map i)) ≫
            β.app (𝟙_ X.Modules) := by simp only [Category.assoc]; rfl
      _ = α.app E ≫ (pullback u).map (Φ ≫ (pullback q).map i) ≫
            β.app (𝟙_ X.Modules) := by rw [Functor.map_comp]
      _ = α.app E ≫ (pullback u).map ((pullback a).map i ≫ (pullbackObjUnitIso a).hom ≫
            (pullbackObjUnitIso q).inv) ≫ β.app (𝟙_ X.Modules) := by rw [hΦ']
      _ = α.app E ≫ (pullback u).map ((pullback a).map i) ≫
            (pullback u).map (pullbackObjUnitIso a).hom ≫
            (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules) := by
            simp only [Functor.map_comp, Category.assoc]
      _ = (α.app E ≫ (pullback a ⋙ pullback u).map i) ≫
            (pullback u).map (pullbackObjUnitIso a).hom ≫
            (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules) := rfl
      _ = (i ≫ α.app (𝟙_ X.Modules)) ≫ (pullback u).map (pullbackObjUnitIso a).hom ≫
            (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules) := by
            rw [hαnat]
      _ = i ≫ (α.app (𝟙_ X.Modules) ≫ (pullback u).map (pullbackObjUnitIso a).hom ≫
            (pullback u).map (pullbackObjUnitIso q).inv ≫ β.app (𝟙_ X.Modules)) := by
            rw [Category.assoc]
      _ = i := by rw [key, Category.comp_id]
  have hΨ : α.app E ≫ (pullback u).map Φ ≫ β.app E = 𝟙 E := by
    apply (cancel_mono i).mp
    simpa using hΨi
  simpa only [α, β, NatTrans.comp_app, Category.assoc] using hΨ

/-- The cocycle law for a pullback isomorphism `Φ` between pullbacks of an invariant ideal sheaf's
invertible sheaf, from its compatibility with the ideal sheaf inclusion `i` and the unit
isomorphisms of the structure sheaf. -/
private theorem cocycle_law_of_compat {P X V : Scheme} {a q : P ⟶ X} [Flat a] [Flat q]
    {m b r : V ⟶ P} [Flat r]
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {E : X.Modules} (i : E ⟶ 𝟙_ X.Modules) [Mono i]
    {Φ : (pullback a).obj E ⟶ (pullback q).obj E}
    (hΦ : Φ ≫ (pullback q).map i ≫ (pullbackObjUnitIso q).hom =
      (pullback a).map i ≫ (pullbackObjUnitIso a).hom) :
    (pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
        (pullback r).map Φ ≫ (pullbackComp r q).hom.app E := by
  have hΦ' : Φ ≫ (pullback q).map i =
      (pullback a).map i ≫ (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv := by
    calc Φ ≫ (pullback q).map i
        = (Φ ≫ (pullback q).map i ≫ (pullbackObjUnitIso q).hom) ≫
            (pullbackObjUnitIso q).inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((pullback a).map i ≫ (pullbackObjUnitIso a).hom) ≫
            (pullbackObjUnitIso q).inv := by rw [hΦ]
      _ = (pullback a).map i ≫ (pullbackObjUnitIso a).hom ≫
            (pullbackObjUnitIso q).inv := by rw [Category.assoc]
  have key : (pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
        (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
        (pullbackCongr hmq).hom.app (𝟙_ X.Modules) =
      (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
        (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
        (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
        (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
        (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
        (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
    have block : ∀ (f : V ⟶ P),
        (pullbackComp f a).inv.app (𝟙_ X.Modules) ≫
          (pullback f).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
          (pullbackComp f q).hom.app (𝟙_ X.Modules) =
        (pullbackObjUnitIso (f ≫ a)).hom ≫ (pullbackObjUnitIso (f ≫ q)).inv := by
      intro f
      have hstep1 : (pullbackComp f a).inv.app (𝟙_ X.Modules) ≫
          (pullback f).map (pullbackObjUnitIso a).hom =
          (pullbackObjUnitIso (f ≫ a)).hom ≫ (pullbackObjUnitIso f).inv := by
        have hc := pullbackObjUnitIso_comp (X := V) (Y := P) (Z := X) f a
        rw [← cancel_mono (pullbackObjUnitIso f).hom]
        rw [Category.assoc, hc]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [Functor.map_comp]
      calc (pullbackComp f a).inv.app (𝟙_ X.Modules) ≫
            ((pullback f).map (pullbackObjUnitIso a).hom ≫
              (pullback f).map (pullbackObjUnitIso q).inv) ≫
            (pullbackComp f q).hom.app (𝟙_ X.Modules)
          = ((pullbackComp f a).inv.app (𝟙_ X.Modules) ≫
              (pullback f).map (pullbackObjUnitIso a).hom) ≫
              ((pullback f).map (pullbackObjUnitIso q).inv ≫
                (pullbackComp f q).hom.app (𝟙_ X.Modules)) := by
              simp only [Category.assoc]
        _ = ((pullbackObjUnitIso (f ≫ a)).hom ≫ (pullbackObjUnitIso f).inv) ≫
              ((pullback f).map (pullbackObjUnitIso q).inv ≫
                (pullbackComp f q).hom.app (𝟙_ X.Modules)) := by rw [hstep1]
        _ = (pullbackObjUnitIso (f ≫ a)).hom ≫
              ((pullbackObjUnitIso f).inv ≫ (pullback f).map (pullbackObjUnitIso q).inv ≫
                (pullbackComp f q).hom.app (𝟙_ X.Modules)) := by
              simp only [Category.assoc]
        _ = (pullbackObjUnitIso (f ≫ a)).hom ≫ (pullbackObjUnitIso (f ≫ q)).inv := by
              rw [pullbackObjUnitIso_inv_comp f q]
    have hcongr1 : (pullbackCongr hmq).hom.app (𝟙_ X.Modules) =
        (pullbackObjUnitIso (m ≫ q)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv := by
      have hc : (pullbackCongr hmq).hom.app (𝟙_ X.Modules) ≫
          (pullbackObjUnitIso (r ≫ q)).hom = (pullbackObjUnitIso (m ≫ q)).hom :=
        pullbackObjUnitIso_congr hmq
      rw [← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    -- left-hand side
    have hLkey : (pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
        (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
        (pullbackCongr hmq).hom.app (𝟙_ X.Modules) =
        (pullbackObjUnitIso (m ≫ a)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv := by
      rw [hcongr1]
      calc (pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
            (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
            ((pullbackObjUnitIso (m ≫ q)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv)
          = ((pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
              (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
              (pullbackComp m q).hom.app (𝟙_ X.Modules)) ≫
              ((pullbackObjUnitIso (m ≫ q)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv) := by
              simp only [Category.assoc]
        _ = ((pullbackObjUnitIso (m ≫ a)).hom ≫ (pullbackObjUnitIso (m ≫ q)).inv) ≫
              ((pullbackObjUnitIso (m ≫ q)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv) := by
              rw [block m]
        _ = (pullbackObjUnitIso (m ≫ a)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv := by
              rw [Category.assoc]
              rw [← Category.assoc ((pullbackObjUnitIso (m ≫ q)).inv)]
              rw [Iso.inv_hom_id, Category.id_comp]
    -- right-hand side
    have hRkey : (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
        (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
        (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
        (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
        (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
        (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
        (pullbackComp r q).hom.app (𝟙_ X.Modules) =
        (pullbackObjUnitIso (m ≫ a)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv := by
      have hc2 : (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
          (pullbackObjUnitIso (b ≫ a)).hom = (pullbackObjUnitIso (m ≫ a)).hom :=
        pullbackObjUnitIso_congr hma
      have hc3 : (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
          (pullbackObjUnitIso (r ≫ a)).hom = (pullbackObjUnitIso (b ≫ q)).hom :=
        pullbackObjUnitIso_congr hbq
      calc (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
            (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules)
          = (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
              ((pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
                (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
                (pullbackComp b q).hom.app (𝟙_ X.Modules)) ≫
              ((pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
                ((pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
                  (pullback r).map ((pullbackObjUnitIso a).hom ≫
                    (pullbackObjUnitIso q).inv) ≫
                  (pullbackComp r q).hom.app (𝟙_ X.Modules))) := by
              simp only [Category.assoc]
        _ = (pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
              ((pullbackObjUnitIso (b ≫ a)).hom ≫ (pullbackObjUnitIso (b ≫ q)).inv) ≫
              ((pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
                ((pullbackObjUnitIso (r ≫ a)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv)) := by
              rw [block b, block r]
        _ = ((pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
              (pullbackObjUnitIso (b ≫ a)).hom) ≫
              ((pullbackObjUnitIso (b ≫ q)).inv ≫
                ((pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
                  (pullbackObjUnitIso (r ≫ a)).hom) ≫
                (pullbackObjUnitIso (r ≫ q)).inv) := by
              simp only [Category.assoc]
        _ = (pullbackObjUnitIso (m ≫ a)).hom ≫
              ((pullbackObjUnitIso (b ≫ q)).inv ≫ (pullbackObjUnitIso (b ≫ q)).hom ≫
                (pullbackObjUnitIso (r ≫ q)).inv) := by
              rw [hc2, hc3]
        _ = (pullbackObjUnitIso (m ≫ a)).hom ≫ (pullbackObjUnitIso (r ≫ q)).inv := by
              rw [← Category.assoc ((pullbackObjUnitIso (b ≫ q)).inv)]
              rw [Iso.inv_hom_id]
              rw [Category.id_comp]
    rw [hLkey, hRkey]
  -- push `i` left through both sides
  have hL : ((pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E) ≫
        (pullback (r ≫ q)).map i =
      (pullback (m ≫ a)).map i ≫
        ((pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
          (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
          (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr hmq).hom.app (𝟙_ X.Modules)) := by
    have n1 : (pullbackCongr hmq).hom.app E ≫ (pullback (r ≫ q)).map i =
        (pullback (m ≫ q)).map i ≫ (pullbackCongr hmq).hom.app (𝟙_ X.Modules) :=
      ((pullbackCongr hmq).hom.naturality i).symm
    have n2 : (pullbackComp m q).hom.app E ≫ (pullback (m ≫ q)).map i =
        (pullback q ⋙ pullback m).map i ≫
          (pullbackComp m q).hom.app (𝟙_ X.Modules) :=
      ((pullbackComp m q).hom.naturality i).symm
    have n3 : (pullback m).map Φ ≫ (pullback q ⋙ pullback m).map i =
        (pullback m).map ((pullback a).map i) ≫
          (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) := by
      change (pullback m).map Φ ≫ (pullback m).map ((pullback q).map i) =
        (pullback m).map ((pullback a).map i) ≫
          (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)
      rw [← Functor.map_comp, hΦ', Functor.map_comp]
    have n4 : (pullbackComp m a).inv.app E ≫ (pullback a ⋙ pullback m).map i =
        (pullback (m ≫ a)).map i ≫ (pullbackComp m a).inv.app (𝟙_ X.Modules) :=
      ((pullbackComp m a).inv.naturality i).symm
    calc ((pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
          (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E) ≫
          (pullback (r ≫ q)).map i
        = (pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
            (pullbackComp m q).hom.app E ≫
            ((pullbackCongr hmq).hom.app E ≫ (pullback (r ≫ q)).map i) := by
            simp only [Category.assoc]
      _ = (pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
            (pullbackComp m q).hom.app E ≫
            ((pullback (m ≫ q)).map i ≫ (pullbackCongr hmq).hom.app (𝟙_ X.Modules)) := by
            rw [n1]
      _ = (pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
            ((pullbackComp m q).hom.app E ≫ (pullback (m ≫ q)).map i) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackComp m a).inv.app E ≫ (pullback m).map Φ ≫
            ((pullback q ⋙ pullback m).map i ≫
              (pullbackComp m q).hom.app (𝟙_ X.Modules)) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := by
            rw [n2]
      _ = (pullbackComp m a).inv.app E ≫
            ((pullback m).map Φ ≫ (pullback q ⋙ pullback m).map i) ≫
            (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackComp m a).inv.app E ≫
            ((pullback m).map ((pullback a).map i) ≫
              (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)) ≫
            (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := by
            rw [n3]
      _ = (pullbackComp m a).inv.app E ≫
            ((pullback a ⋙ pullback m).map i ≫
              (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)) ≫
            (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := rfl
      _ = ((pullbackComp m a).inv.app E ≫ (pullback a ⋙ pullback m).map i) ≫
            (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hmq).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullback (m ≫ a)).map i ≫
            ((pullbackComp m a).inv.app (𝟙_ X.Modules) ≫
              (pullback m).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
              (pullbackComp m q).hom.app (𝟙_ X.Modules) ≫
              (pullbackCongr hmq).hom.app (𝟙_ X.Modules)) := by
            rw [n4, Category.assoc]
  have hR : ((pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
        (pullback r).map Φ ≫ (pullbackComp r q).hom.app E) ≫
        (pullback (r ≫ q)).map i =
      (pullback (m ≫ a)).map i ≫
        ((pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
          (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
          (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
          (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
          (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
          (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
          (pullbackComp r q).hom.app (𝟙_ X.Modules)) := by
    have m1 : (pullbackComp r q).hom.app E ≫ (pullback (r ≫ q)).map i =
        (pullback q ⋙ pullback r).map i ≫
          (pullbackComp r q).hom.app (𝟙_ X.Modules) :=
      ((pullbackComp r q).hom.naturality i).symm
    have m2 : (pullback r).map Φ ≫ (pullback q ⋙ pullback r).map i =
        (pullback r).map ((pullback a).map i) ≫
          (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) := by
      change (pullback r).map Φ ≫ (pullback r).map ((pullback q).map i) =
        (pullback r).map ((pullback a).map i) ≫
          (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)
      rw [← Functor.map_comp, hΦ', Functor.map_comp]
    have m3 : (pullbackComp r a).inv.app E ≫ (pullback a ⋙ pullback r).map i =
        (pullback (r ≫ a)).map i ≫ (pullbackComp r a).inv.app (𝟙_ X.Modules) :=
      ((pullbackComp r a).inv.naturality i).symm
    have m4 : (pullbackCongr hbq).hom.app E ≫ (pullback (r ≫ a)).map i =
        (pullback (b ≫ q)).map i ≫ (pullbackCongr hbq).hom.app (𝟙_ X.Modules) :=
      ((pullbackCongr hbq).hom.naturality i).symm
    have m5 : (pullbackComp b q).hom.app E ≫ (pullback (b ≫ q)).map i =
        (pullback q ⋙ pullback b).map i ≫
          (pullbackComp b q).hom.app (𝟙_ X.Modules) :=
      ((pullbackComp b q).hom.naturality i).symm
    have m6 : (pullback b).map Φ ≫ (pullback q ⋙ pullback b).map i =
        (pullback b).map ((pullback a).map i) ≫
          (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) := by
      change (pullback b).map Φ ≫ (pullback b).map ((pullback q).map i) =
        (pullback b).map ((pullback a).map i) ≫
          (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)
      rw [← Functor.map_comp, hΦ', Functor.map_comp]
    have m7 : (pullbackComp b a).inv.app E ≫ (pullback a ⋙ pullback b).map i =
        (pullback (b ≫ a)).map i ≫ (pullbackComp b a).inv.app (𝟙_ X.Modules) :=
      ((pullbackComp b a).inv.naturality i).symm
    have m8 : (pullbackCongr hma).hom.app E ≫ (pullback (b ≫ a)).map i =
        (pullback (m ≫ a)).map i ≫ (pullbackCongr hma).hom.app (𝟙_ X.Modules) :=
      ((pullbackCongr hma).hom.naturality i).symm
    calc ((pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
          (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
          (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
          (pullback r).map Φ ≫ (pullbackComp r q).hom.app E) ≫
          (pullback (r ≫ q)).map i
        = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
            (pullback r).map Φ ≫
            ((pullbackComp r q).hom.app E ≫ (pullback (r ≫ q)).map i) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
            (pullback r).map Φ ≫
            ((pullback q ⋙ pullback r).map i ≫
              (pullbackComp r q).hom.app (𝟙_ X.Modules)) := by
            rw [m1]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
            ((pullback r).map Φ ≫ (pullback q ⋙ pullback r).map i) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
            ((pullback r).map ((pullback a).map i) ≫
              (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m2]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫
            ((pullbackComp r a).inv.app E ≫ (pullback a ⋙ pullback r).map i) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]; rfl
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫
            ((pullback (r ≫ a)).map i ≫ (pullbackComp r a).inv.app (𝟙_ X.Modules)) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m3]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            ((pullbackCongr hbq).hom.app E ≫ (pullback (r ≫ a)).map i) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫ (pullbackComp b q).hom.app E ≫
            ((pullback (b ≫ q)).map i ≫ (pullbackCongr hbq).hom.app (𝟙_ X.Modules)) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m4]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫
            ((pullbackComp b q).hom.app E ≫ (pullback (b ≫ q)).map i) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            (pullback b).map Φ ≫
            ((pullback q ⋙ pullback b).map i ≫
              (pullbackComp b q).hom.app (𝟙_ X.Modules)) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m5]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            ((pullback b).map Φ ≫ (pullback q ⋙ pullback b).map i) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            ((pullback b).map ((pullback a).map i) ≫
              (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m6]
      _ = (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
            ((pullback a ⋙ pullback b).map i ≫
              (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv)) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := rfl
      _ = (pullbackCongr hma).hom.app E ≫
            ((pullbackComp b a).inv.app E ≫ (pullback a ⋙ pullback b).map i) ≫
            (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = (pullbackCongr hma).hom.app E ≫
            ((pullback (b ≫ a)).map i ≫ (pullbackComp b a).inv.app (𝟙_ X.Modules)) ≫
            (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m7]
      _ = ((pullbackCongr hma).hom.app E ≫ (pullback (b ≫ a)).map i) ≫
            (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
            (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            simp only [Category.assoc]
      _ = ((pullback (m ≫ a)).map i ≫ (pullbackCongr hma).hom.app (𝟙_ X.Modules)) ≫
            (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
            (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
            (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
            (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
            (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
            (pullbackComp r q).hom.app (𝟙_ X.Modules) := by
            rw [m8]
      _ = (pullback (m ≫ a)).map i ≫
            ((pullbackCongr hma).hom.app (𝟙_ X.Modules) ≫
              (pullbackComp b a).inv.app (𝟙_ X.Modules) ≫
              (pullback b).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
              (pullbackComp b q).hom.app (𝟙_ X.Modules) ≫
              (pullbackCongr hbq).hom.app (𝟙_ X.Modules) ≫
              (pullbackComp r a).inv.app (𝟙_ X.Modules) ≫
              (pullback r).map ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso q).inv) ≫
              (pullbackComp r q).hom.app (𝟙_ X.Modules)) := by
            rw [Category.assoc]
  haveI : Mono ((pullback (r ≫ q)).map i) := Functor.map_mono _ _
  apply (cancel_mono ((pullback (r ≫ q)).map i)).mp
  rw [hL, hR, key]

/-- Transporting the ideal sheaf inclusion along an equality of ideal sheaves. -/
private theorem eqToHom_sheafι {Z : Scheme} {A B : Z.IdealSheafData} (e : A = B) :
    eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ B.sheafι = A.sheafι := by
  induction e
  exact Category.id_comp _

/-- The pullback isomorphism between the invertible sheaves of two pulled-back ideal sheaves that
are equal: the pullback comparison `pullbackSheafHom` on both sides, composed with the congruence
of the ideal sheaves. -/
private noncomputable def pullbackIsoOfComapEq {W Z : Scheme} (a q : W ⟶ Z) [Flat a] [Flat q]
    {N : Z.IdealSheafData} (hN : N.IsEffectiveCartier) (h : N.comap a = N.comap q) :
    (pullback a).obj N.sheaf ≅ (pullback q).obj N.sheaf :=
  asIso (N.pullbackSheafHom a) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf h) ≪≫
    (asIso (N.pullbackSheafHom q)).symm

/-- The pullback isomorphism `pullbackIsoOfComapEq` is compatible with the ideal sheaf inclusions
and the unit isomorphisms of the structure sheaf. -/
private theorem pullbackIsoOfComapEq_compat {W Z : Scheme} (a q : W ⟶ Z) [Flat a] [Flat q]
    {N : Z.IdealSheafData} (hN : N.IsEffectiveCartier) (h : N.comap a = N.comap q) :
    (pullbackIsoOfComapEq a q hN h).hom ≫ (pullback q).map N.sheafι ≫
        (pullbackObjUnitIso q).hom =
      (pullback a).map N.sheafι ≫ (pullbackObjUnitIso a).hom := by
  have h1 : (asIso (N.pullbackSheafHom q)).inv ≫ (pullback q).map N.sheafι ≫
      (pullbackObjUnitIso q).hom = (N.comap q).sheafι := by
    rw [← N.pullbackSheafHom_sheafι q, ← Category.assoc]
    exact Eq.trans (congrArg (· ≫ (N.comap q).sheafι)
      (Iso.inv_hom_id (asIso (N.pullbackSheafHom q)))) (Category.id_comp _)
  have h2 : eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ (N.comap q).sheafι =
      (N.comap a).sheafι := eqToHom_sheafι h
  have h3 : N.pullbackSheafHom a ≫ (N.comap a).sheafι =
      (pullback a).map N.sheafι ≫ (pullbackObjUnitIso a).hom := N.pullbackSheafHom_sheafι a
  have hunf : (pullbackIsoOfComapEq a q hN h).hom =
      N.pullbackSheafHom a ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫
        (asIso (N.pullbackSheafHom q)).inv := by
    simp only [pullbackIsoOfComapEq, Iso.trans_hom]
    rfl
  rw [hunf]
  calc (N.pullbackSheafHom a ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫
        (asIso (N.pullbackSheafHom q)).inv) ≫ (pullback q).map N.sheafι ≫
        (pullbackObjUnitIso q).hom
      = N.pullbackSheafHom a ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫
          ((asIso (N.pullbackSheafHom q)).inv ≫ (pullback q).map N.sheafι ≫
            (pullbackObjUnitIso q).hom) := by
          simp only [Category.assoc]
    _ = N.pullbackSheafHom a ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫
          (N.comap q).sheafι := by rw [h1]
    _ = N.pullbackSheafHom a ≫ (N.comap a).sheafι := by rw [h2]
    _ = (pullback a).map N.sheafι ≫ (pullbackObjUnitIso a).hom := h3

/-- An invariant effective Cartier ideal sheaf on an action `γ` with flat action and projection
maps carries a linearization on its invertible sheaf, computed from the equality of pullbacks of
the ideal sheaves. -/
@[blueprint "HodgeAtoms.exists_linearization_of_invariant_ideal"]
theorem exists_linearization_of_invariant_ideal {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z : Scheme.{0}} (z : Z ⟶ S) [ModObj G (Over.mk z)]
    [IsLocallyNoetherian Z] {N : Z.IdealSheafData} (hN : N.IsEffectiveCartier)
    (h : N.comap (ModObj.smul (M := G) (X := Over.mk z)).left =
      N.comap (snd G (Over.mk z)).left) :
    Nonempty (CoherentLinearizationGeneral (G := G) z hN.toInvertibleSheaf.obj) := by
  rw [hN.toInvertibleSheaf_obj]
  obtain ⟨a, ha⟩ : ∃ a : (Over.forget S).obj (G ⊗ Over.mk z) ⟶ (Over.forget S).obj (Over.mk z),
      a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk z)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Over.forget S).obj (G ⊗ Over.mk z) ⟶ (Over.forget S).obj (Over.mk z),
      q = (Over.forget S).map (snd G (Over.mk z)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (Over.forget S).obj (Over.mk z) ⟶ (Over.forget S).obj (G ⊗ Over.mk z),
      u = (Over.forget S).map ((λ_ (Over.mk z)).inv ≫ (η[G] ▷ (Over.mk z))) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk z) ⟶
      (Over.forget S).obj (G ⊗ Over.mk z),
      m = (Over.forget S).map (μ[G] ▷ (Over.mk z)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk z) ⟶
      (Over.forget S).obj (G ⊗ Over.mk z),
      b = (Over.forget S).map
        ((α_ G G (Over.mk z)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk z))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk z) ⟶
      (Over.forget S).obj (G ⊗ Over.mk z),
      r = (Over.forget S).map ((α_ G G (Over.mk z)).hom ≫ snd G (G ⊗ (Over.mk z))) :=
    ⟨_, rfl⟩
  have hua : u ≫ a = 𝟙 ((Over.forget S).obj (Over.mk z)) := by
    rw [hu, ha, ← Functor.map_comp, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huq : u ≫ q = 𝟙 ((Over.forget S).obj (Over.mk z)) := by
    rw [hu, hq, ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hma : m ≫ a = b ≫ a := by
    rw [hm, ha, hb, ← Functor.map_comp, ← Functor.map_comp, ModObj.mul_smul_self, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [hb, hq, hr, ha, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  have hmq : m ≫ q = r ≫ q := by
    rw [hm, hq, hr, ← Functor.map_comp, ← Functor.map_comp, whiskerRight_snd, Category.assoc,
      associator_hom_snd_snd]
  -- flatness of the three morphisms
  have hsndz : Flat ((Over.forget S).map (snd G (Over.mk z))) := by
    change Flat (CategoryTheory.Limits.pullback.snd G.hom (Over.mk z).hom)
    infer_instance
  have hFq : Flat q := by rw [hq]; exact hsndz
  have hFa : Flat a := by
    rw [ha]
    have hiso : IsIso (lift (fst G (Over.mk z)) γ[G, Over.mk z]) := by
      refine ⟨lift (fst G (Over.mk z)) ((fst G (Over.mk z))⁻¹ • snd G (Over.mk z)), ?_, ?_⟩
      · have hh : γ[G, Over.mk z] = fst G (Over.mk z) • snd G (Over.mk z) := by
          simp [Hom.smul_def]
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [ModObj.comp_smul, GrpObj.comp_inv, hh, smul_smul]
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · have hh : γ[G, Over.mk z] = fst G (Over.mk z) • snd G (Over.mk z) := by
            simp [Hom.smul_def]
          rw [Category.assoc, lift_snd, hh]
          simp [ModObj.comp_smul, smul_smul]
    have hcomp : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk z)) =
        (Over.forget S).map (lift (fst G (Over.mk z)) γ[G, Over.mk z]) ≫
          (Over.forget S).map (snd G (Over.mk z)) := by
      rw [← Functor.map_comp]
      congr 1
      exact (lift_snd (fst G (Over.mk z)) γ[G, Over.mk z]).symm
    rw [hcomp]
    haveI : Flat ((Over.forget S).map (lift (fst G (Over.mk z)) γ[G, Over.mk z])) := inferInstance
    haveI : Flat ((Over.forget S).map (snd G (Over.mk z))) := hsndz
    exact Flat.comp _ _
  have hFr : Flat r := by
    rw [hr, Functor.map_comp]
    have hsnd : Flat ((Over.forget S).map (snd G (G ⊗ Over.mk z))) := by
      change Flat (CategoryTheory.Limits.pullback.snd G.hom (G ⊗ Over.mk z).hom)
      infer_instance
    haveI : Flat ((Over.forget S).map ((α_ G G (Over.mk z)).hom)) := inferInstance
    haveI : Flat ((Over.forget S).map (snd G (G ⊗ Over.mk z))) := hsnd
    exact Flat.comp _ _
  haveI : Flat a := hFa
  haveI : Flat q := hFq
  haveI : Flat r := hFr
  -- the equality of comaps
  have hcomap : N.comap a = N.comap q := by
    rw [ha, hq]
    exact h
  -- the pullback isomorphism and its compatibility with the ideal sheaf inclusion
  let Φ := pullbackIsoOfComapEq a q hN hcomap
  have hΦ : Φ.hom ≫ (pullback q).map N.sheafι ≫ (pullbackObjUnitIso q).hom =
      (pullback a).map N.sheafι ≫ (pullbackObjUnitIso a).hom :=
    pullbackIsoOfComapEq_compat a q hN hcomap
  -- the unit and cocycle laws
  have hunit : (pullbackId ((Over.forget S).obj (Over.mk z))).inv.app N.sheaf ≫
      (pullbackCongr hua.symm).hom.app N.sheaf ≫
      (pullbackComp u a).inv.app N.sheaf ≫ (pullback u).map Φ.hom ≫
      (pullbackComp u q).hom.app N.sheaf ≫ (pullbackCongr huq).hom.app N.sheaf ≫
      (pullbackId ((Over.forget S).obj (Over.mk z))).hom.app N.sheaf = 𝟙 N.sheaf :=
    unit_law_of_compat a q u hua huq N.sheafι Φ.hom hΦ
  have hcocycle : (pullbackComp m a).inv.app N.sheaf ≫ (pullback m).map Φ.hom ≫
      (pullbackComp m q).hom.app N.sheaf ≫ (pullbackCongr hmq).hom.app N.sheaf =
      (pullbackCongr hma).hom.app N.sheaf ≫ (pullbackComp b a).inv.app N.sheaf ≫
      (pullback b).map Φ.hom ≫ (pullbackComp b q).hom.app N.sheaf ≫
      (pullbackCongr hbq).hom.app N.sheaf ≫ (pullbackComp r a).inv.app N.sheaf ≫
      (pullback r).map Φ.hom ≫ (pullbackComp r q).hom.app N.sheaf :=
    cocycle_law_of_compat (Φ := Φ.hom) hma hbq hmq N.sheafι hΦ
  -- coherence and assembly
  have hcoh : SheafOfModules.IsCoherent N.sheaf := by
    haveI h : TauCeti.SheafOfModules.IsInvertible (R := Z.ringCatSheaf) N.sheaf := by
      rw [← hN.toInvertibleSheaf_obj]
      exact hN.toInvertibleSheaf.property
    exact invertibleOkaCoherent N.sheaf
  obtain ⟨lin, -⟩ := CoherentLinearizationGeneral.exists_of_laws (G := G) z ha hq hu hm hb hr
    hua huq hma hbq hmq hcoh Φ hunit hcocycle
  exact ⟨lin⟩


end HodgeAtoms
