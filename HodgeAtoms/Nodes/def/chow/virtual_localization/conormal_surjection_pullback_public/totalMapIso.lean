module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- **Maps into a total space.** Two maps into the total space of `E` are 2-isomorphic if their
composites with the projection are 2-isomorphic and the pullbacks of the universal section correspond
under that 2-isomorphism. -/
@[blueprint "vector_bundle_total_space_map_ext"]
theorem exists_iso_of_bundleTotal_universal_eq {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (a b : StackInGroupoids.Hom Y V.total)
    (θ : Pseudofunctor.CoGrothendieck.map a ⋙ Pseudofunctor.CoGrothendieck.map V.proj ≅
      Pseudofunctor.CoGrothendieck.map b ⋙ Pseudofunctor.CoGrothendieck.map V.proj)
    (hθ : ∀ y, (θ.hom.app y).base = 𝟙 _)
    (h : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map a).obj y)) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (θ.hom.app y).op
          (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map b).obj y)))) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := V.total.toSchPseudofunctor)) a b) := by
  have hrep := V.represents
  rw [sectionElementsPrecomp_def] at hrep
  let Q : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).Elements :=
    { obj := fun y => (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).elementsMk
        ((Pseudofunctor.CoGrothendieck.map V.proj).op.obj y) (V.universal.1 y)
      map := fun f => Functor.Elements.homMk ((Pseudofunctor.CoGrothendieck.map V.proj).op.map f)
        (V.universal.2 f) }
  have : Q.IsEquivalence := hrep
  have hfaithful : ∀ {s t : V.total.toSchPseudofunctor.CoGrothendieck} (k l : s ⟶ t),
      (Pseudofunctor.CoGrothendieck.map V.proj).map k =
        (Pseudofunctor.CoGrothendieck.map V.proj).map l → k = l := by
    intro s t k l hkl
    have : Q.map k.op = Q.map l.op :=
      Functor.Elements.Hom.ext (congrArg Quiver.Hom.op hkl)
    exact Quiver.Hom.op_inj (Q.map_injective this)
  have hfull : ∀ (s t : V.total.toSchPseudofunctor.CoGrothendieck)
      (e : (Pseudofunctor.CoGrothendieck.map V.proj).obj s ⟶
        (Pseudofunctor.CoGrothendieck.map V.proj).obj t)
      (_ : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map e.op
        (V.universal.1 (op t)) = V.universal.1 (op s)),
      ∃ k : s ⟶ t, (Pseudofunctor.CoGrothendieck.map V.proj).map k = e := by
    intro s t e he
    let G : Q.obj (op t) ⟶ Q.obj (op s) := Functor.Elements.homMk e.op he
    obtain ⟨k, hk⟩ := Q.map_surjective G
    exact ⟨k.unop, congrArg (fun m => m.hom.unop) hk⟩
  have hex : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      ∃ k : (Pseudofunctor.CoGrothendieck.map a).obj y ⟶
          (Pseudofunctor.CoGrothendieck.map b).obj y,
        (Pseudofunctor.CoGrothendieck.map V.proj).map k = θ.hom.app y :=
    fun y => hfull _ _ (θ.hom.app y) (h y).symm
  have hex' : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      ∃ k : (Pseudofunctor.CoGrothendieck.map b).obj y ⟶
          (Pseudofunctor.CoGrothendieck.map a).obj y,
        (Pseudofunctor.CoGrothendieck.map V.proj).map k = θ.inv.app y := by
    intro y
    refine hfull _ _ (θ.inv.app y) ?_
    rw [h y]
    have hcomp : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (θ.inv.app y).op
          ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (θ.hom.app y).op
            (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map b).obj y)))) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((θ.inv.app y) ≫ (θ.hom.app y)).op
          (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map b).obj y))) := by
      rw [op_comp, Functor.map_comp]
      rfl
    have hid : θ.inv.app y ≫ θ.hom.app y = 𝟙 _ := θ.inv_hom_id_app y
    rw [hcomp, hid, op_id, CategoryTheory.Functor.map_id]
    rfl
  choose κ hκ using hex
  choose κ' hκ' using hex'
  have h₁ : ∀ y, κ y ≫ κ' y = 𝟙 _ := fun y => hfaithful _ _ (by
    rw [CategoryTheory.Functor.map_comp, hκ, hκ', CategoryTheory.Functor.map_id]
    exact θ.hom_inv_id_app y)
  have h₂ : ∀ y, κ' y ≫ κ y = 𝟙 _ := fun y => hfaithful _ _ (by
    rw [CategoryTheory.Functor.map_comp, hκ, hκ', CategoryTheory.Functor.map_id]
    exact θ.inv_hom_id_app y)
  let η : Pseudofunctor.CoGrothendieck.map a ≅ Pseudofunctor.CoGrothendieck.map b :=
    NatIso.ofComponents (fun y => ⟨κ y, κ' y, h₁ y, h₂ y⟩) fun {y y'} g => hfaithful _ _ (by
      change (Pseudofunctor.CoGrothendieck.map V.proj).map
          ((Pseudofunctor.CoGrothendieck.map a).map g ≫ κ y') =
        (Pseudofunctor.CoGrothendieck.map V.proj).map
          (κ y ≫ (Pseudofunctor.CoGrothendieck.map b).map g)
      rw [Functor.map_comp, Functor.map_comp, hκ, hκ]
      exact θ.hom.naturality g)
  refine strongTransIso_of_mapIso a b η fun y => ?_
  have hb : ((Pseudofunctor.CoGrothendieck.map V.proj).map (κ y)).base = 𝟙 _ := by
    rw [hκ]
    exact hθ y
  exact hb

end HodgeAtoms.Stack
