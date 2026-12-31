module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSecond
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardFibreTransport

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardOverScheme {N X Z : StackInGroupoids.{0}} {U : Scheme.{0}}
    (p : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    (d : StackInGroupoids.Hom Z (schemeStack U))
    {M D : Type*} [Category* M] [Category* D] {r : M ⥤ D} {q : D}
    (G : Z.toSchPseudofunctor.CoGrothendieck ⥤ CostructuredArrow r q) [G.IsEquivalence]
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ M) [n.IsEquivalence]
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [b.IsEquivalence]
    (s : n ⋙ r ≅ map p ⋙ b) (B : D ⥤ Scheme.{0})
    (θ : b ⋙ B ≅ forget X.toSchPseudofunctor)
    (z : G ⋙ CostructuredArrow.proj r q ⋙ r ⋙ B ≅ forget Z.toSchPseudofunctor) :
    let a : n ⋙ r ⋙ B ≅ forget N.toSchPseudofunctor :=
      Functor.isoWhiskerRight s B ≪≫ Functor.isoWhiskerLeft (map p) θ
    let t : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} p u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} p u)
    ∀ i : b.obj ((map u).obj t) ≅ q,
    (∀ x, z.inv.app x ≫ B.map (G.obj x).hom ≫ B.map i.inv ≫ θ.hom.app ((map u).obj t) =
      ((map d).obj x).fiber.down.as) →
    ∃ φ : StackInGroupoids.Hom Z (twoFibreProductStack p u), φ.IsFiberwiseEquiv ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p u ≅ d) ∧
      ∃ α : map φ ⋙ L ⋙ n ≅ G ⋙ CostructuredArrow.proj r q,
        ∀ x, let y := (map φ).obj x
             (∀ f : R.obj y ⟶ t, r.map (α.hom.app x) ≫ (G.obj x).hom =
               s.hom.app (L.obj y) ≫ b.map
                 ((ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ i.hom) ∧
             B.map (r.map (α.inv.app x)) ≫ a.hom.app (L.obj y) = z.hom.app x := by
  intro a t L R i hg
  obtain ⟨φ, hf, α, hα⟩ := chartForwardFibreTransport (Z := Z) p u G n b s B a z i
  refine ⟨φ, hf, ?_, α, hα⟩
  apply chartForwardSecondProjection p u d φ b B θ i
    (fun x => r.obj (G.obj x).left) (fun x => (G.obj x).hom) (fun x => z.app x) hg
  intro x
  let y := (map φ).obj x
  let v := s.hom.app (L.obj y)
  refine ⟨r.map (α.inv.app x) ≫ v, fun f => ?_, ?_⟩
  · have h := (hα x).1 f
    dsimp only [v]
    rw [Category.assoc, ← h, ← r.map_comp_assoc, α.inv_hom_id_app]
    erw [r.map_id, Category.id_comp]
  · rw [Functor.map_comp, Category.assoc]
    exact (hα x).2

end HodgeAtoms.Stack.CotangentLocal
