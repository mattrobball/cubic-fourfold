module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `relativeCechSquarePoint` in the point, inner form: the explicit
square points of two level points `y₁, y₂` are isomorphic when `y₁, y₂` are, by the
first-component map under the square's source map and the second-component maps under
the atlas map, so the first component of the isomorphism is that source map applied to
the first component of the given isomorphism, and likewise for the inverse. -/
@[blueprint "relative_dm_cotangent_level_coherent_map_point"]
theorem relativeDmCotangent_levelCoherent_mapPoint {W : Scheme.{u}ᵒᵖ} {I : Type}
    {F G F' G' H H' : SchPseudofunctor.{u}}
    {φ : F ⟶ G} {φ' : F' ⟶ G'} {ψ : G' ⟶ G} {ψ' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : ψ' ≫ φ ≅ φ' ≫ ψ) (eb : b ≫ t ≅ t' ≫ ψ)
    {y₁ y₂ : (relativeCechLevel.{u + 1, u, u, u + 1} I φ' t').obj ⟨W⟩}
    (α : y₁ ≅ y₂) :
      let E1 : (relativeCechLevel.{u + 1, u, u, u + 1} I φ t).obj ⟨W⟩ :=
    let θ (i : I) :
        (φ.app ⟨W⟩).toFunctor.obj ((ψ'.app ⟨W⟩).toFunctor.obj y₁.fst) ≅
          (t.app ⟨W⟩).toFunctor.obj ((b.app ⟨W⟩).toFunctor.obj (y₁.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)).app y₁.fst ≪≫
        (ψ.app ⟨W⟩).toFunctor.mapIso
          ⟨y₁.iso.hom i, y₁.iso.inv i, congrFun y₁.iso.hom_inv_id i,
            congrFun y₁.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)).app
          (y₁.snd i)).symm
    ⟨(ψ'.app ⟨W⟩).toFunctor.obj y₁.fst,
      fun i => ((b.app ⟨W⟩).toFunctor.obj (y₁.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩;
      let E2 : (relativeCechLevel.{u + 1, u, u, u + 1} I φ t).obj ⟨W⟩ :=
    let θ (i : I) :
        (φ.app ⟨W⟩).toFunctor.obj ((ψ'.app ⟨W⟩).toFunctor.obj y₂.fst) ≅
          (t.app ⟨W⟩).toFunctor.obj ((b.app ⟨W⟩).toFunctor.obj (y₂.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)).app y₂.fst ≪≫
        (ψ.app ⟨W⟩).toFunctor.mapIso
          ⟨y₂.iso.hom i, y₂.iso.inv i, congrFun y₂.iso.hom_inv_id i,
            congrFun y₂.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)).app
          (y₂.snd i)).symm
    ⟨(ψ'.app ⟨W⟩).toFunctor.obj y₂.fst,
      fun i => ((b.app ⟨W⟩).toFunctor.obj (y₂.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩;
    ∃ Δ' : E1 ≅ E2,
      Δ'.hom.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ∧
        Δ'.inv.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.inv.fst) := by
  intro E1 E2
  obtain ⟨Δ', hΔ'h, hΔ'i⟩ : ∃ Δ' : E1 ≅ E2,
      Δ'.hom.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ∧
        Δ'.inv.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.inv.fst) := by
    let αL : y₁.fst ≅ y₂.fst :=
      ⟨α.hom.fst, α.inv.fst, congrArg CategoricalPullback.Hom.fst α.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst α.inv_hom_id⟩
    let αR : y₁.snd ≅ y₂.snd :=
      ⟨α.hom.snd, α.inv.snd, congrArg CategoricalPullback.Hom.snd α.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd α.inv_hom_id⟩
    refine ⟨CategoricalPullback.mkIso ((ψ'.app ⟨W⟩).toFunctor.mapIso αL)
      ⟨fun i => (b.app ⟨W⟩).toFunctor.map (αR.hom i),
       fun i => (b.app ⟨W⟩).toFunctor.map (αR.inv i),
       funext fun i => by
         change (b.app ⟨W⟩).toFunctor.map (αR.hom i) ≫
           (b.app ⟨W⟩).toFunctor.map (αR.inv i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.hom_inv_id i)).trans
           ((b.app ⟨W⟩).toFunctor.map_id _),
       funext fun i => by
         change (b.app ⟨W⟩).toFunctor.map (αR.inv i) ≫
           (b.app ⟨W⟩).toFunctor.map (αR.hom i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.inv_hom_id i)).trans
           ((b.app ⟨W⟩).toFunctor.map_id _)⟩ ?_,
      ?_, ?_⟩
    · dsimp only [E1, E2]
      funext i
      let cW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)
      let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)
      have hnatC := cW.hom.naturality α.hom.fst
      have hnatE := eW.inv.naturality (α.hom.snd i)
      have hwα : (φ'.app ⟨W⟩).toFunctor.map α.hom.fst ≫ y₂.iso.hom i =
          y₁.iso.hom i ≫ (t'.app ⟨W⟩).toFunctor.map (α.hom.snd i) := congrFun α.hom.w i
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (φ.app ⟨W⟩).toFunctor.map ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
          (cW.hom.app y₂.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i) ≫
            eW.inv.app (y₂.snd i)) =
        (cW.hom.app y₁.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫
          eW.inv.app (y₁.snd i)) ≫
          (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
      rw [← Category.assoc]
      erw [hnatC]
      rw [Category.assoc, Category.assoc]
      apply congrArg (cW.hom.app y₁.fst ≫ ·)
      rw [← Category.assoc]
      change ((ψ.app ⟨W⟩).toFunctor.map ((φ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
          (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i)) ≫ eW.inv.app (y₂.snd i) =
        ((ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
          (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
      rw [← Functor.map_comp, hwα, Functor.map_comp, Category.assoc]
      erw [hnatE]
      rw [Category.assoc]
      rfl
    · simp only [CategoricalPullback.mkIso_hom_fst]
      rfl
    · simp only [CategoricalPullback.mkIso_inv_fst]
      rfl
  exact ⟨Δ', hΔ'h, hΔ'i⟩

end HodgeAtoms.Stack
