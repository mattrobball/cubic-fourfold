module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_level_coherent_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_level_coherent_pasting

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `relativeCechSquarePoint` in the point, inner form: the explicit
square points of two level points `y₁, y₂` are isomorphic when `y₁, y₂` are, by the
first-component map under the square's source map and the second-component maps under
the atlas map, so the first component of the isomorphism is that source map applied to
the first component of the given isomorphism, the second components are the atlas map
applied to the second components of the given isomorphism, and likewise for the inverse. -/
private theorem etaleLevelCoherentMapPoint {W : Scheme.{u}ᵒᵖ} {I : Type}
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
        Δ'.inv.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.inv.fst) ∧
        Δ'.hom.snd = (fun i => (b.app ⟨W⟩).toFunctor.map (α.hom.snd i)) ∧
        Δ'.inv.snd = (fun i => (b.app ⟨W⟩).toFunctor.map (α.inv.snd i)) := by
  intro E1 E2
  obtain ⟨Δ', hΔ'h, hΔ'i, hΔ'hs, hΔ'is⟩ : ∃ Δ' : E1 ≅ E2,
      Δ'.hom.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ∧
        Δ'.inv.fst = ((ψ'.app ⟨W⟩).toFunctor.map α.inv.fst) ∧
        Δ'.hom.snd = (fun i => (b.app ⟨W⟩).toFunctor.map (α.hom.snd i)) ∧
        Δ'.inv.snd = (fun i => (b.app ⟨W⟩).toFunctor.map (α.inv.snd i)) := by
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
      ?_, ?_, ?_, ?_⟩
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
    · simp only [CategoricalPullback.mkIso_hom_snd]
      rfl
    · simp only [CategoricalPullback.mkIso_inv_snd]
      rfl
  exact ⟨Δ', hΔ'h, hΔ'i, hΔ'hs, hΔ'is⟩

set_option backward.isDefEq.respectTransparency false in
/-- Forward point equation for `relative_dm_cotangent_etale_level_coherent`: at a test
scheme `W`, a point `x` of the primed source model and a level square `hw`, for the
four explicit point comparisons `κP, κA, κB, κQ` of the source and chart squares, the
first projection of the transport of points along `hw` equals `κA` first component,
then `f` applied to `κP` first component, then the stack square component at the first
component of `zB`, then `v` applied to `κB` inverse first component, then `κQ` inverse
first component. The composite of the four comparisons through the mapped comparisons
and the coherence witness of `P` is an endomorphism in the thin Čech fibre, so its
first component is the transport. -/
private theorem etaleLevelCoherentForward
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let hIdS := stackIdentity_isRepresentable S
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
      hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
    ∀ {W : Scheme.{u}ᵒᵖ}
      (x : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source n).1.1.obj.obj W)
      (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let zB := (((relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY
          B.source n).1.2).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
      let Lp := (((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
          A.source n).1.2).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩
      let Ld' := (((relativeCechAlgebraicSpaceModels hS idS hIdS
          B.base n).1.2).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(d'.app n).hom.app W x⟩⟩
      let Ld_p := (((relativeCechAlgebraicSpaceModels hS idS hIdS
          A.base n).1.2).inv.app ⟨W⟩).toFunctor.obj
        ⟨⟨(d.app n).hom.app W ((p.app n).hom.app W x)⟩⟩
      let Lq := (((relativeCechAlgebraicSpaceModels hS idS hIdS
          A.base n).1.2).inv.app ⟨W⟩).toFunctor.obj
        ⟨⟨(q.app n).hom.app W ((d'.app n).hom.app W x)⟩⟩
      let hptx : (d.app n).hom.app W ((p.app n).hom.app W x) =
          (q.app n).hom.app W ((d'.app n).hom.app W x) :=
        congrFun (congrArg (fun α => α.app W) (congrArg InducedCategory.Hom.hom hw)) x
      let hptEq : Ld_p = Lq :=
        congrArg (fun t => (((relativeCechAlgebraicSpaceModels hS idS hIdS
          A.base n).1.2).inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩) hptx
      let EP : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨W⟩ :=
      (let θ (i : (Fin (n.unop.len + 1))) :
          ((Pseudofunctor.StrongTrans.id (F := X.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj
            ((g.app ⟨W⟩).toFunctor.obj zB.fst) ≅
            (A.source.map.app ⟨W⟩).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)).app ⟨W⟩).toFunctor.obj
                (zB.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellX ⟨W⟩)).app zB.fst ≪≫
          (g.app ⟨W⟩).toFunctor.mapIso
            ⟨zB.iso.hom i, zB.iso.inv i, congrFun zB.iso.hom_inv_id i,
              congrFun zB.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app
            (zB.snd i)).symm
      ⟨(g.app ⟨W⟩).toFunctor.obj zB.fst,
        fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)).app ⟨W⟩).toFunctor.obj
          (zB.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let EA : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨W⟩ :=
      (let θ (i : (Fin (n.unop.len + 1))) :
          ((Pseudofunctor.StrongTrans.id (F := S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj
            ((f.app ⟨W⟩).toFunctor.obj Lp.fst) ≅
            (A.base.map.app ⟨W⟩).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.obj
                (Lp.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).app Lp.fst ≪≫
          (f.app ⟨W⟩).toFunctor.mapIso
            ⟨Lp.iso.hom i, Lp.iso.inv i, congrFun Lp.iso.hom_inv_id i,
              congrFun Lp.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app
            (Lp.snd i)).symm
      ⟨(f.app ⟨W⟩).toFunctor.obj Lp.fst,
        fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.obj
          (Lp.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let EB : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S.toSchPseudofunctor) B.base.map).obj ⟨W⟩ :=
      (let θ (i : (Fin (n.unop.len + 1))) :
          ((Pseudofunctor.StrongTrans.id (F := S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj
            (((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst) ≅
            (B.base.map.app ⟨W⟩).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map B.chartMap)).app ⟨W⟩).toFunctor.obj
                (zB.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF' ⟨W⟩)).app zB.fst ≪≫
          ((g.vcomp f).app ⟨W⟩).toFunctor.mapIso
            ⟨zB.iso.hom i, zB.iso.inv i, congrFun zB.iso.hom_inv_id i,
              congrFun zB.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp B.chartComm ⟨W⟩)).app
            (zB.snd i)).symm
      ⟨((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst,
        fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map B.chartMap)).app ⟨W⟩).toFunctor.obj
          (zB.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let EQ : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨W⟩ :=
      (let θ (i : (Fin (n.unop.len + 1))) :
          ((Pseudofunctor.StrongTrans.id (F := S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj
            (((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj Ld'.fst) ≅
            (A.base.map.app ⟨W⟩).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)).app ⟨W⟩).toFunctor.obj
                (Ld'.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellS ⟨W⟩)).app Ld'.fst ≪≫
          ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.mapIso
            ⟨Ld'.iso.hom i, Ld'.iso.inv i, congrFun Ld'.iso.hom_inv_id i,
              congrFun Ld'.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.baseComm ⟨W⟩)).app
            (Ld'.snd i)).symm
      ⟨((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj Ld'.fst,
        fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)).app ⟨W⟩).toFunctor.obj
          (Ld'.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      ∀ {κP : Lp ≅ EP}
        {κA : Ld_p ≅ EA}
        {κB : Ld' ≅ EB}
        {κQ : Lq ≅ EQ},
        eqToHom (congrArg CategoricalPullback.fst hptEq) =
          κA.hom.fst ≫ (f.app ⟨W⟩).toFunctor.map κP.hom.fst ≫
            (eqToHom (rfl : (f.app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj zB.fst) =
              (((g ≫ f) : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj zB.fst) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm ⟨W⟩)).app
              zB.fst).hom ≫
            eqToHom (rfl : ((((g.vcomp f) ≫ (𝟙 S.toSchPseudofunctor)) : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj zB.fst =
              ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj (((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst))) ≫
            ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map κB.inv.fst ≫ κQ.inv.fst := by
  intro idX idY idS hIdX hIdY hIdS cellX cellS cellF cellF'
    p q d d' W x hw zB Lp Ld' Ld_p Lq hptx hptEq EP EA EB EQ κP κA κB κQ
  obtain ⟨ΔP', hΔP'h, -, -, -⟩ := etaleLevelCoherentMapPoint cellF A.chartComm κP
  obtain ⟨ΔQ', -, hΔQ'i, -, -⟩ := etaleLevelCoherentMapPoint cellS P.baseComm κB
  obtain ⟨Δhpt', hΔhpt'h⟩ := relativeDmCotangent_levelCoherent_pointIso P zB
  have hEndo : ∀ {ℓ1 ℓ2 : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨W⟩} (μ : ℓ1 ⟶ ℓ2) (h : ℓ1 = ℓ2),
      μ.fst = eqToHom (congrArg CategoricalPullback.fst h) := by
    intro ℓ1 ℓ2 μ h
    subst h
    have hw0 : μ.fst ≫ ℓ1.iso.hom 0 = ℓ1.iso.hom 0 := by
      have hw := congrFun μ.w 0
      haveI : Subsingleton (ℓ1.snd 0 ⟶ ℓ1.snd 0) :=
        ⟨fun a b => by cases a; cases b; rfl⟩
      have hsnd : μ.snd 0 = 𝟙 _ := Subsingleton.elim _ _
      change μ.fst ≫ ℓ1.iso.hom 0 =
        ℓ1.iso.hom 0 ≫ (A.base.map.app ⟨W⟩).toFunctor.map (μ.snd 0) at hw
      rw [hsnd, CategoryTheory.Functor.map_id] at hw
      erw [Category.comp_id] at hw
      exact hw
    show μ.fst = 𝟙 ℓ1.fst
    rw [← cancel_mono (ℓ1.iso.hom 0), Category.id_comp]
    exact hw0
  let Δtot : Ld_p ≅ Lq := κA ≪≫ ΔP' ≪≫ Δhpt' ≪≫ ΔQ'.symm ≪≫ κQ.symm
  have htot : Δtot.hom.fst = eqToHom (congrArg CategoricalPullback.fst hptEq) :=
    hEndo Δtot.hom hptEq
  have hexp : Δtot.hom.fst =
      κA.hom.fst ≫ ΔP'.hom.fst ≫ Δhpt'.hom.fst ≫ ΔQ'.inv.fst ≫ κQ.inv.fst := rfl
  rw [← htot, hexp, hΔP'h, hΔQ'i, hΔhpt'h]

set_option backward.isDefEq.respectTransparency false in
/-- Four-cell identity for `relative_dm_cotangent_etale_level_coherent`: the composite
through the inverse source augmentation cell of `P`, the inverse chart cell of `A`, the
level square cell `δ` whiskered by `π`, and the base cell of `P` equals `ρA.hom` precomposed
with the inverse of the graph `ach` first-projection identification, all with associators. -/
private theorem etaleLevelCoherentFourCell
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let hIdS := stackIdentity_isRepresentable S
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
      hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hS idS hIdS B.base n
    let cellB := relativeCechSquareSourceAugmentationCell hS hY.isAlgebraicStack
      idS idY hIdS hIdY (g.vcomp f) (g.vcomp f) cellF'
      B.base B.source B.chartMap B.chartComm n
    let cellA := relativeCechSquareSourceAugmentationCell hS hX.isAlgebraicStack
      idS idX hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
    let cellQ := relativeCechSquareSourceAugmentationCell hS hS
      idS idS hIdS hIdS (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm n
    let ach := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
      g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let gp_ := ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
      (𝟙 S.toSchPseudofunctor)
    let ρA : (relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n ≫
        gp_) ≫ f ≅
        HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom ≫ (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ gp_ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
            g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
          (𝟙 S.toSchPseudofunctor)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ (g.vcomp f)
        (𝟙 S.toSchPseudofunctor)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm
        (𝟙 S.toSchPseudofunctor) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ π'
        (𝟙 S.toSchPseudofunctor)
    let β := relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n
    let αAug := relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n
    let cellP : HodgeAtoms.Stack.ofPresheafHom (p.app n).hom ≫ αAug ≅ β ≫ g :=
      relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm n
    let pH := HodgeAtoms.Stack.ofPresheafHom (p.app n).hom
    let dH := HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
    let d'H := HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let qH := HodgeAtoms.Stack.ofPresheafHom (q.app n).hom
    ∀ (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let δ : (pH ≫ dH) ≅ (d'H ≫ qH) :=
        Pseudofunctor.ofPresheafMapCompIsoOfEq (congrArg InducedCategory.Hom.hom hw)
      Bicategory.whiskerRight (B := SchPseudofunctor.{u}) cellP.inv f ≫
        (α_ pH αAug f).hom ≫ pH ◁ cellA.inv ≫ (α_ pH dH π).inv ≫
          δ.hom ▷ π ≫ (α_ d'H qH π).hom ≫ d'H ◁ cellQ.hom =
        (β ◁ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f
            (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
            (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).inv) ▷ f ≫
          ρA.hom := by
  intro idX idY idS hIdX hIdY hIdS cellX cellS cellF cellF'
    p q d d' π π' cellB cellA cellQ ach gp_ ρA β αAug cellP pH dH d'H qH hw δ
  have hρA' : ρA =
      Bicategory.associator (B := SchPseudofunctor.{u}) β gp_ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (𝟙 S.toSchPseudofunctor)) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
            g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
          (𝟙 S.toSchPseudofunctor)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) β (g.vcomp f)
        (𝟙 S.toSchPseudofunctor)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm
        (𝟙 S.toSchPseudofunctor) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) d'H π' (𝟙 S.toSchPseudofunctor) :=
    rfl
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro ⟨W⟩
  ext ⟨⟨x⟩⟩
  have hcompapp : ∀ {F G : SchPseudofunctor.{u}} {f g h : F ⟶ G}
      (η : f ⟶ g) (μ : g ⟶ h) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y₀ : F.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫
          ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F G f g h η μ S₀ y₀
    rfl
  have hWRm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : F ⟶ G} (η : f ⟶ g) (φ : G ⟶ Y)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F G Y f g η φ S₀ y₀
    rfl
  have hWLm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : G ⟶ Y} (φ : F ⟶ G) (η : f ⟶ g)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F G Y f g φ η S₀ y₀
    rfl
  have hAssocComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  have hAssocInvComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  conv_lhs =>
    rw [hcompapp, hcompapp, hcompapp, hcompapp, hcompapp, hcompapp,
      hWRm, hWLm, hAssocComp, hAssocInvComp, hWRm, hAssocComp, hWLm]
  have hρAcomp : ((ρA.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)).hom.as.app ⟨W⟩).toNatTrans.app
          ((ach.app ⟨W⟩).toFunctor.obj ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
        ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
            g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).hom.as.app ⟨W⟩).toNatTrans.app
            ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
        ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map ((cellB.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) := by
    rw [hρA']
    conv_lhs =>
      rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom, Iso.trans_hom,
        Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
        hcompapp, hcompapp, hcompapp, hcompapp, hcompapp, hWLm, hWLm, hcompapp, hcompapp,
        hWLm, hAssocComp, hAssocComp, hAssocComp, hAssocInvComp, hAssocInvComp, hWRm, hWRm]
    erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      Category.id_comp]
  conv_rhs =>
    rw [hcompapp]
  erw [hρAcomp]
  have hliftFstInv : (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).inv.as.app
        ⟨W⟩).toNatTrans.app ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) = 𝟙 _ := rfl
  conv_rhs =>
    rw [hWRm, hWLm]
  have hliftFstInv2 : (f.app ⟨W⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f
          (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).inv.as.app
          ⟨W⟩).toNatTrans.app ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) = 𝟙 _ := by
    rw [hliftFstInv]
    exact CategoryTheory.Functor.map_id _ _
  rw [hliftFstInv2, Category.id_comp]
  let zB := (((relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  let Lp := (((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨(p.app n).hom.app W x⟩⟩
  let Ld' := (((relativeCechAlgebraicSpaceModels hS idS hIdS B.base n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨(d'.app n).hom.app W x⟩⟩
  let Ld_p := (((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨(d.app n).hom.app W ((p.app n).hom.app W x)⟩⟩
  let Lq := (((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.2).inv.app
    ⟨W⟩).toFunctor.obj ⟨⟨(q.app n).hom.app W ((d'.app n).hom.app W x)⟩⟩
  obtain ⟨_, vp⟩ := relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack
    hY.isAlgebraicStack idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap
    P.sourceComm
  rw [relativeCechSquareHasPoints_iff] at vp
  obtain ⟨_, vd⟩ := relativeCechSquareSourceMap_hasPoints hS hX.isAlgebraicStack
    idS idX hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  rw [relativeCechSquareHasPoints_iff] at vd
  obtain ⟨_, vd'⟩ := relativeCechSquareSourceMap_hasPoints hS hY.isAlgebraicStack
    idS idY hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source
    B.chartMap B.chartComm
  rw [relativeCechSquareHasPoints_iff] at vd'
  obtain ⟨_, vq⟩ := relativeCechSquareSourceMap_hasPoints hS hS
    idS idS hIdS hIdS (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS A.base B.base P.baseMap P.baseComm
  rw [relativeCechSquareHasPoints_iff] at vq
  let I := Fin (n.unop.len + 1)
  let κP0 := ((vp n W).1 x).some
  let κA0 := ((vd n W).1 ((p.app n).hom.app W x)).some
  let κB0 := ((vd' n W).1 x).some
  let κQ0 := ((vq n W).1 ((d'.app n).hom.app W x)).some
  let κP := κP0 ≪≫ eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} cellX
    P.sourceComm I ⟨W⟩ zB)
  let κA := κA0 ≪≫ eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} cellF
    A.chartComm I ⟨W⟩ Lp)
  let κB := κB0 ≪≫ eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} cellF'
    B.chartComm I ⟨W⟩ zB)
  let κQ := κQ0 ≪≫ eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} cellS
    P.baseComm I ⟨W⟩ Ld')
  have hPcomp : ((cellP.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = κP.hom.fst :=
    (relativeCechSquareSourceAugmentationCell_app x κP).trans (by rfl)
  have hAcomp : ((cellA.hom.as.app ⟨W⟩).toNatTrans.app
        ((pH.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) =
      κA.hom.fst :=
    (relativeCechSquareSourceAugmentationCell_app ((p.app n).hom.app W x) κA).trans
      (by rfl)
  have hQcomp : ((cellQ.hom.as.app ⟨W⟩).toNatTrans.app
        ((d'H.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) = κQ.hom.fst :=
    (relativeCechSquareSourceAugmentationCell_app ((d'.app n).hom.app W x) κQ).trans
      (by rfl)
  have hBcomp : ((cellB.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = κB.hom.fst :=
    (relativeCechSquareSourceAugmentationCell_app x κB).trans (by rfl)
  have hinvP : ((cellP.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = κP.inv.fst := by
    have h1 : ((cellP.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        ((cellP.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) cellP.hom_inv_id
      rwa [hcompapp] at h
    have h2 : κP.hom.fst ≫ κP.inv.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst κP.hom_inv_id
    haveI : IsIso κP.hom.fst :=
      ⟨⟨κP.inv.fst, h2, congrArg CategoricalPullback.Hom.fst κP.inv_hom_id⟩⟩
    apply (cancel_epi κP.hom.fst).mp
    rw [← hPcomp, h1, hPcomp]
    exact h2.symm
  have hinvA : ((cellA.inv.as.app ⟨W⟩).toNatTrans.app
        ((pH.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) = κA.inv.fst := by
    have h1 : ((cellA.hom.as.app ⟨W⟩).toNatTrans.app
          ((pH.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
        ((cellA.inv.as.app ⟨W⟩).toNatTrans.app
          ((pH.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨W⟩).toNatTrans.app
        ((pH.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) cellA.hom_inv_id
      rwa [hcompapp] at h
    have h2 : κA.hom.fst ≫ κA.inv.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst κA.hom_inv_id
    haveI : IsIso κA.hom.fst :=
      ⟨⟨κA.inv.fst, h2, congrArg CategoricalPullback.Hom.fst κA.inv_hom_id⟩⟩
    apply (cancel_epi κA.hom.fst).mp
    rw [← hAcomp, h1, hAcomp]
    exact h2.symm
  have hinvB : ((cellB.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = κB.inv.fst := by
    have h1 : ((cellB.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        ((cellB.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) cellB.hom_inv_id
      rwa [hcompapp] at h
    have h2 : κB.hom.fst ≫ κB.inv.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst κB.hom_inv_id
    haveI : IsIso κB.hom.fst :=
      ⟨⟨κB.inv.fst, h2, congrArg CategoricalPullback.Hom.fst κB.inv_hom_id⟩⟩
    apply (cancel_epi κB.hom.fst).mp
    rw [← hBcomp, h1, hBcomp]
    exact h2.symm
  have hptx : (d.app n).hom.app W ((p.app n).hom.app W x) =
      (q.app n).hom.app W ((d'.app n).hom.app W x) :=
    congrFun (congrArg (fun α => α.app W) (congrArg InducedCategory.Hom.hom hw)) x
  have hptEq : Ld_p = Lq :=
    congrArg (fun t => (((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.2).inv.app
      ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩) hptx
  have hδ0 : ((δ.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      (eqToHom (congrArg (fun t : ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1.obj.obj W) => (⟨⟨t⟩⟩ : ((ofAlgSpace ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1)).toSchPseudofunctor).obj ⟨W⟩)) hptx) :
        ((pH ≫ dH).app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶
          ((d'H ≫ qH).app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩) :=
    Subsingleton.elim _ _
  have hδcomp : (π.app ⟨W⟩).toFunctor.map ((δ.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      eqToHom (congrArg CategoricalPullback.fst hptEq) := by
    rw [hδ0, CategoryTheory.eqToHom_map]
  have hecomp : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm ⟨W⟩)).app zB.fst).hom =
      eqToHom (rfl : ((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst =
        (f.app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj zB.fst)) ≫
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)).hom.as.app ⟨W⟩).toNatTrans.app
        ((ach.app ⟨W⟩).toFunctor.obj zB.fst) ≫
      ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
          g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).hom.as.app ⟨W⟩).toNatTrans.app zB.fst) ≫
      eqToHom (rfl : ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj (((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst) =
        (((g.vcomp f) ≫ (𝟙 S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj zB.fst) := by
    have hliftSndHom : (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f
          (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).hom.as.app
          ⟨W⟩).toNatTrans.app zB.fst) = 𝟙 _ := rfl
    simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Iso.symm_hom, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, hliftSndHom,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    change ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).inv.as.app
        ⟨W⟩).toNatTrans.app zB.fst =
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).inv.as.app
        ⟨W⟩).toNatTrans.app zB.fst ≫
        ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor
          S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map (𝟙 _)
    rw [show ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor
          S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map (𝟙 _) = 𝟙 _ from rfl]
    exact (Category.comp_id _).symm
  have hecomp2 : ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)).hom.as.app ⟨W⟩).toNatTrans.app
        ((ach.app ⟨W⟩).toFunctor.obj ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
      ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
          g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).hom.as.app ⟨W⟩).toNatTrans.app
          ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) =
      eqToHom (rfl : (f.app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj zB.fst) =
        ((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm ⟨W⟩)).app zB.fst).hom ≫
      eqToHom (rfl : (((g.vcomp f) ≫ (𝟙 S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj zB.fst =
        ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj (((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst)) := by
    rw [hecomp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    congr 1 <;> rfl
  have hForward := etaleLevelCoherentForward hX hY hS P n x hw
    (κP := κP) (κA := κA) (κB := κB) (κQ := κQ)
  have hδForward := hδcomp.trans hForward
  have hκAinv : κA.inv.fst ≫ κA.hom.fst = 𝟙 _ :=
    congrArg CategoricalPullback.Hom.fst κA.inv_hom_id
  have hκPinv : κP.inv.fst ≫ κP.hom.fst = 𝟙 _ :=
    congrArg CategoricalPullback.Hom.fst κP.inv_hom_id
  have hκQinv : κQ.inv.fst ≫ κQ.hom.fst = 𝟙 _ :=
    congrArg CategoricalPullback.Hom.fst κQ.inv_hom_id
  have hκPmap : (f.app ⟨W⟩).toFunctor.map κP.inv.fst ≫
      (f.app ⟨W⟩).toFunctor.map κP.hom.fst = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hκPinv, CategoryTheory.Functor.map_id]
  rw [hinvP, hinvA, hinvB, hQcomp, hδForward]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
  simp only [Category.assoc]
  change (f.app ⟨W⟩).toFunctor.map κP.inv.fst ≫ κA.inv.fst ≫ κA.hom.fst ≫
      (f.app ⟨W⟩).toFunctor.map κP.hom.fst ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm ⟨W⟩)).app zB.fst).hom ≫
      eqToHom (rfl : ((((g.vcomp f) ≫ (𝟙 S.toSchPseudofunctor)) : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj zB.fst =
        ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.obj (((g.vcomp f).app ⟨W⟩).toFunctor.obj zB.fst)) ≫
      ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map κB.inv.fst ≫ κQ.inv.fst ≫ κQ.hom.fst =
    ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)).hom.as.app ⟨W⟩).toNatTrans.app
        ((ach.app ⟨W⟩).toFunctor.obj ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
      ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
          g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).hom.as.app ⟨W⟩).toNatTrans.app
          ((β.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)) ≫
      ((𝟙 S.toSchPseudofunctor : Pseudofunctor.StrongTrans S.toSchPseudofunctor S.toSchPseudofunctor).app ⟨W⟩).toFunctor.map κB.inv.fst
  erw [reassoc_of% hκAinv, reassoc_of% hκPmap, hκQinv, Category.comp_id,
    reassoc_of% hecomp2]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pasting identity for `relative_dm_cotangent_etale_level_coherent`: for arbitrary
scheme pseudofunctors with discrete intermediate `A₂` (every fibre category
`A2.obj T` is discrete), given the four-cell equality with `ρA` kept opaque and
the equation `ρC.hom` equals the composite: the associator `(sH αa f).hom`,
followed by `sH ◁ cellA.inv` (the inverse chart cell), followed by the inverse
associator `(sH dh πm).inv`, followed by `hpd.hom ▷ πm` (the pullback cell),
followed by the associator `(tH qq πm).hom`, followed by `tH ◁ cellQ.hom` (the
base cell). Expanding the first leg through the single comparison
`eF : pH ≅ l ≫ sH` and applying the lifted pullback comparison `l ◁ ρC` equals
`ρA` followed by the expanded second leg through the single comparison
`eS : d'H ≅ l ≫ tH` (kept unsplit) and the associator. The proof reuses the
pentagon and naturality rewrites via `relativeDmCotangent_levelCoherent_pasting`. -/
private theorem etaleLevelCoherentPasting
    {S V' X A0 A1 A2 A3 A4 B0 : SchPseudofunctor.{u}}
    (β : A0 ⟶ B0) (gp : B0 ⟶ X) (f : X ⟶ S)
    (pH : A0 ⟶ A1) (αa : A1 ⟶ X) (l : A0 ⟶ A3) (sH : A3 ⟶ A1) (tH : A3 ⟶ A4)
    (dh : A1 ⟶ A2) (qq : A4 ⟶ A2) (d'H : A0 ⟶ A4)
    (πm : A2 ⟶ S) (π' : A4 ⟶ V') (vv : V' ⟶ S)
    (cellP : (pH ≫ αa) ≅ (β ≫ gp)) (cellA : (dh ≫ πm) ≅ (αa ≫ f))
    (cellQ : (qq ≫ πm) ≅ (π' ≫ vv))
    (hpd : (sH ≫ dh) ≅ (tH ≫ qq)) (δ : (pH ≫ dh) ⟶ (d'H ≫ qq))
    (eF : pH ≅ (l ≫ sH)) (eS : d'H ≅ (l ≫ tH))
    (ρA : ((β ≫ gp) ≫ f) ≅ (d'H ≫ (π' ≫ vv)))
    (ρC : ((sH ≫ αa) ≫ f) ≅ (tH ≫ (π' ≫ vv)))
    (hFour : cellP.inv ▷ f ≫ (α_ pH αa f).hom ≫ pH ◁ cellA.inv ≫
        (α_ pH dh πm).inv ≫ δ ▷ πm ≫ (α_ d'H qq πm).hom ≫ d'H ◁ cellQ.hom = ρA.hom)
    (hρC : ρC.hom = (α_ sH αa f).hom ≫ sH ◁ cellA.inv ≫ (α_ sH dh πm).inv ≫
        hpd.hom ▷ πm ≫ (α_ tH qq πm).hom ≫ tH ◁ cellQ.hom)
    (hA₂ : ∀ T, IsDiscrete (A2.obj T)) :
    (cellP.inv ≫ (eF.hom ▷ αa) ≫ (α_ l sH αa).hom) ▷ f ≫
        (α_ l (sH ≫ αa) f).hom ≫ l ◁ ρC.hom =
      ρA.hom ≫ eS.hom ▷ (π' ≫ vv) ≫ (α_ l tH (π' ≫ vv)).hom := by
  exact relativeDmCotangent_levelCoherent_pasting β gp f pH αa l sH tH dh qq d'H
    πm π' vv cellP cellA cellQ hpd δ eF eS ρA ρC hFour hρC hA₂

set_option backward.isDefEq.respectTransparency false in
/-- The source and target level maps to `X ×_S V'_n` agree under the fibre-product
map, by the coherence of the presentation map. -/
@[blueprint "relative_dm_cotangent_etale_level_coherent"]
theorem relativeDmCotangentEtale_level_coherent
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let hIdS := stackIdentity_isRepresentable S
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
      hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hS idS hIdS B.base n
    let cellB := relativeCechSquareSourceAugmentationCell hS hY.isAlgebraicStack
      idS idY hIdS hIdY (g.vcomp f) (g.vcomp f) cellF'
      B.base B.source B.chartMap B.chartComm n
    let cellA := relativeCechSquareSourceAugmentationCell hS hX.isAlgebraicStack
      idS idX hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
    let cellQ := relativeCechSquareSourceAugmentationCell hS hS
      idS idS hIdS hIdS (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm n
    let ach := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
      g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let gp_ := ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
      (𝟙 S.toSchPseudofunctor)
    let ρA : (relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n ≫
        gp_) ≫ f ≅
        HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom ≫ (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ gp_ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
            g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
          (𝟙 S.toSchPseudofunctor)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ (g.vcomp f)
        (𝟙 S.toSchPseudofunctor)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm
        (𝟙 S.toSchPseudofunctor) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ π'
        (𝟙 S.toSchPseudofunctor)
    let hpd : (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom) ≫
        HodgeAtoms.Stack.ofPresheafHom (d.app n).hom) ≅
        (HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom) ≫
          HodgeAtoms.Stack.ofPresheafHom (q.app n).hom) :=
      Pseudofunctor.ofPresheafMapCompIsoOfEq
        (pullback.condition (f := (d.app n).hom) (g := (q.app n).hom))
    let ρC : ((Pseudofunctor.StrongTrans.vcomp
        (G := (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.2)).obj n)).toSchPseudofunctor)
        (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom))
        (relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n)) ≫ f) ≅
        HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom) ≫
          (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ _ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        cellA.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ _ π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hpd π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ _ π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ cellQ
    ∀ (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let Z : AlgSpace.{u} :=
        ⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            ((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS B.base n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1).property⟩
      let lift :
          (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY B.source.map)
            (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.2)).obj n ⟶ Z :=
        ObjectProperty.homMk (pullback.lift (p.app n).hom (d'.app n).hom
          (congrArg InducedCategory.Hom.hom hw))
      ∀ (amap : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY B.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.2)).obj n)).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp (𝟙 S.toSchPseudofunctor))).toSchPseudofunctor)
        (c : (ofAlgSpace Z).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp (𝟙 S.toSchPseudofunctor))).toSchPseudofunctor)
        (ea1 : amap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n ≫ gp_)
        (ea2 : amap ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom)
        (ec1 : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          (Pseudofunctor.StrongTrans.vcomp (G := (ofAlgSpace ((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map) (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.1) (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor) (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom)) (relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n)))
        (ec2 : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom))
        (hA : ea1.hom ▷ f ≫ ρA.hom =
          (Bicategory.associator (B := SchPseudofunctor.{u}) amap
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))) f).hom ≫
          amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) amap
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
            (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫ ea2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)))
        (hC : ec1.hom ▷ f ≫ ρC.hom =
          (Bicategory.associator (B := SchPseudofunctor.{u}) c
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))) f).hom ≫
          c ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) c
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
            (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫ ec2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor))),
      Nonempty (amap ≅ HodgeAtoms.Stack.ofPresheafHom lift.hom ≫ c) := by
  intro idX idY idS hIdX hIdY hIdS cellX cellS cellF cellF'
    p q d d' π π' cellB cellA cellQ ach gp_ ρA hpd ρC hw Z lift amap c ea1 ea2 ec1 ec2 hA hC
  let β := relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n
  let αAug := relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n
  let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
  let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
  let liftH := HodgeAtoms.Stack.ofPresheafHom lift.hom
  let ψ := liftH ≫ c
  let fstPull := pullback.fst (d.app n).hom (q.app n).hom
  let sndPull := pullback.snd (d.app n).hom (q.app n).hom
  have hFst : lift.hom ≫ fstPull = (p.app n).hom := by
    rw [CategoryTheory.ObjectProperty.homMk_hom]
    exact CategoryTheory.Limits.pullback.lift_fst (p.app n).hom (d'.app n).hom
      (congrArg InducedCategory.Hom.hom hw)
  have hSnd : lift.hom ≫ sndPull = (d'.app n).hom := by
    rw [CategoryTheory.ObjectProperty.homMk_hom]
    exact CategoryTheory.Limits.pullback.lift_snd (p.app n).hom (d'.app n).hom
      (congrArg InducedCategory.Hom.hom hw)
  let cellP : HodgeAtoms.Stack.ofPresheafHom (p.app n).hom ≫ αAug ≅ β ≫ g :=
    relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm n
  let eFstLeg : β ≫ gp_ ≅ β ≫ g :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
        g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
  let pH := HodgeAtoms.Stack.ofPresheafHom (p.app n).hom
  let sH := HodgeAtoms.Stack.ofPresheafHom fstPull
  let tH := HodgeAtoms.Stack.ofPresheafHom sndPull
  let d'H := HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
  let compFst : HodgeAtoms.Stack.ofPresheafHom (lift.hom ≫ fstPull) ≅ liftH ≫ sH :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp lift.hom fstPull
  let compSnd : HodgeAtoms.Stack.ofPresheafHom (lift.hom ≫ sndPull) ≅ liftH ≫ tH :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp lift.hom sndPull
  let eqFst : pH ≅ HodgeAtoms.Stack.ofPresheafHom (lift.hom ≫ fstPull) :=
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hFst.symm)
  let stepF1 : pH ≫ αAug ≅ (liftH ≫ sH) ≫ αAug :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqFst ≪≫ compFst) αAug
  let stepF2 : (liftH ≫ sH) ≫ αAug ≅ liftH ≫ (sH ≫ αAug) :=
    Bicategory.associator (B := SchPseudofunctor.{u}) liftH sH αAug
  let stepF3 : liftH ≫ (sH ≫ αAug) ≅ liftH ≫ (c ≫ Fst) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) liftH ec1.symm
  let stepF4 : liftH ≫ (c ≫ Fst) ≅ ψ ≫ Fst :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Fst).symm
  let eFstFromP : pH ≫ αAug ≅ ψ ≫ Fst :=
    stepF1 ≪≫ stepF2 ≪≫ stepF3 ≪≫ stepF4
  let e₁ : amap ≫ Fst ≅ ψ ≫ Fst :=
    ea1 ≪≫ eFstLeg ≪≫ cellP.symm ≪≫ eFstFromP
  let eqSnd : d'H ≅ HodgeAtoms.Stack.ofPresheafHom (lift.hom ≫ sndPull) :=
    (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hSnd)).symm
  let stepS1 : d'H ≅ liftH ≫ tH := eqSnd ≪≫ compSnd
  let stepS2 : liftH ≫ tH ≅ liftH ≫ (c ≫ Snd) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) liftH ec2.symm
  let stepS3 : liftH ≫ (c ≫ Snd) ≅ ψ ≫ Snd :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Snd).symm
  let e₂ : amap ≫ Snd ≅ ψ ≫ Snd :=
    ea2 ≪≫ stepS1 ≪≫ stepS2 ≪≫ stepS3
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk f (π'.vcomp (𝟙 S.toSchPseudofunctor)) e₁ e₂ ?_⟩
  let θ₁ : β ≫ gp_ ≅ ψ ≫ Fst := eFstLeg ≪≫ cellP.symm ≪≫ eFstFromP
  let θ₂ : d'H ≅ ψ ≫ Snd := stepS1 ≪≫ stepS2 ≪≫ stepS3
  have hθ :
      θ₁.hom ▷ f ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom ≫
            ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Snd (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv =
        ρA.hom ≫ θ₂.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
    let base := π'.vcomp (𝟙 S.toSchPseudofunctor)
    let isoV := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f base
    let squareψ : (ψ ≫ Fst) ≫ f ⟶ (ψ ≫ Snd) ≫ base :=
      (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom ≫
        ψ ◁ isoV.hom ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Snd base).inv
    let tailF : liftH ≫ (sH ≫ αAug) ≅ ψ ≫ Fst := stepF3 ≪≫ stepF4
    let tailS : liftH ≫ tH ≅ ψ ≫ Snd := stepS2 ≪≫ stepS3
    let preF : β ≫ gp_ ≅ liftH ≫ (sH ≫ αAug) :=
      eFstLeg ≪≫ cellP.symm ≪≫ stepF1 ≪≫ stepF2
    let preS : d'H ≅ liftH ≫ tH := stepS1
    change
      θ₁.hom ▷ f ≫ squareψ = ρA.hom ≫ θ₂.hom ▷ base
    have hSplit₁ : θ₁.hom = preF.hom ≫ tailF.hom := by
      have hθ₁e : θ₁.hom = eFstLeg.hom ≫ cellP.inv ≫ eFstFromP.hom := by
        rw [show θ₁ = eFstLeg ≪≫ cellP.symm ≪≫ eFstFromP from rfl]
        simp only [Iso.trans_hom, Iso.symm_hom]
      have hEF : eFstFromP.hom = stepF1.hom ≫ stepF2.hom ≫ tailF.hom := by
        rw [show eFstFromP = stepF1 ≪≫ stepF2 ≪≫ tailF from rfl]
        simp only [Iso.trans_hom]
      have hPF : preF.hom = eFstLeg.hom ≫ cellP.inv ≫ stepF1.hom ≫ stepF2.hom := by
        rw [show preF = eFstLeg ≪≫ cellP.symm ≪≫ stepF1 ≪≫ stepF2 from rfl]
        simp only [Iso.trans_hom, Iso.symm_hom]
      rw [hθ₁e, hEF, hPF]
      simp only [Category.assoc]
    have hSplit₂ : θ₂.hom = preS.hom ≫ tailS.hom := by
      rw [show θ₂ = preS ≪≫ tailS from rfl, Iso.trans_hom]
    have hTF : tailF.hom =
        liftH ◁ ec1.inv ≫ (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Fst).inv := by
      rw [show tailF = stepF3 ≪≫ stepF4 from rfl, Iso.trans_hom]
      rfl
    have hTS : tailS.hom =
        liftH ◁ ec2.inv ≫ (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Snd).inv := by
      rw [show tailS = stepS2 ≪≫ stepS3 from rfl, Iso.trans_hom]
      rfl
    have hTail : tailF.hom ▷ f ≫ squareψ =
        (Bicategory.associator (B := SchPseudofunctor.{u}) liftH (sH ≫ αAug) f).hom ≫
          liftH ◁ ρC.hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH tH base).inv ≫
              tailS.hom ▷ base := by
      rw [hTF, hTS]
      have hPent1 :
          (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Fst).inv ▷ f ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom =
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH (c ≫ Fst) f).hom ≫
              liftH ◁ (Bicategory.associator (B := SchPseudofunctor.{u}) c Fst f).hom ≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Fst ≫ f)).inv := by
        have hP := Bicategory.pentagon_inv_hom_hom_hom_hom liftH c Fst f
        rw [← Category.comp_id
            ((Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Fst).inv ▷ f ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom),
          ← Iso.hom_inv_id
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Fst ≫ f)),
          ← Category.assoc,
          Category.assoc
            ((Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Fst).inv ▷ f)
            ((Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom)
            ((Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Fst ≫ f)).hom),
          hP, Category.assoc]
      have hNat :
          (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Fst ≫ f)).inv ≫
              ψ ◁ isoV.hom =
            liftH ◁ (c ◁ isoV.hom) ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Snd ≫ base)).inv := by
        have hN := Bicategory.associator_naturality_right liftH c isoV.hom
        rw [Iso.inv_comp_eq, ← Category.comp_id (ψ ◁ isoV.hom),
          ← Iso.hom_inv_id
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Snd ≫ base)),
          ← Category.assoc, hN, Category.assoc]
      have hPent2 :
          (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c (Snd ≫ base)).inv ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Snd base).inv =
            liftH ◁ (Bicategory.associator (B := SchPseudofunctor.{u}) c Snd base).inv ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) liftH (c ≫ Snd) base).inv ≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) liftH c Snd).inv ▷ base :=
        (Bicategory.pentagon_inv liftH c Snd base).symm
      have hFront := Bicategory.associator_naturality_middle liftH ec1.inv f
      have hBack := Bicategory.associator_inv_naturality_middle liftH ec2.inv base
      have hC' :
          (Bicategory.associator (B := SchPseudofunctor.{u}) c Fst f).hom ≫
              c ◁ isoV.hom ≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) c Snd base).inv =
            ec1.hom ▷ f ≫ ρC.hom ≫ ec2.inv ▷ base := by
        rw [← cancel_mono (ec2.hom ▷ base)]
        conv_rhs =>
          rw [Category.assoc, Category.assoc, ← Bicategory.comp_whiskerRight,
            Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id]
        conv_lhs =>
          rw [Category.assoc, Category.assoc]
        exact hC.symm
      have hBundle :
          liftH ◁ (Bicategory.associator (B := SchPseudofunctor.{u}) c Fst f).hom ≫
              liftH ◁ (c ◁ isoV.hom) ≫
                liftH ◁ (Bicategory.associator (B := SchPseudofunctor.{u}) c Snd base).inv =
            liftH ◁ ((Bicategory.associator (B := SchPseudofunctor.{u}) c Fst f).hom ≫
              c ◁ isoV.hom ≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) c Snd base).inv) := by
        rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp]
      have hCancelEc1 :
          liftH ◁ (ec1.inv ▷ f) ≫ liftH ◁ (ec1.hom ▷ f) = 𝟙 _ := by
        rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
          Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
      conv_lhs =>
        rw [Bicategory.comp_whiskerRight, Category.assoc]
        dsimp only [squareψ]
        rw [reassoc_of% hPent1, reassoc_of% hNat, hPent2, reassoc_of% hBundle, hC',
          Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Category.assoc,
          Category.assoc, reassoc_of% hFront, reassoc_of% hCancelEc1, reassoc_of% hBack,
          ← Bicategory.comp_whiskerRight]
      rfl
    have hChart :
        preF.hom ▷ f ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH (sH ≫ αAug) f).hom ≫
              liftH ◁ ρC.hom =
          ρA.hom ≫ preS.hom ▷ base ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) liftH tH base).hom := by
      let dH := HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
      let qH := HodgeAtoms.Stack.ofPresheafHom (q.app n).hom
      let δ : (pH ≫ dH) ≅ (d'H ≫ qH) :=
        Pseudofunctor.ofPresheafMapCompIsoOfEq (congrArg InducedCategory.Hom.hom hw)
      have hpre : preF.hom = eFstLeg.hom ≫ cellP.inv ≫ stepF1.hom ≫ stepF2.hom := by
        rw [show preF = eFstLeg ≪≫ cellP.symm ≪≫ stepF1 ≪≫ stepF2 from rfl]
        simp only [Iso.trans_hom, Iso.symm_hom]
      have hPast := etaleLevelCoherentPasting β g f pH αAug liftH sH tH dH qH d'H π π'
        (𝟙 S.toSchPseudofunctor) cellP cellA cellQ hpd δ.hom (eqFst ≪≫ compFst) stepS1
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
            (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
              (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm).symm) f ≪≫ ρA)
        ρC
        (etaleLevelCoherentFourCell hX hY hS P n hw)
        rfl (fun T => Pseudofunctor.isDiscrete_ofPresheaf_obj _ T)
      rw [hpre]
      have hPast2 := congrArg (eFstLeg.hom ▷ f ≫ ·) hPast
      simp only [stepF1, Bicategory.comp_whiskerRight, Iso.trans_hom,
        Bicategory.whiskerRightIso_hom, Category.assoc] at hPast2 ⊢
      rw [hPast2]
      simp only [eFstLeg, preS, base, Pseudofunctor.StrongTrans.vcomp,
        Bicategory.comp_whiskerRight, Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, ← Category.assoc, ← Bicategory.comp_whiskerRight,
        ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
        Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]
      rfl
    have hPack :
        ρA.hom ≫ preS.hom ▷ base ≫ tailS.hom ▷ base =
          ρA.hom ≫ (preS.hom ≫ tailS.hom) ▷ base := by
      rw [← Bicategory.comp_whiskerRight]
    rw [hSplit₁, hSplit₂]
    conv_lhs =>
      rw [Bicategory.comp_whiskerRight, Category.assoc]
    rw [hTail, reassoc_of% hChart, Iso.hom_inv_id_assoc, hPack]
  have hE₁ : e₁.hom = ea1.hom ≫ θ₁.hom := by
    rw [show e₁ = ea1 ≪≫ θ₁ from rfl, Iso.trans_hom]
  have hE₂ : e₂.hom = ea2.hom ≫ θ₂.hom := by
    rw [show e₂ = ea2 ≪≫ θ₂ from rfl, Iso.trans_hom]
  rw [hE₁, hE₂, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
  calc
      (ea1.hom ▷ f ≫ θ₁.hom ▷ f) ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom ≫
            ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Snd (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv
        = ea1.hom ▷ f ≫
            (θ₁.hom ▷ f ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Fst f).hom ≫
                ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
                  (Bicategory.associator (B := SchPseudofunctor.{u}) ψ Snd (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv) := by
            simp only [Category.assoc]
    _ = ea1.hom ▷ f ≫ (ρA.hom ≫ θ₂.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor))) := by
          rw [hθ]
    _ = (ea1.hom ▷ f ≫ ρA.hom) ≫ θ₂.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
          simp only [Category.assoc]
    _ = ((Bicategory.associator (B := SchPseudofunctor.{u}) amap Fst f).hom ≫
            amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) amap Snd (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫
                ea2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor))) ≫
            θ₂.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
          rw [hA]
    _ = (Bicategory.associator (B := SchPseudofunctor.{u}) amap Fst f).hom ≫
          amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap Snd (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫
              ea2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≫ θ₂.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
          simp only [Category.assoc]

end HodgeAtoms.Stack
