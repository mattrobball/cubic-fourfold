module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A map of atlas presentations induces a strictly commuting square of Čech diagrams
and its ringed-topos comparison. For the source augmentations, the section equation
is `relativeCechSquareAugmentationOnRepresentables` specialized to the identity maps
of the source stacks and their chosen atlases. The point-compatibility witness
for `p` and the auxiliary map between the target models of this identity-map square
determines the degreewise augmentation comparison. The section equation compares the lift pulled
back along `p` and restricted along `r : W ⟶ p⁎U` with the composite of the primed lift
and a section pair. When the two lifts agree, it equates the restriction along `r`
of the transposed comparison with the section obtained via the canonical map from the section-pair sheaf
to the inverse image of the sheafified representable. -/
@[blueprint "relative_dm_cotangent_total_square"]
theorem totalSquares (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cell : g ≫ idX ≅ idX' ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS : h ≫ idS ≅ idS' ≫ h :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellF : f ≫ idS ≅ idX ≫ f :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' : f' ≫ idS' ≅ idX' ≫ f' :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hId f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
      hIdS' hId' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    (∃ (w : p ≫ d = d' ≫ q)
        (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
          ((Ringed q).comp (Ringed d'))),
        δ.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.topology _)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
          eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
            (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.topology _)
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm) ∧
      ∃ (qAux : strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X'.toSchPseudofunctor) A'.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.2) ⟶
          strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X.toSchPseudofunctor) A.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.2))
        (points : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm p qAux)
        (cmp : Sheaf.RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε')),
        relativeCechSquareAugmentationOnRepresentables hX hX'
          hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId' g g cell
          A.source A'.source P.sourceMap P.sourceComm (p := p) (q := qAux) points cmp := by
  dsimp only
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hId := stackIdentity_isRepresentable X
  let hId' := stackIdentity_isRepresentable X'
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cell : g ≫ idX ≅ idX' ≫ g :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  let cellS : h ≫ idS ≅ idS' ≫ h :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
  let cellF : f ≫ idS ≅ idX ≫ f :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' : f' ≫ idS' ≅ idX' ≫ f' :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
    A.base A'.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hId f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
    hIdS' hId' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX
  let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX'
  let η := inducedEtaleRingedToposMorphism g hX hX'
  constructor
  · have hw : p ≫ d = d' ≫ q := by
      obtain ⟨_, vp⟩ :=
        relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
          idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
      obtain ⟨_, vq⟩ :=
        relativeCechSquareSourceMap_hasPoints hS hS' idS idS' hIdS hIdS' h h cellS
          A.base A'.base P.baseMap P.baseComm
      obtain ⟨_, vd⟩ :=
        relativeCechSquareSourceMap_hasPoints hS hX.isAlgebraicStack idS idX
          hIdS hId f f cellF A.base A.source A.chartMap A.chartComm
      obtain ⟨_, vd'⟩ :=
        relativeCechSquareSourceMap_hasPoints hS' hX'.isAlgebraicStack idS' idX'
          hIdS' hId' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
      rw [relativeCechSquareHasPoints_iff] at vp vq vd vd'
      apply NatTrans.ext
      funext n
      apply ObjectProperty.hom_ext
      ext W x
      let MS := (relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.2
      let MS' := (relativeCechAlgebraicSpaceModels hS' idS' hIdS' A'.base n).1.2
      let MX := (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).1.2
      let MX' := (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).1.2
      let I := Fin (n.unop.len + 1)
      let z := (MX'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
      let xP := (p.app n).hom.app W x
      let xD' := (d'.app n).hom.app W x
      have hpIso : (MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xP⟩⟩ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} cell P.sourceComm I ⟨W⟩ z := ((vp n W).1 x).some
      have hdIso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(d.app n).hom.app W xP⟩⟩ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF A.chartComm I ⟨W⟩ ((MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xP⟩⟩) :=
        ((vd n W).1 xP).some
      have hd'Iso : (MS'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xD'⟩⟩ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF' A'.chartComm I ⟨W⟩ z := ((vd' n W).1 x).some
      have hqIso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(q.app n).hom.app W xD'⟩⟩ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} cellS P.baseComm I ⟨W⟩ ((MS'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xD'⟩⟩) :=
        ((vq n W).1 xD').some
      have mapPoint : ∀ {F G F' G' H H' : SchPseudofunctor.{u}}
          {φ : F ⟶ G} {φ' : F' ⟶ G'} {ψ : G' ⟶ G} {ψ' : F' ⟶ F}
          {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
          (comm : ψ' ≫ φ ≅ φ' ≫ ψ) (eb : b ≫ t ≅ t' ≫ ψ)
          {y₁ y₂ : (relativeCechLevel.{u + 1, u, u, u + 1} I φ' t').obj ⟨W⟩}
          (α : y₁ ≅ y₂),
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm eb I ⟨W⟩ y₁ ≅
            relativeCechSquarePoint.{u + 1, u, u, u + 1} comm eb I ⟨W⟩ y₂ := by
        intro F G F' G' H H' φ φ' ψ ψ' t t' b comm eb y₁ y₂ α
        rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
        let αL : y₁.fst ≅ y₂.fst :=
          ⟨α.hom.fst, α.inv.fst, congrArg CategoricalPullback.Hom.fst α.hom_inv_id,
            congrArg CategoricalPullback.Hom.fst α.inv_hom_id⟩
        let αR : y₁.snd ≅ y₂.snd :=
          ⟨α.hom.snd, α.inv.snd, congrArg CategoricalPullback.Hom.snd α.hom_inv_id,
            congrArg CategoricalPullback.Hom.snd α.inv_hom_id⟩
        refine CategoricalPullback.mkIso ((ψ'.app ⟨W⟩).toFunctor.mapIso αL)
          ⟨fun i => (b.app ⟨W⟩).toFunctor.map (αR.hom i),
           fun i => (b.app ⟨W⟩).toFunctor.map (αR.inv i),
           funext fun i => by
             change (b.app ⟨W⟩).toFunctor.map (αR.hom i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.inv i) = 𝟙 _
             rw [← Functor.map_comp]
             exact (congrArg _ (congrFun αR.hom_inv_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _),
           funext fun i => by
             change (b.app ⟨W⟩).toFunctor.map (αR.inv i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.hom i) = 𝟙 _
             rw [← Functor.map_comp]
             exact (congrArg _ (congrFun αR.inv_hom_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _)⟩ ?_
        funext i
        let cW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)
        let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)
        have hnatC := cW.hom.naturality α.hom.fst
        have hnatE := eW.inv.naturality (α.hom.snd i)
        have hwα : (φ'.app ⟨W⟩).toFunctor.map α.hom.fst ≫ y₂.iso.hom i =
            y₁.iso.hom i ≫ (t'.app ⟨W⟩).toFunctor.map (α.hom.snd i) := congrFun α.hom.w i
        dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        change (φ.app ⟨W⟩).toFunctor.map ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
            (cW.hom.app y₂.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i) ≫ eW.inv.app (y₂.snd i)) =
          (cW.hom.app y₁.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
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
      have hpt : relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF A.chartComm I ⟨W⟩
            (relativeCechSquarePoint.{u + 1, u, u, u + 1} cell P.sourceComm I ⟨W⟩ z) ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} cellS P.baseComm I ⟨W⟩
            (relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF' A'.chartComm I ⟨W⟩ z) := by
        simp only [relativeCechSquarePoint_eq]
        let k := HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)
        let l := HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)
        let pc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)
        let qc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A'.chartMap)
        have chartCell : yoneda.map A'.chartMap ≫ yoneda.map P.baseMap =
            yoneda.map P.sourceMap ≫ yoneda.map A.chartMap := by
          simp only [← Functor.map_comp, P.chartsComm]
        let dChart : qc ≫ l ≅ k ≫ pc :=
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map A'.chartMap) (yoneda.map P.baseMap)).symm ≪≫
            eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
              chartCell) ≪≫
            CategoryTheory.Pseudofunctor.ofPresheafMapComp
              (yoneda.map P.sourceMap) (yoneda.map A.chartMap)
        let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
        let dW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dChart ⟨W⟩)
        refine CategoricalPullback.mkIso (eW.app z.fst)
          ⟨fun i => (dW.app (z.snd i)).inv, fun i => (dW.app (z.snd i)).hom,
           funext fun i => (dW.app (z.snd i)).inv_hom_id,
           funext fun i => (dW.app (z.snd i)).hom_inv_id⟩ ?_
        funext i
        have hcoh := congrArg (fun (μ : _ ≅ _) =>
          (μ.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) P.coherent
        have heNat := eW.hom.naturality (z.iso.hom i)
        have hcell : ∀ {Y Z : SchPseudofunctor.{u}} (m : Y ⟶ Z) (y : Y.obj ⟨W⟩),
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) m).trans
                (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) m).symm) ⟨W⟩)).app y).hom = 𝟙 _ := by
          intro Y Z m y
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          exact Category.id_comp _
        dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        change (eW.app z.fst).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellS ⟨W⟩)).app _).hom ≫
            (h.app ⟨W⟩).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF' ⟨W⟩)).app _).hom ≫
                (f'.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A'.chartComm ⟨W⟩)).app (z.snd i)).inv) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.baseComm ⟨W⟩)).app _).inv =
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).app _).hom ≫
            (f.app ⟨W⟩).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨W⟩)).app _).hom ≫
                (g.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).inv) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app _).inv) ≫
            (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv
        rw [hcell h, hcell f', hcell f, hcell g]
        simp only [Functor.map_comp]
        erw [(h.app ⟨W⟩).toFunctor.map_id, (f.app ⟨W⟩).toFunctor.map_id]
        erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
        rw [← Category.assoc, ← Category.assoc]
        erw [← heNat]
        simp only [Category.assoc]
        apply congrArg (((f.app ⟨W⟩).toFunctor.map ((g.app ⟨W⟩).toFunctor.map (z.iso.hom i))) ≫ ·)
        dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
          Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom.toNatIso_hom, NatTrans.comp_app] at hcoh
        let sInv := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).inv
        let sHom := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).hom
        have hs : (f.app ⟨W⟩).toFunctor.map sHom ≫ (f.app ⟨W⟩).toFunctor.map sInv = 𝟙 _ := by
          rw [← Functor.map_comp]
          exact (congrArg _ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).hom_inv_id).trans ((f.app ⟨W⟩).toFunctor.map_id _)
        rw [← cancel_epi ((f.app ⟨W⟩).toFunctor.map sHom)]
        rw [← Category.assoc ((f.app ⟨W⟩).toFunctor.map sHom) ((f.app ⟨W⟩).toFunctor.map sInv), hs, Category.id_comp]
        have hd : (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv ≫
            (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom = 𝟙 _ := by
          rw [← Functor.map_comp]
          exact (congrArg _ (dW.app (z.snd i)).inv_hom_id).trans ((A.base.map.app ⟨W⟩).toFunctor.map_id _)
        rw [← cancel_mono ((A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom)]
        rw [Category.assoc _ ((A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv), hd, Category.comp_id]
        simp only [sHom, eW, dW, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
          Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
          Pseudofunctor.StrongTrans.isoApp_inv]
        change (((((f.app ⟨W⟩).toFunctor.map ((P.sourceComm.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) ≫
            ((𝟙 _ ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
            (h.app ⟨W⟩).toFunctor.map ((A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app (z.snd i))) ≫
            ((𝟙 _ ≫ (P.baseComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
            (A.base.map.app ⟨W⟩).toFunctor.map ((dChart.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i))) =
          ((𝟙 _ ≫ (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _) at hcoh
        simp only [Category.assoc, Category.id_comp, Category.comp_id] at hcoh ⊢
        exact hcoh
      let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp MS.counit ⟨W⟩)
      have δtot := hdIso ≪≫ mapPoint cellF A.chartComm hpIso ≪≫ hpt ≪≫
        (mapPoint cellS P.baseComm hd'Iso).symm ≪≫ hqIso.symm
      exact hom_eq (relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1.obj (T := W.unop)
        (((counit.app ⟨⟨(d.app n).hom.app W xP⟩⟩).symm ≪≫
          (MS.hom.app ⟨W⟩).toFunctor.mapIso δtot ≪≫
          counit.app ⟨⟨(q.app n).hom.app W xD'⟩⟩).hom)
    exact ⟨hw, SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso d p q d' hw⟩
  · obtain ⟨p₀, q₀, v₀, _, cmp₀, hcmp₀⟩ :=
      relativeCotangentCechSquare_exists hX hX' hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    obtain ⟨q₁, v₁⟩ :=
      relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    have hp : p₀ = p :=
      (relativeCechSquareHasPoints_unique hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm v₀ v₁).1
    subst p₀
    exact ⟨q₀, v₀, cmp₀, hcmp₀⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
