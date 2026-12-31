module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_domain_lift

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option backward.isDefEq.respectTransparency false in
theorem nativeLift_map_snd
    {C : Type 1} [Category.{0} C] {r : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}} (α : P ⟶ Q)
    {x y : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj P)).CoGrothendieck}
    (k : x ⟶ y) :
    (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q))).map
      ((map (scalarDomainMorphism (R := r) α)).map k) =
    (map (totalStackMorphism α)).map
      ((map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj P))).map k) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Pseudofunctor.CoGrothendieck.map, TauCeti.Stack.twoFiberProduct.snd,
    eqToHom_refl, Category.comp_id, Iso.refl_hom, Cat.Hom₂.id_app]
  erw [Category.comp_id, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeLift_domainMap_snd {Base : Scheme.{0}}
    {Y N V : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y} {πV : StackInGroupoids.Hom V Y}
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) (σ : φ ≫ πV ≅ πN)
    {x y : (actionDomain Y N πN p).CoGrothendieck} (k : x ⟶ y) :
    let l := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p
    (map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} l πV)).map
      ((map (HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ)).map k) =
    (map φ).map ((map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} l πN)).map k) := by
  intro l
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let F := (φ.app ⟨op x.base⟩).toFunctor
  let n := (φ.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber.snd
  have hn : ((g.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber).snd = n := by
    refine (TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_snd _ _ _ _ _ _ _).trans ?_
    refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _).trans ?_
    change F.map (𝟙 _) ≫ n = n
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change (F.map k.fiber.snd ≫ ((g.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber).snd) ≫
    𝟙 _ = (F.map (k.fiber.snd ≫ 𝟙 _) ≫ n) ≫ 𝟙 _
  rw [hn, Category.comp_id k.fiber.snd]
  simp only [Category.comp_id]



theorem nativeLift_transferIso {C E : Type*} [Category* C] [Category* E]
    {F G F' G' : C ⥤ E} (e : F ≅ G) (p : F' = F) (q : G' = G)
    (w : ∀ x, F'.obj x ⟶ G'.obj x) (hw : ∀ x, HEq (e.hom.app x) (w x)) :
    ∃ ε : F' ≅ G', ∀ x, ε.hom.app x = w x := by
  subst F' G'
  exact ⟨e, fun x => eq_of_heq (hw x)⟩

theorem nativeLift_whiskerInput {C D E F G : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F] [Category* G]
    (g : C ⥤ D) {q : D ⥤ E} {b : E ⥤ G} {d : D ⥤ F} {p : F ⥤ G}
    (i : q ⋙ b ≅ d ⋙ p) :
    ∃ γ : (g ⋙ q) ⋙ b ≅ (g ⋙ d) ⋙ p, ∀ x, γ.hom.app x = i.hom.app (g.obj x) := by
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft g i ≪≫
    (Functor.associator _ _ _).symm, fun x => ?_⟩
  simp

theorem nativeLift_pasteInputs {C D E F G : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F] [Category* G]
    {q : C ⥤ D} {a : D ⥤ E} {u : C ⥤ E} {f : E ⥤ G}
    {φ : D ⥤ F} {b : F ⥤ G} {v : C ⥤ G}
    (i : q ⋙ a ≅ u) (t : φ ⋙ b ≅ a ⋙ f) (j : (q ⋙ φ) ⋙ b ≅ v)
    (c : ∀ x, ((q ⋙ φ) ⋙ b).obj x ⟶ v.obj x) (hc : ∀ x, j.hom.app x = c x) :
    ∃ ε : u ⋙ f ≅ v, ∀ x, ε.hom.app x =
      f.map (i.inv.app x) ≫ t.inv.app (q.obj x) ≫ c x := by
  refine ⟨Functor.isoWhiskerRight i.symm f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft q t.symm ≪≫ (Functor.associator _ _ _).symm ≪≫ j, fun x => ?_⟩
  simp [hc]

set_option cleanup.letToHave false in
theorem nativeLift_projectedIso {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∀ σ : φ ≫ πV ≅ πN,
  let f := map (totalStackMorphism M.toStrongTrans)
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let d := map (scalarDomainMorphism (R := r) M.toStrongTrans)
  let pr := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q))
  let q := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  let w₀ := fun x : (actionDomain Y N πN p).CoGrothendieck => f.map (ca.actedOn.inv.app x) ≫ τ.inv.app (q.obj x) ≫ cb.actedOn.hom.app ((map g).obj x)
  ∀ w : ∀ x, pr.obj ((ca.domain.functor ⋙ d).obj x) ⟶ pr.obj ((map g ⋙ cb.domain.functor).obj x), w = w₀ →
  ∃ ε : (ca.domain.functor ⋙ d) ⋙ pr ≅ (map g ⋙ cb.domain.functor) ⋙ pr,
    ∀ x, ε.hom.app x = w x := by
  intro R P Q a b LP LQ ca cb M φ τ σ f g r d pr q w₀ w hw
  let prP := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj P))
  let qV := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)
  have hl : d ⋙ pr = prP ⋙ f := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y k
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact nativeLift_map_snd M.toStrongTrans k
  have hj : q ⋙ map φ = map g ⋙ qV := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y k
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (nativeLift_domainMap_snd φ σ k).symm
  obtain ⟨γ, hγ⟩ := nativeLift_whiskerInput (map g) cb.actedOn
  obtain ⟨β, hβ⟩ := nativeLift_transferIso γ
    (congrArg (fun u => u ⋙ b.functor) hj) rfl
    (fun x => cb.actedOn.hom.app ((map g).obj x)) (fun x => heq_of_eq (hγ x))
  obtain ⟨ε, hε⟩ := nativeLift_pasteInputs ca.actedOn τ β
    (fun x => cb.actedOn.hom.app ((map g).obj x)) hβ
  have he : (ca.domain.functor ⋙ d) ⋙ pr = (ca.domain.functor ⋙ prP) ⋙ f :=
    (Functor.assoc _ _ _).trans ((congrArg (fun u => ca.domain.functor ⋙ u) hl).trans
      (Functor.assoc _ _ _).symm)
  refine nativeLift_transferIso ε he rfl w ?_
  intro x
  rw [hw, hε]
  unfold w₀
  have paste : ∀ {a b c a' b' c' : (totalStack Q).CoGrothendieck}
      {s : a ⟶ b} {t : b ⟶ c} {s' : a' ⟶ b'} {t' : b' ⟶ c'},
      a = a' → b = b' → c = c' → HEq s s' → HEq t t' → HEq (s ≫ t) (s' ≫ t') := by
    intro a b c a' b' c' s t s' t' ha hb hc hs ht
    subst a' b' c'
    rw [eq_of_heq hs, eq_of_heq ht]
  refine paste rfl rfl rfl ?_ (paste rfl rfl rfl ?_ ?_)
  all_goals rfl

set_option cleanup.letToHave false in
theorem nativeLift_domainIso {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∀ σ : φ ≫ πV ≅ πN,
  let f := map (totalStackMorphism M.toStrongTrans)
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let d := map (scalarDomainMorphism (R := r) M.toStrongTrans)
  let pr := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q))
  let q := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  ∃ δ : ca.domain.functor ⋙ d ≅ map g ⋙ cb.domain.functor,
    ∀ x, pr.map (δ.hom.app x) =
      f.map (ca.actedOn.inv.app x) ≫ τ.inv.app (q.obj x) ≫ cb.actedOn.hom.app ((map g).obj x) := by
  intro R P Q a b LP LQ ca cb M φ τ σ f g r d pr q
  have hu : (ca.domain.functor ⋙ d) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget (actionDomain Y N πN p) := by
    unfold d
    rw [Functor.assoc, ← Functor.assoc (map _), Pseudofunctor.CoGrothendieck.map_comp_forget]
    exact ca.domainOverTests
  have hv : (map g ⋙ cb.domain.functor) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget (actionDomain Y N πN p) := by
    rw [Functor.assoc, cb.domainOverTests, Pseudofunctor.CoGrothendieck.map_comp_forget]
  have hc : ∀ x, HEq ((ca.domain.functor ⋙ d).obj x).fiber.fst.1.as.down
      (((map g) ⋙ cb.domain.functor).obj x).fiber.fst.1.as.down := by
    intro x
    have ha := nativeLift_scalarCoordinate bc A a LP ca x
    have hb := nativeLift_scalarCoordinate bc B b LQ cb ((map g).obj x)
    change HEq (cb.domain.functor.obj ((map g).obj x)).fiber.fst.1.as.down
      (x.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) at hb
    exact ha.trans hb.symm
  let w := fun x : (actionDomain Y N πN p).CoGrothendieck => f.map (ca.actedOn.inv.app x) ≫ τ.inv.app (q.obj x) ≫ cb.actedOn.hom.app ((map g).obj x)
  have aux := nativeDomainIso_of_tests (D := actionDomain Y N πN p) (X := X) (Q := Q)
    (ca.domain.functor ⋙ d) (map g ⋙ cb.domain.functor) hu hv hc
    w
  have pp := nativeLift_projectedIso bc A B a b LP LQ ca cb M φ τ σ
  have ppw := pp w
  have ppwr := ppw (by unfold w f q g; rfl)
  have done := aux ppwr
  dsimp only [w, f, q, g, pr, d, r] at done ⊢
  exact done

end HodgeAtoms.Stack
