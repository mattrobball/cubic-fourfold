module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
  {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}



/-- A comparison cell of stable map morphisms gives a family isomorphism over identity maps. -/
theorem cutGluingFamilyIso {Q Q' : StackOver (Spec (.of ℂ))} (s : StackOver.Hom Q' Q)
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (x' : StackOver.Hom Q' M(Y,n₁,β₁))
    (ε : Cell(Q'.X, M(Y,n₁,β₁).X; s.left.vcomp x.left, x'.left)) :
    ∃ η : fam(x',Y,n₁,β₁) ≅ (Pseudofunctor.CoGrothendieck.map s.left ⋙ fam(x,Y,n₁,β₁)),
      ∀ z, (∃ h, (η.app z).hom.base.left = eqToHom h) ∧
        (∃ h, (η.app z).inv.base.left = eqToHom h) := by
  let α := Pseudofunctor.CoGrothendieck.mapCompIso s.left x.left
  let δ := coGrothendieckMapIsoOfIso ε.symm ≪≫ α
  refine ⟨CategoryTheory.Functor.isoWhiskerRight δ (stableMapFamily Y n₁ β₁) ≪≫
    CategoryTheory.Functor.associator _ _ _, fun z => ?_⟩
  have vert : ∀ {a b : M(Y,n₁,β₁).X.toSchPseudofunctor.obj ⟨op z.base⟩}
      (f : (Pseudofunctor.CoGrothendieck.ι M(Y,n₁,β₁).X.toSchPseudofunctor z.base).obj a ⟶
        (Pseudofunctor.CoGrothendieck.ι M(Y,n₁,β₁).X.toSchPseudofunctor z.base).obj b),
      f.base = 𝟙 z.base → ∃ h, ((stableMapFamily Y n₁ β₁).map f).base.left = eqToHom h := by
    intro a b f hf
    obtain ⟨g, rfl⟩ := exists_coGrothendieckIota_map_eq_of_base_eq_id _ f hf
    exact stableMapFamily_iota_map_base_left_eqToHom Y n₁ β₁ z.base g
  simp only [Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
    CategoryTheory.Functor.isoWhiskerRight_hom, CategoryTheory.Functor.isoWhiskerRight_inv,
    CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.associator_hom_app,
    CategoryTheory.Functor.associator_inv_app, Category.comp_id, Category.id_comp]
  have hh : (δ.hom.app z).base = 𝟙 z.base := by
    dsimp only [δ, Iso.trans_hom, NatTrans.comp_app]
    rw [coGrothendieckMapIsoOfIso_hom_app]
    exact (Category.id_comp _).trans (mapCompIso_hom_base s.left x.left z)
  have hi : (δ.inv.app z).base = 𝟙 z.base := by
    have hi := congrArg (fun f => f.base) (δ.hom_inv_id_app z)
    change (δ.hom.app z).base ≫ (δ.inv.app z).base = 𝟙 z.base at hi
    rw [hh] at hi
    exact (Category.id_comp _).symm.trans hi
  exact ⟨vert (a := ((Pseudofunctor.CoGrothendieck.map x'.left).obj z).fiber)
    (b := ((Pseudofunctor.CoGrothendieck.map (s.left.vcomp x.left)).obj z).fiber)
    (δ.hom.app z) hh,
    vert (a := ((Pseudofunctor.CoGrothendieck.map (s.left.vcomp x.left)).obj z).fiber)
    (b := ((Pseudofunctor.CoGrothendieck.map x'.left).obj z).fiber)
    (δ.inv.app z) hi⟩

/-- The three naturality squares paste to the square for the transported gluing. -/
theorem cutGluingNaturality {A B C D E F G H : Scheme}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {a' : E ⟶ F} {b' : F ⟶ G} {c' : G ⟶ H}
    {u : A ⟶ E} {v : B ⟶ F} {w : C ⟶ G} {t : D ⟶ H}
    (ha : u ≫ a' = a ≫ v) (hb : b ≫ w = v ≫ b') (hc : w ≫ c' = c ≫ t) :
    (a ≫ b ≫ c) ≫ t = u ≫ a' ≫ b' ≫ c' := by
  rw [Category.assoc, Category.assoc, ← hc, ← Category.assoc b, hb, ← Category.assoc u, ha, Category.assoc, Category.assoc]

/-- Transport gluing, including the two naturality squares, along comparison cells. -/
theorem cutGluingTransport {Q Q' : StackOver (Spec (.of ℂ))} (s : StackOver.Hom Q' Q)
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
    {g : StackOver.Hom Q M(Y,k,β)}
    {x' : StackOver.Hom Q' M(Y,n₁,β₁)} {y' : StackOver.Hom Q' M(Y,n₂,β₂)}
    {g' : StackOver.Hom Q' M(Y,k,β)}
    (εx : Cell(Q'.X, M(Y,n₁,β₁).X; s.left.vcomp x.left, x'.left))
    (εy : Cell(Q'.X, M(Y,n₂,β₂).X; s.left.vcomp y.left, y'.left))
    (εg : Cell(Q'.X, M(Y,k,β).X; s.left.vcomp g.left, g'.left))
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    Nonempty (OneNodeCutGluing Y i₁ i₂ e x' y' g') := by
  obtain ⟨ηx, hx⟩ := cutGluingFamilyIso s x x' εx
  obtain ⟨ηy, hy⟩ := cutGluingFamilyIso s y y' εy
  obtain ⟨ηg, hg⟩ := cutGluingFamilyIso s g g' εg
  have hex : ∀ z', ∃ g' : OneNodeGlued i₁ i₂ e (fam(x',Y,n₁,β₁).obj z')
      (fam(y',Y,n₂,β₂).obj z') (fam(g',Y,k,β).obj z'),
      ((g'.baseLeft.hom = (ηx.app z').hom.base ≫
        (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z')).baseLeft.hom ≫
        (ηg.app z').symm.hom.base) ∧
      (g'.baseRight.hom = (ηy.app z').hom.base ≫
        (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z')).baseRight.hom ≫
        (ηg.app z').symm.hom.base)) ∧
      ((g'.left = markedMapCurveMap (ηx.app z').hom ≫
        (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z')).left ≫
        markedMapCurveMap (ηg.app z').symm.hom) ∧
      (g'.right = markedMapCurveMap (ηy.app z').hom ≫
        (G.glue ((Pseudofunctor.CoGrothendieck.map s.left).obj z')).right ≫
        markedMapCurveMap (ηg.app z').symm.hom)) :=
    fun z' => (G.glue _).transport (ηx.app z') (ηy.app z') (ηg.app z').symm
  choose glue' hglue' using hex
  refine ⟨⟨glue', ?_, ?_, ?_, ?_⟩⟩
  · intro z
    obtain ⟨e₁, h₁⟩ := (hx z).1
    obtain ⟨e₂, h₂⟩ := G.baseLeft ((Pseudofunctor.CoGrothendieck.map s.left).obj z)
    obtain ⟨e₃, h₃⟩ := (hg z).2
    refine ⟨e₁.trans (e₂.trans e₃), ?_⟩
    rw [(hglue' z).1.1, Over.comp_left, Over.comp_left, h₁, h₂, Iso.symm_hom, h₃,
      eqToHom_trans, eqToHom_trans]
  · intro z
    obtain ⟨e₁, h₁⟩ := (hy z).1
    obtain ⟨e₂, h₂⟩ := G.baseRight ((Pseudofunctor.CoGrothendieck.map s.left).obj z)
    obtain ⟨e₃, h₃⟩ := (hg z).2
    refine ⟨e₁.trans (e₂.trans e₃), ?_⟩
    rw [(hglue' z).1.2, Over.comp_left, Over.comp_left, h₁, h₂, Iso.symm_hom, h₃,
      eqToHom_trans, eqToHom_trans]
  · intro z w f
    have ha := congrArg markedMapCurveMap (ηx.hom.naturality f)
    have hb := congrArg markedMapCurveMap (ηg.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at ha hb
    rw [(hglue' z).2.1, (hglue' w).2.1]
    exact cutGluingNaturality ha (G.left_comm ((Pseudofunctor.CoGrothendieck.map s.left).map f)) hb
  · intro z w f
    have ha := congrArg markedMapCurveMap (ηy.hom.naturality f)
    have hb := congrArg markedMapCurveMap (ηg.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at ha hb
    rw [(hglue' z).2.2, (hglue' w).2.2]
    exact cutGluingNaturality ha (G.right_comm ((Pseudofunctor.CoGrothendieck.map s.left).map f)) hb

end HodgeAtoms
